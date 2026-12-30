import Directions
noncomputable section
namespace Paired.High
open Module Submodule
open scoped Classical
variable {d m : ℕ}

theorem full_floor {a b : Fin d} (ab : a ≠ b) (d2 : 2 ≤ d)
    (n : 4 ≤ Fintype.card (Sites (Floor d m))) (k : Sites (Floor d m)) :
    let X := points (ground (m:=m) a b) (axis d)
    d ≤ affineDim X (middle X) k := by
  let X := points (ground (m:=m) a b) (axis d)
  let S := span ℝ (Set.range (fun i : {i // middle X i} => X i.val - X k))
  have sub : span ℝ (Set.range (e (d:=d))) ≤ S := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    let j : Index d m := .inl i
    have p (t : Bool) : ground a b (j,t) - X k ∈ S := by
      have h : middle X (.inl (j,t)) := (mid_iff (ground_data ab d2) n _).mpr rfl
      exact subset_span ⟨⟨.inl (j,t),h⟩,rfl⟩
    have q := S.sub_mem (p false) (p true)
    rw [sub_sub_sub_cancel_right] at q
    change factor a b j • e i - (-factor a b j) • e i ∈ S at q
    rw [← sub_smul] at q
    exact (S.smul_mem_iff (show factor a b j - -factor a b j ≠ 0 by
      linarith [factor_pos ab d2 j])).mp q
  have h := Submodule.finrank_mono sub
  rw [finrank_span_eq_card (free_axes d),Fintype.card_fin] at h
  exact h

def Exception {I E : Type} [Fintype I] [LinearOrder I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : I → E) (g : Equiv.Perm I) :=
  Function.Injective x ∧ ¬ AddTable (dist2 x) ∧ Uneven (dist2 x) ∧ varied x ∧
  Compensation (dist2 x) g ∧ numMid x + 2 = Fintype.card I ∧
  ∀ k, middle x k → affineDim x (middle x) k + 1 = finrank ℝ E

theorem family {a b : Fin d} (ab : a ≠ b) (d2 : 2 ≤ d) (m2 : 2 ≤ m)
    [LinearOrder (Sites (Floor d m))] :
    Exception (points (ground (m:=m) a b) (axis d)) (swap (Floor d m)) := by
  let X := points (ground (m:=m) a b) (axis d)
  let g := swap (Floor d m)
  have data : BaseData (ground (m:=m) a b) (axis d) := ground_data ab d2
  have cnt := site_count d m
  have dim : finrank ℝ (Space d) = d+1 := finrank_euclideanSpace_fin
  have n : 4 ≤ Fintype.card (Sites (Floor d m)) := by omega
  have inj : Function.Injective X := points_inj data
  have na : ¬AddTable (dist2 X) := nonadditive inj (by omega)
  have u : Uneven (dist2 X) := by
    refine ⟨.inr true,.inr false,?_⟩
    rw [rows data n,rows data n]
    change midRow _ _ - _ * (-3) / 2 ≠ midRow _ _ - _ * 3 / 2
    have p : 4 ≤ sz (Sites (Floor d m)) := size n
    linarith
  have v : varied X := (uneven_dist n X).mp u
  have bad : ¬ Fix (dist2 X) g := by
    intro w
    let i : Sites (Floor d m) := .inl (.inl a,false)
    have q := changeEdges data i (.inr false) (by simp [i])
    rw [show dist2 X (g i) (g (.inr false)) = dist2 X i (.inr false) from w _ _,sub_self] at q
    norm_num [shift,i] at q
  have p : Preserves (dist2 X) (dist2 X) g g :=
    together n (distGood X) (shift _) (changeEdges data) _ (bothRows data n)
  have q : numMid X + 2 = Fintype.card (Sites (Floor d m)) := by
    rw [count data n,Fintype.card_sum,Fintype.card_bool]
  refine ⟨inj,na,u,v,genuine n (distGood X) na u bad p,q,?_⟩
  intro k hk
  have t : Restriction X := theorem4 (by omega) (Equiv.refl _) (distGood X) na u inj v p
    (fun w => bad w.1)
  have upper := t.2 k hk
  have lower : d ≤ affineDim X (middle X) k := full_floor ab d2 n k
  change affineDim X (middle X) k + 1 = finrank ℝ (Space d)
  omega

/-- No size threshold can force rigidity, even at any one fixed dimension D ≥ 3.
The exceptional set attains the dimension constraint of Theorem 4. -/
theorem unbounded (D K : ℕ) (hd : 3 ≤ D) :
    ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I)
      (x : I → EuclideanSpace ℝ (Fin D)) (g : Equiv.Perm I),
      K ≤ Fintype.card I ∧ 2 * D + 3 ≤ Fintype.card I ∧ Exception x g := by
  cases D with
  | zero => omega
  | succ d =>
    let a : Fin d := ⟨0, by omega⟩
    let b : Fin d := ⟨1, by omega⟩
    let I := Sites (Floor d (K+2))
    let f := Fintype.equivFin I
    let ord : LinearOrder I := LinearOrder.lift' f f.injective
    have cnt : Fintype.card I = (d+(K+2))*2+2 := site_count _ _
    exact ⟨I,inferInstance,inferInstance,points (ground (m:=K+2) a b) (axis d),swap _,
      by omega,by omega,family (show a ≠ b by simp [a,b]) (by omega) (by omega)⟩
end Paired.High
#check @Paired.High.family
#check @Paired.High.unbounded
#print axioms Paired.High.unbounded
#print axioms Paired.High.family
