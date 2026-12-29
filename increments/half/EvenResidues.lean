import AllWords

/-! Realize all even residues at common order and edge count. The
exponent is independent of the chromatic number of the core. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n b d j k r K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

def stack (T : Fans n r) (U : Fans n k) : Fans n (r+k) :=
  fun i => Sum.elim T U (finSumFinEquiv.symm i)

theorem stack_prod {R : Type} [CommMonoid R] (T : Fans n r) (U : Fans n k)
    (w : Finset (Fin n) → R) :
    (∏ i, w (stack T U i)) = (∏ i, w (T i)) * ∏ i, w (U i) := by
  have he := Equiv.prod_comp (finSumFinEquiv (m:=r) (n:=k)).symm
    (fun z => w (Sum.elim T U z))
  rw [Fintype.prod_sum_type] at he
  exact he

noncomputable def assembled (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) :=
  Stars.attach (graph c) (batch K c f (stack T U))

theorem all_even (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*(k+1) ≤ b) (hd : d ≤ b) (h4 : 4 ≤ d) (hk : 2*k ≤ d)
    (T : Fans n r) (ht : ∀ i, Odd (W c (T i))) (z : ℕ) :
    ∃ U : Fans n k, Fixed U d ∧
      connectingCount (assembled (k+1) c f T U) ≡ 2*z [MOD 2^(k+1)] := by
  have hP : (mass c T).Coprime 2 := Nat.coprime_prod_left_iff.mpr fun i _ =>
    Nat.coprime_two_right.mpr (ht i)
  let u := testProduct c f (Setoid.ker c)^(k+1) * mass c T
  have hu : Odd u := Nat.coprime_two_right.mp
    (((odd_tests hf (show Odd 3 from ⟨1,rfl⟩)).pow_left _).mul_left hP)
  obtain ⟨U,hU,hw⟩ := all_words h hd h4 hk u z hu
  refine ⟨U,hU,(three o h hf hb (stack T U)).trans ?_⟩
  rw [stack_prod T U (weight (Setoid.ker c)),← mul_assoc _ (∏ i, weight (Setoid.ker c) (T i)),
    pow_succ' 2 k]
  exact hw.mul_left' 2

theorem same_total (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n) (T : Fans n r)
    {U V : Fans n k} (hu : Fixed U d) (hv : Fixed V d) :
    (assembled K c f T U).edgeSet.ncard = (assembled K c f T V).edgeSet.ncard := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only [assembled]
  let w := fun S : Finset (Fin n) => (2:ℕ)^S.card
  rw [total,total,batch_prod K c f _ w,batch_prod K c f _ w,stack_prod,stack_prod]
  have he : (∏ i, w (U i)) = ∏ i, w (V i) := prod_congr rfl fun i _ => by
    unfold w;rw [hu i,hv i]
  rw [he]

def point (i : Fin b) (j : Fin 3) : Fin (3*b) := finProdFinEquiv (j,i)

theorem point_right (i : Fin b) : Function.RightInverse (point i) (grid 3 b) :=
  fun j => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j,i))

theorem concrete (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : ℕ → SimpleGraph (Fin n)), n = 3*(2*(k+1)) + (3*(2*(k+1))*2*(k+1)+k) ∧
      ∀ z, (G z).edgeSet.ncard=(G 0).edgeSet.ncard ∧
        connectingCount (G z) ≡ 2*z [MOD 2^(k+1)] := by
  let b := 2*(k+1)
  let i : Fin b := ⟨0,by unfold b;omega⟩
  let T : Fans (3*b) 0 := fun _ => ∅
  choose U hu hc using all_even (point i 0) (grid_wide 3 b) (point_right i)
    (k:=k) (d:=b) le_rfl le_rfl (by unfold b;omega) (by unfold b;omega) T (fun j => Fin.elim0 j)
  exact ⟨_,fun z => assembled (k+1) (grid 3 b) (point i) T (U z),by simp [b],fun z =>
    ⟨same_total _ _ _ _ (hu z) (hu 0),hc z⟩⟩

#check concrete
#print axioms all_even
#print axioms same_total
#print axioms concrete
end OMA.S_half_connected_spanning_subgraphs.Tests
