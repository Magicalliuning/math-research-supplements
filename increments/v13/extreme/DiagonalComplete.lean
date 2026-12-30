import DiagonalBound

/-!
Single-mesh completeness for the stronger problem of excluding all
nonzero positive semidefinite metrics, including rank-two projections.
This stronger problem may have a different answer at a singular limit.
-/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

variable {n N : ℕ} {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {p : ι → ι}

def strongWeights (v : ι → E) (r : ι) (p : ι → ι) (N : ℕ) :=
  ∃ (s : Finset ι) (q : ι → Fin (N+1)), s.card ≤ 6 ∧ (∀ i ∈ s, i ≠ r) ∧
    ∀ u : E, 3000*‖u‖^2 ≤ ∑ i ∈ s, ((q i).val:ℝ) * loss v p u i

theorem useStrong (np : 0 < N) (bv : box v r) (h : strongWeights v r p N) :
    integerTest v r p N N := by
  obtain ⟨s,q,sz,act,lb⟩ := h
  refine ⟨s,q,sz,act,fun u => ?_⟩
  have each (i) (_ : i ∈ s) :
      ((q i).val:ℝ) * (N*loss v p u i) - ((q i).val:ℝ) * rowK v p N i (projCoord u)
        ≤ ((q i).val:ℝ)*(9*‖u‖^2) := by
    rw [← mul_sub,rowK_eval]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have b := (abs_le.mp (absRow bv p i u).1).1
    unfold dotLoss at b
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ‖u‖)]
  have su := Finset.sum_le_sum each
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at su
  have up := su.trans (mul_le_mul_of_nonneg_right (sumCoefficients sz q) (by positivity))
  have eq : (∑ i ∈ s, ((q i).val:ℝ) * (N*loss v p u i)) =
      N * ∑ i ∈ s, ((q i).val:ℝ)*loss v p u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [eq] at up
  have ge : (1:ℝ) ≤ N := by exact_mod_cast np
  unfold target cost
  linarith only [up,mul_le_mul_of_nonneg_left (lb u) (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right ge (sq_nonneg ‖u‖),sq_nonneg ‖u‖]

theorem localStrong (bv : box v r) (no : ¬closedPass v r p) :
    ∃ δ > 0, ∃ M : ℕ, ∀ N ≥ M, ∀ w, box w r → close v w δ → strongWeights w r p N := by
  classical
  obtain ⟨s,sub,sz,q,m,mp,nn,lb⟩ := closedPass_iff.mp no
  let A := (∑ i ∈ s, q i)*225
  have an : 0 ≤ A := mul_nonneg (Finset.sum_nonneg nn) (by norm_num)
  have ap : 0 < A+1 := by linarith
  let δ := m/(A+1)
  have dp : 0 < δ := div_pos mp ap
  let g := m-A*δ
  have gp : 0 < g := by
    unfold g δ
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ ap]
    linarith only [mp]
  obtain ⟨L,hL⟩ := exists_nat_gt ((3000+s.card*9)/g)
  have large := (div_lt_iff₀ gp).mp hL
  let b := fun i => ⌊(L:ℝ)*q i⌋₊
  refine ⟨δ,dp,Finset.univ.sup b,fun N le w bw near => ?_⟩
  let c : ι → Fin (N+1) := fun i => ⟨b i,Nat.lt_succ_of_le
    ((Finset.le_sup (f:=b) (Finset.mem_univ i)).trans le)⟩
  refine ⟨s,c,sz,fun i hi => (Finset.mem_erase.mp (sub hi)).1,fun u => ?_⟩
  have step (i) (hi : i ∈ s) :
      q i*loss v p u i-q i*loss w p u i ≤ q i*(225*δ*‖u‖^2) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (lossBound bv bw near p i u)).2 (nn i hi)
  have raw := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at raw
  have minimum : g*‖u‖^2 ≤ ∑ i ∈ s, q i * loss w p u i := by
    have base : m*‖u‖^2 ≤ ∑ i ∈ s, q i * loss v p u i := by
      simpa only [testRow,evalProj,loss] using lb u
    unfold g A
    linarith only [base,raw]
  have rounding (i) (hi : i ∈ s) :
      (L:ℝ)*(q i*loss w p u i)-9*‖u‖^2 ≤ ((c i).val:ℝ)*loss w p u i := by
    rw [← mul_assoc]
    exact roundTerm (mul_nonneg (Nat.cast_nonneg _) (nn i hi))
      (by positivity) (abs_le.mp (absRow bw p i u).2).2
  have rr := Finset.sum_le_sum rounding
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at rr
  apply le_trans _ rr
  linarith only [mul_le_mul_of_nonneg_left minimum (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_right large.le (sq_nonneg ‖u‖)]

theorem uniformStrong (no : ∀ v, box v r → ¬closedPass v r p) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ w, box w r → strongWeights w r p N := by
  classical
  let T := {v : ι → E // box v r}
  choose δ dp M h using (fun v : T => localStrong v.property (no _ v.property))
  let U := fun v : T => vicinity v.val (δ v)
  have all : {v : ι → E | box v r} ⊆ ⋃ v, U v := by
    intro v bv
    exact mem_iUnion.mpr ⟨⟨v,bv⟩,fun i j => by simpa using dp ⟨v,bv⟩⟩
  obtain ⟨S,sub⟩ := (compactBox r).elim_finite_subcover U (fun _ => vicinityOpen _ _) all
  refine ⟨S.sup M,fun N le w bw => ?_⟩
  obtain ⟨v,mem⟩ := mem_iUnion.mp (sub bw)
  obtain ⟨hv,e⟩ := mem_iUnion.mp mem
  exact h v N ((Finset.le_sup (f:=M) hv).trans le) w bw (fun i j => (e i j).le)

theorem diagonalEventually (no : closedFree n) :
    ∃ M : ℕ, ∀ N ≥ M, allI n N N = true := by
  classical
  let T := {b : (Fin n × (Fin n → Fin n)) // rooted b.1 b.2}
  choose f hf using (fun b : T => uniformStrong (no _ _ b.property))
  refine ⟨Finset.univ.sup f + 1,fun N le => (allI_iff (by omega)).mpr ?_⟩
  intro a q t x bx
  let b : T := ⟨(a,q),t⟩
  exact useStrong (by omega) bx (hf b N ((Finset.le_sup (f:=f)
    (Finset.mem_univ _)).trans (by omega)) _ bx)

theorem diagonal_iff (n : ℕ) :
    closedFree n ↔ ∃ N : ℕ, 0 < N ∧ allI n N N = true := by
  refine ⟨fun h => ?_,fun ⟨N,p,t⟩ => diagonalFree p t⟩
  obtain ⟨M,h⟩ := diagonalEventually h
  exact ⟨M+1,Nat.succ_pos _,h _ (Nat.le_succ M)⟩

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.useStrong
#print axioms V13.Orbit.Motion.localStrong
#print axioms V13.Orbit.Motion.uniformStrong
#print axioms V13.Orbit.Motion.diagonalEventually
#print axioms V13.Orbit.Motion.diagonal_iff
