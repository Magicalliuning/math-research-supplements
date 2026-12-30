import FiniteBoxes

/-!
Replace the six real coefficients in a strict test by integer weights.
One choice of integer weights works on the full box of the original test.
-/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

variable {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {δ : ℝ} {p : ι → ι} {k : ℕ}

def target (k : ℕ) := 6*cost k+1

def integerTest (v : ι → E) (r : ι) (p : ι → ι) (k N : ℕ) :=
  ∃ (s : Finset ι) (q : ι → Fin (N+1)), s.card ≤ 6 ∧ (∀ i ∈ s, i ≠ r) ∧
    ∀ u : E, target k * ‖u‖^2 ≤ ∑ i ∈ s, ((q i).val:ℝ) * rowK v p k i (projCoord u)

theorem rowMax (bv : box v r) (p : ι → ι) (k : ℕ) (i : ι) (u : E) :
    rowK v p k i (projCoord u) ≤ cost k*‖u‖^2 := by
  have r2 : ‖spoke v i‖^2 ≤ 27/4 := by linarith only [radiusSq bv i]
  have h : ‖spoke v i‖^2 * ‖v i-v (p i)‖^2 ≤ (9:ℝ)^2 :=
    (mul_le_mul r2 (diameterSq bv i (p i)) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have a : loss v p u i ≤ 9*‖u‖^2 :=
    (abs_le.mp (productBound u _ _ (by norm_num) h)).2
  have b : inner ℝ (spoke v i) (v i-v (p i)) ≤ 9 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (le_of_sq_le_sq (by rw [mul_pow];exact h) (by norm_num)))
  rw [rowK_eval]
  unfold cost
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg ‖u‖)
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left b (sq_nonneg ‖u‖),z,sq_nonneg ‖u‖]

theorem roundTerm {θ x B : ℝ} (nn : 0 ≤ θ) (hp : 0 ≤ B) (hx : x ≤ B) :
    θ*x-B ≤ (⌊θ⌋₊:ℝ)*x := by
  have a := Nat.floor_le nn
  have b := Nat.lt_floor_add_one θ
  have h : (θ-(⌊θ⌋₊:ℝ))*x ≤ 1*B :=
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr a) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith only [b]) hp)
  linarith only [h]

theorem localInteger (bv : box v r) (cert : checkAt v r p k δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ w, box w r → close v w δ → integerTest w r p k N := by
  classical
  obtain ⟨s,q,m,sz,act,gap,lb⟩ := cert
  let g := m-(∑ i ∈ s, q i)*cost k*δ
  have gp : 0 < g := sub_pos.mpr gap
  obtain ⟨L,hL⟩ := exists_nat_gt ((target k+s.card*cost k)/g)
  have large := (div_lt_iff₀ gp).mp hL
  let b := fun i => ⌊(L:ℝ)*q i⌋₊
  refine ⟨Finset.univ.sup b,fun N le w bw near => ?_⟩
  let c : ι → Fin (N+1) := fun i => ⟨b i,Nat.lt_succ_of_le
    ((Finset.le_sup (f:=b) (Finset.mem_univ i)).trans le)⟩
  refine ⟨s,c,sz,fun i hi => (act i hi).1,fun u => ?_⟩
  let V := fun i => rowK v p k i (projCoord u)
  let W := fun i => rowK w p k i (projCoord u)
  have step (i) (hi : i ∈ s) :
      q i * V i - q i * W i ≤ q i * (cost k*δ*‖u‖^2) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (rowBound bv bw near p k i u) (act i hi).2
  have raw := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at raw
  have minimum : g*‖u‖^2 ≤ ∑ i ∈ s, q i * W i := by
    have base : m*‖u‖^2 ≤ ∑ i ∈ s, q i * V i := lb u
    unfold g
    linarith only [base,raw]
  have rounding (i) (hi : i ∈ s) :
      (L:ℝ)*(q i*W i)-cost k*‖u‖^2 ≤ ((c i).val:ℝ)*W i := by
    rw [← mul_assoc]
    exact roundTerm (mul_nonneg (Nat.cast_nonneg _) (act i hi).2)
      (by unfold cost;positivity) (rowMax bw p k i u)
  have rr := Finset.sum_le_sum rounding
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at rr
  apply le_trans _ rr
  linarith only [mul_le_mul_of_nonneg_left minimum (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_right large.le (sq_nonneg ‖u‖)]

theorem integerUniform (hc : cover r p k) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ w, box w r → integerTest w r p k N := by
  classical
  obtain ⟨S,checks,sub⟩ := hc
  have existsBound (b : S) := localInteger (checks b.val b.property).1 (checks b.val b.property).2.2
  choose M h using existsBound
  refine ⟨Finset.univ.sup M,fun N le w bw => ?_⟩
  obtain ⟨b,hb,q⟩ := sub w bw
  exact h ⟨b,hb⟩ N ((Finset.le_sup (f:=M) (Finset.mem_univ _)).trans le)
    w bw (fun i j => (q i j).le)

omit [Fintype ι] in
theorem integerRadius {N : ℕ} (pos : 0 < N) (ok : integerTest v r p k N) :
    checkAt v r p k (1/(N:ℝ)) := by
  obtain ⟨s,q,sz,act,h⟩ := ok
  refine ⟨s,fun i => ((q i).val:ℝ),target k,sz,fun i hi => ⟨act i hi,Nat.cast_nonneg _⟩,?_,h⟩
  have sum : (∑ i ∈ s, ((q i).val:ℝ)) ≤ 6*(N:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (N:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact_mod_cast Nat.le_of_lt_succ (q i).isLt
      _ = (s.card:ℝ)*N := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (Nat.cast_nonneg _)
  have np : (0:ℝ) < N := by exact_mod_cast pos
  have cp : 0 ≤ cost k := by unfold cost;positivity
  calc
    _ ≤ (6*N:ℝ)*cost k*(1/N) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right sum cp) (by positivity)
    _ = 6*cost k := by field_simp
    _ < target k := by unfold target;linarith

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.rowMax
#print axioms V13.Orbit.Motion.localInteger
#print axioms V13.Orbit.Motion.integerUniform
#print axioms V13.Orbit.Motion.integerRadius
