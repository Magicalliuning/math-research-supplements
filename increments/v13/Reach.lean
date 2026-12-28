import Chain

noncomputable section
namespace V13
def Bound (n : ℕ) (a b c : ℝ) : Prop :=
  ∀ {K : Set E} {g X Y : E}, Walk K g n X Y → ∀ u : E,
  -inner ℝ u (Y-g) ≤ a*‖X-g‖^2 - b*inner ℝ u (X-g) + c*‖u‖^2

theorem startBound : Bound 0 0 1 0 := by
  intro K g X Y w u
  cases w; simp

theorem quad (V W : E) (d : ℝ) :
    4*d * (inner ℝ W V - d*‖V‖^2) ≤ ‖W‖^2 := by
  have h := sq_nonneg ‖W - (2*d) • V‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith only [h]

theorem transfer {n : ℕ} {a b c a' b' c' : ℝ} (lam : ℝ) (L : 0 < lam)
    (prev : Bound n a b c) (lt : a < lam)
    (e1 : 4*(lam-a)*a' = lam^2)
    (e2 : 4*(lam-a)*b' = 2*lam*b)
    (e3 : 4*(lam-a)*(c'-c) = b^2) : Bound (n+1) a' b' c' := by
  intro K g X Y w u
  cases w with
  | @cons _ _ B _ mem e tail =>
    apply (prev tail u).trans
    have D := sub_pos.mpr lt
    have pos : 0 < 4*(lam-a) := by positivity
    have Q := quad (B-g) (lam • (X-g) - b • u) (lam-a)
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,norm_sub_sq_real (lam • (X-g)) (b • u),
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow |lam|,mul_pow |b|,
      sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u (X-g)] at Q
    unfold canStep at e
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [Q,mul_le_mul_of_nonneg_left e (mul_pos pos L).le,
      congrArg (fun z => z * ‖X-g‖^2) e1,
      congrArg (fun z => z * inner ℝ u (X-g)) e2,
      congrArg (fun z => z * ‖u‖^2) e3]

theorem sectionBound {n : ℕ} {a b c q : ℝ} (cap : Bound n a b c)
    (pos : 0 < a) (cut : a*q^2 + c ≤ 1/3)
    {K : Set E} (h : Body K) {r y : E}
    (w : Walk K (centroid K) (n+1) r y) (ne : r ≠ centroid K)
    (low : ‖r-centroid K‖^2 ≤ -3 * inner ℝ (r-centroid K) (y-centroid K)) :
    ∃ C ∈ K, inner ℝ (r-centroid K) (C-centroid K) = 0 ∧
      q * ‖r-centroid K‖ ≤ ‖C-centroid K‖ := by
  have neg : inner ℝ (r-centroid K) (y-centroid K) < 0 := by
    linarith only [low,sq_pos_of_pos (norm_sub_pos_iff.mpr ne)]
  obtain ⟨C,hC,z,path⟩ := w.centralTail h.convex neg
  have hh := cap path (r-centroid K)
  rw [z,mul_zero,sub_zero] at hh
  refine ⟨C,hC,z,?_⟩
  have key : (q * ‖r-centroid K‖)^2 ≤ ‖C-centroid K‖^2 := by
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [low,hh,mul_le_mul_of_nonneg_right cut (sq_nonneg ‖r-centroid K‖)]
  exact le_trans (le_abs_self _) ((sq_le_sq.mp key).trans_eq (abs_of_nonneg (norm_nonneg _)))

end V13
