import Rigid

/-! Two complementary reflection inequalities in the common right coordinates. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

structure Projection (P : Op H) : Prop where
  herm : Pᴴ = P
  idem : P * P = P

theorem reflect_unit {P : Op H} (p : Projection P) :
    1 - (2:ℝ) • P ∈ unitaryGroup H ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, star_trivial, p.herm, two_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul,
    Matrix.mul_add, p.idem]
  abel

theorem reflect_gram {P : Op H} (p : Projection P) (W : Op H) :
    (W - (2:ℝ) • (W * P)) * (W - (2:ℝ) • (W * P))ᴴ = W * Wᴴ := by
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] using
    marg_right W _ (reflect_unit p)

omit [DecidableEq H] in
theorem cut_pair {P : Op H} (p : Projection P) (A W : Op H) :
    pairing A (W * P) = pairing (A * P) (W * P) := by
  rw [pairing, pairing, conjTranspose_mul, p.herm, Matrix.mul_assoc P,
    trace_mul_comm P, Matrix.mul_assoc Aᴴ, Matrix.mul_assoc W, p.idem]

omit [DecidableEq H] in
theorem cut_loss {P : Op H} (p : Projection P) (A W : Op H)
    (hm : mass (A - (2:ℝ) • (W * P)) ≤ mass A) :
    mass (W * P) ≤ pairing (A * P) (W * P) := by
  rw [mass_sub, scale_mass, scale_pair, cut_pair p] at hm
  linarith only [hm]

theorem reflect_cell {R : Cell → Op H} {Z : Hubs H} {X : Cell → Op H} (s : Stable R Z)
    (c : Common R Z X) (x : Cell) {P : Op H} (p : Projection P) :
    mass (X x * P) ≤ pairing (Z.sums.whole * P) (X x * P) := by
  classical
  let Y := Function.update X x (X x - (2:ℝ) • (X x * P))
  have hy : marg Y = R := by
    rw [← c.gram]
    funext i
    by_cases hi : i = x
    · subst i
      simpa only [Y,marg,Function.update_self] using reflect_gram p (X x)
    · simp only [Y,marg,Function.update_of_ne hi]
  have hh := s.globalMax Y hy
  have he : (∑ i, Y i) = Z.sums.whole - (2:ℝ) • (X x * P) := by
    rw [← c.total, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ X (Finset.mem_univ x)]
    have h : (∑ i ∈ Finset.univ.erase x, Y i) = ∑ i ∈ Finset.univ.erase x, X i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [h]
    simp only [Y,Function.update_self]
    abel
  rw [he] at hh
  exact cut_loss p _ _ hh

theorem reflect_global {R : Cell → Op H} {Z : Hubs H} {X : Cell → Op H} (s : Stable R Z)
    (c : Common R Z X) (x : Cell) {P : Op H} (p : Projection P) :
    mass (Z.sums.whole * P) ≤ 16 * quadratic Z * pairing (Z.sums.whole * P) (X x * P) := by
  let B := Z.sums.whole
  have hg : X x * (X x)ᴴ = R x := congrFun c.gram x
  have he : pairing (X x) B = fidelity 1 B (X x * (X x)ᴴ) := by
    rw [pairing_symm, pairing, hg, fidelity, Matrix.mul_one, conjTranspose_conjTranspose]
    exact congrArg (fun M : Op H => M.trace.re) (c.aligned x)
  have hh := cell_change s.strict (s.touched x (X x) hg) rfl he _ (reflect_gram p B)
  have hs : (1/16 : ℝ) • (B - (2:ℝ) • (B * P) - B) = -((1/8 : ℝ) • (B * P)) := by
    rw [sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul]
    norm_num
  change mass (quadratic Z • X x + (1/16:ℝ) • (B - (2:ℝ) • (B * P) - B)) ≤ _ at hh
  rw [hs, ← sub_eq_add_neg, mass_sub, scale_mass, scale_mass, scale_pair, pairing_symm, scale_pair,
    pairing_symm, cut_pair p, pairing_symm] at hh
  change mass (B * P) ≤ 16 * quadratic Z * pairing (B * P) (X x * P)
  linarith only [hh]

end Clone2
