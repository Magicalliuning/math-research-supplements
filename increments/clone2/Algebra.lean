import Critical

/-! The other side of each incidence, with independent polar rotations on each edge. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

theorem edge_le (D Y A : Op H) (hy : Y * Yᴴ = A * Aᴴ) :
    pairing D Y ≤ fidelity 1 A (D * Dᴴ) := by
  rw [pairing_symm]
  simpa only [Matrix.one_mul] using overlap_bound 1 A Y D hy.symm

def polarTerm (D A : Op H) := root (Dᴴ * (A * Aᴴ) * D)

theorem edge_max (D A : Op H) :
    ∃ Y : Op H, Y * Yᴴ = A * Aᴴ ∧ Dᴴ * Y = polarTerm D A ∧
      pairing D Y = fidelity 1 A (D * Dᴴ) := by
  obtain ⟨U, hu, he⟩ := square_alignment 1 D A
  simp only [Matrix.mul_one, conjTranspose_conjTranspose] at he
  have hg := marg_right A U hu
  refine ⟨A * U, hg, he, le_antisymm (edge_le _ _ _ hg) ?_⟩
  obtain ⟨V, hv, h⟩ := square_alignment 1 A D
  simp only [Matrix.mul_one, conjTranspose_conjTranspose] at h
  have ht := edge_le A (D * V) D (marg_right D V hv)
  simpa only [fidelity, Matrix.mul_one, conjTranspose_conjTranspose, pairing, h, he] using ht

def returnAt (Z : Hubs H) (x : Cell) (R : Op H) : ℝ :=
  fidelity 1 (Z.single x) R + fidelity 1 Z.sums.whole R / 16 +
    fidelity 1 (Z.sums.row x.1) R / 4 + fidelity 1 (Z.sums.col x.2) R / 4

def flux (Z : Hubs H) (x : Cell) (D : Op H) : Op H :=
  polarTerm D (Z.single x) + (1/16 : ℝ) • polarTerm D Z.sums.whole +
    (1/4 : ℝ) • polarTerm D (Z.sums.row x.1) + (1/4 : ℝ) • polarTerm D (Z.sums.col x.2)

omit [DecidableEq H] in
theorem combine (D a b c d : Op H) :
    pairing D (a + (1/16 : ℝ) • b + (1/4 : ℝ) • c + (1/4 : ℝ) • d) =
    pairing D a + pairing D b / 16 + pairing D c / 4 + pairing D d / 4 := by
  simp only [pairing, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
  ring

theorem realize_flux (Z : Hubs H) (x : Cell) (D : Op H) :
    ∃ Y : Op H, Dᴴ * Y = flux Z x D ∧ pairing D Y = returnAt Z x (D * Dᴴ) ∧
      ∀ W : Op H, pairing W Y ≤ returnAt Z x (W * Wᴴ) := by
  obtain ⟨a, ha, ea, ga⟩ := edge_max D (Z.single x)
  obtain ⟨b, hb, eb, gb⟩ := edge_max D Z.sums.whole
  obtain ⟨c, hc, ec, gc⟩ := edge_max D (Z.sums.row x.1)
  obtain ⟨d, hd, ed, gd⟩ := edge_max D (Z.sums.col x.2)
  refine ⟨a + (1/16 : ℝ) • b + (1/4 : ℝ) • c + (1/4 : ℝ) • d, ?_, ?_, ?_⟩
  · simp only [flux, Matrix.mul_add, Matrix.mul_smul, ea, eb, ec, ed]
  · rw [combine, ga, gb, gc, gd]
    rfl
  · intro W
    rw [combine, returnAt]
    exact add_le_add (add_le_add (add_le_add (edge_le W _ _ ha)
      (div_le_div_of_nonneg_right (edge_le W _ _ hb) (by norm_num)))
      (div_le_div_of_nonneg_right (edge_le W _ _ hc) (by norm_num)))
      (div_le_div_of_nonneg_right (edge_le W _ _ hd) (by norm_num))

theorem payoff_cells (Z : Hubs H) (R : Cell → Op H) :
    payoff R Z = 2 * (∑ x, returnAt Z x (R x)) - quadratic Z := by
  simp only [payoff, quadratic, solo, benefit, Fintype.sum_unique, returnAt,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun j i => fidelity 1 (Z.sums.col j) (R (i,j)))]
  ring

end Clone2
