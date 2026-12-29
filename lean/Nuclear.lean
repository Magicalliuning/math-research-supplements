import BP
import Polar
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section
open Wave.Cube

def liftXY (x y : Col) : Matrix I3 J ℂ := Matrix.of fun i j => if j=0 then x i else y i

theorem pair_separable {K : Mat} (hk : contract K) :
    Sep (pairBlocks 1 Kᴴ K 1) := by
  apply ppt_of_two_three
  constructor
  · apply blocks_pos
    simpa using (complete_block (A:=(1:Mat)) (F:=Kᴴ) (L:=Kᴴ)
      (PosSemidef.one (n:=I3) (R:=ℂ)) (mul_one _) (by simpa using hk.2))
  · rw [pt_blocks]
    exact blocks_pos (complete_block (A:=(1:Mat)) (F:=K) (L:=K) PosSemidef.one (mul_one _) hk.1)

theorem compress_pair (W : Op) (U : Matrix I3 J ℂ) (k l : J) (a b : I3) :
    ((U ⊗ₖ (1:Mat))ᴴ * W * (U ⊗ₖ (1:Mat))) (k,a) (l,b) =
      squeeze W (fun i => U i k) (fun j => U j l) a b := by
  rw [squeeze_ent]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ),Finset.sum_mul]
  rw [Finset.sum_comm]
theorem four_trace (W : Op) (x y : Col) (K : Mat) :
    (W * rowMap (liftXY x y) (pairBlocks 1 Kᴴ K 1)).trace =
    (squeeze W x x).trace + (squeeze W x y * K).trace +
    (squeeze W y x * Kᴴ).trace + (squeeze W y y).trace := by
  rw [rowMap,mv_rect]
  let U := liftXY x y
  let C := (U ⊗ₖ (1:Mat))ᴴ * W * (U ⊗ₖ (1:Mat))
  have a0 : ∀ i j, C (0,i) (0,j) = squeeze W x x i j :=
    fun i j => compress_pair W U 0 0 i j
  have a1 : ∀ i j, C (0,i) (1,j) = squeeze W x y i j :=
    fun i j => compress_pair W U 0 1 i j
  have a2 : ∀ i j, C (1,i) (0,j) = squeeze W y x i j :=
    fun i j => compress_pair W U 1 0 i j
  have a3 : ∀ i j, C (1,i) (1,j) = squeeze W y y i j :=
    fun i j => compress_pair W U 1 1 i j
  change (C * pairBlocks 1 Kᴴ K 1).trace = _
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    a0,a1,a2,a3,Finset.sum_add_distrib]
  have E (l r : J) (i j : I3) : pairBlocks (1:Mat) Kᴴ K 1 (l,i) (r,j) =
      if l=0 then if r=0 then (1:Mat) i j else Kᴴ i j
      else if r=0 then K i j else (1:Mat) i j := by
    fin_cases l <;> fin_cases r <;> rfl
  simp [E,Matrix.one_apply,mul_ite]
  ring

theorem quad_wt {W : Op} (hw : BP W) (x y : Col) {K : Mat} (hk : contract K) :
    0 ≤ wt W x + 2 * (squeeze W x y * K).trace.re + wt W y := by
  have H := bp_sep hw (sep_map (liftXY x y) (pair_separable hk))
  have e : (squeeze W y x * Kᴴ).trace = star (squeeze W x y * K).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,squeeze_h hw.1,trace_mul_comm]
  rw [four_trace,e] at H
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re] at H
  unfold wt
  linarith only [H]
theorem port_scale (x : Col) (r : ℝ) :
    port (r • x) = r • port x := by
  ext ⟨i,a⟩ b
  by_cases e : a=b <;> simp [port,e]
theorem disc_pos {a b c : ℝ} (ha : 0 ≤ a) (h :
    ∀ r : ℝ, 0 ≤ r^2 * a + 2*(r*b) + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with ha|ha
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have hh := h ((-c-1)/b)
    rw [div_mul_cancel₀ _ hb] at hh
    have he := h 0
    linarith
  have hh := mul_nonneg ha.le (h (-b/a))
  field_simp at hh
  linarith
theorem contract_bound {W : Op} (hw : BP W) (x y : Col) (K : Mat) (hk : contract K) :
    (squeeze W x y * K).trace.re ^ 2 ≤ wt W x * wt W y := by
  refine disc_pos (Complex.nonneg_iff.mp (squeeze_pos hw x).trace_nonneg).1 ?_
  intro r
  have h := quad_wt hw (r • x) y hk
  simp only [wt,squeeze,port_scale,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,tr_real_scale] at h
  unfold wt squeeze
  linarith only [h]

theorem frob_bound {W : Op} (hw : BP W) (x y : Col) :
    e2 (squeeze W x y) ≤ wt W x * wt W y :=
  (singular_est (contract_bound hw x y)).1
theorem minors_bound {W : Op} (hw : BP W) (x y : Col) :
    2 * (e2 (squeeze W x y) ^ 2 - e4 (squeeze W x y)) ≤
      (wt W x * wt W y - e2 (squeeze W x y))^2 :=
  (singular_est (contract_bound hw x y)).2

end
end Wave.Witness
#print axioms Wave.Witness.minors_bound

