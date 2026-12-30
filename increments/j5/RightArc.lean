import RightEdges
import JointCompact
import Schmidt

/-! Full closure of the signed 1,7,1 arc (U171 / A171).
For all A ≥ 0 and 0 ≤ B ≤ 2, every unitary orientation of the spectrum
(1 + B, 1^7, 1 - A) is separable if and only if A + B²/4 ≤ 1, which is
equivalent to absolute PPT on this entire spectral family.
Credit: Pei Li and Bang-Hai Wang, https://zenodo.org/records/25471971,
derivations-I/05-two-arcs.md. -/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker Real
namespace Qutrit.U171
open U117 U711

/-! ### 1. Local unitary conjugation and qutrit swap -/

def kronOp (U V : RowOp) : Op := U ⊗ₖ V

theorem kron_unitary {U V : RowOp} (hU : IsFrame U) (hV : IsFrame V) :
    (kronOp U V)ᴴ * kronOp U V = 1 ∧ kronOp U V * (kronOp U V)ᴴ = 1 := by
  constructor
  · unfold kronOp
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hU.1,hV.1,one_kronecker_one]
  · unfold kronOp
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hU.2,hV.2,one_kronecker_one]

theorem kron_product (U V : RowOp) (a b : LocalVec) :
    kronOp U V *ᵥ productVec a b = productVec (U *ᵥ a) (V *ᵥ b) := by
  funext ⟨i,j⟩
  simp only [kronOp,mulVec,dotProduct,kroneckerMap_apply,productVec,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring

private theorem mat_outer (A : Op) (v : Ket) :
    A * outer v * Aᴴ = outer (A *ᵥ v) := by
  ext i j
  simp only [outer,vecMulVec_apply,Matrix.mul_apply,conjTranspose_apply,mulVec,dotProduct,
    Pi.star_apply,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _; ring

theorem kron_outer (U V : RowOp) (v : Ket) :
    kronOp U V * outer v * (kronOp U V)ᴴ = outer (kronOp U V *ᵥ v) :=
  mat_outer (kronOp U V) v

theorem conj_sep {K : Op} {A : Op} (hK : ∃ U V : RowOp, K = kronOp U V) (hA : Sep A) :
    Sep (K * A * Kᴴ) := by
  obtain ⟨U,V,rfl⟩ := hK
  induction hA with
  | zero => simp [Sep.zero]
  | product a b =>
    rw [kron_outer,kron_product]
    exact Sep.product (U *ᵥ a) (V *ᵥ b)
  | add _ _ ha hb =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact Sep.add ha hb
  | scale hr _ ha =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Sep.scale hr ha

def swapIx : Ix ≃ Ix := Equiv.prodComm (Fin 3) (Fin 3)
def swapVec (v : Ket) : Ket := fun p => v p.swap
def swapOp (A : Op) : Op := A.submatrix swapIx swapIx

theorem swapOp_add (A B : Op) : swapOp (A + B) = swapOp A + swapOp B := rfl
theorem swapOp_smul (r : ℝ) (A : Op) : swapOp (r • A) = r • swapOp A := rfl
theorem swapOp_one : swapOp (1 : Op) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩; simp [swapOp,swapIx,one_apply,Prod.ext_iff,and_comm]
theorem swapOp_outer (v : Ket) : swapOp (outer v) = outer (swapVec v) := rfl

theorem swapOp_sep {A : Op} (h : Sep A) : Sep (swapOp A) := by
  induction h with
  | zero => exact Sep.zero
  | product a b =>
    have he : swapVec (productVec a b) = productVec b a := by
      funext ⟨i,j⟩; simp [swapVec,productVec,mul_comm]
    rw [swapOp_outer,he]; exact Sep.product b a
  | add _ _ ha hb => exact Sep.add ha hb
  | scale hr _ ha => exact Sep.scale hr ha

theorem basis_unitary (f : Tri → LocalVec) (hf : Schmidt.iso f) :
    ∃ U : RowOp, IsFrame U ∧ ∀ i, U *ᵥ f i = Pi.single i 1 := by
  let U : RowOp := Matrix.of fun i j => star (f i j)
  have hUU : U * Uᴴ = 1 := by
    ext i j
    have hij := hf i j
    simp only [U,Matrix.mul_apply,of_apply,conjTranspose_apply,star_star,one_apply]
    simpa [ip,dotProduct,Pi.star_apply] using hij
  have hU : IsFrame U := ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUU,hUU⟩
  refine ⟨U,hU,fun i => ?_⟩
  funext k
  have hki := hf k i
  simp only [U,mulVec,dotProduct,of_apply,Pi.single_apply]
  simpa [ip,dotProduct,Pi.star_apply] using hki

theorem local_frame_for_Y {Y : Ket} (hY : star Y ⬝ᵥ Y = 1) :
    ∃ (U V : RowOp) (p q t : ℝ),
      IsFrame U ∧ IsFrame V ∧
      0 ≤ t ∧ t ≤ q ∧ q ≤ p ∧ p + q + t = 1 ∧
      kronOp U V *ᵥ Y = fullY p q t := by
  obtain ⟨a,b,s,ha,hb,hanti,hs_nn,hs_sum,hYeq⟩ := Schmidt.decomposition Y hY
  obtain ⟨U,hU,hUa⟩ := basis_unitary a ha
  obtain ⟨V,hV,hVb⟩ := basis_unitary b hb
  refine ⟨U,V,(s 0)^2,(s 1)^2,(s 2)^2,hU,hV,sq_nonneg _,?_,?_,?_,?_⟩
  · exact pow_le_pow_left₀ (hs_nn 2) (hanti (by decide : (1 : Fin 3) ≤ 2)) 2
  · exact pow_le_pow_left₀ (hs_nn 1) (hanti (by decide : (0 : Fin 3) ≤ 1)) 2
  · simpa [Fin.sum_univ_three] using hs_sum
  · rw [hYeq,mulVec_sum]
    funext ⟨i,j⟩
    rw [Finset.sum_apply]
    simp only [mulVec_smul,kron_product,hUa,hVb,Pi.smul_apply,productVec,Pi.single_apply,
      fullY,Zeta2.joinRows,planeY,Fin.sum_univ_three,Complex.real_smul]
    rw [Real.sqrt_sq (hs_nn 0),Real.sqrt_sq (hs_nn 1),Real.sqrt_sq (hs_nn 2)]
    fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Quartic phase average on the canonical Schmidt vector -/

theorem phase_avg_fullY {W : Op} (hpos : PositiveOnProducts (pairing W))
    {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    0 ≤ pairing W (outer (fullY p q t)) +
      √(p * q) * ((W (0,1) (0,1)).re + (W (1,0) (1,0)).re) +
      √(p * t) * ((W (0,2) (0,2)).re + (W (2,0) (2,0)).re) +
      √(q * t) * ((W (1,2) (1,2)).re + (W (2,1) (2,1)).re) := by
  let c : Tri → ℝ := ![√(√p),√(√q),√(√t)]
  have hc_sq (i : Tri) : (c i)^2 = ![√p,√q,√t] i := by
    fin_cases i <;> simp [c,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hc_nn (i : Tri) : 0 ≤ c i := by fin_cases i <;> exact Real.sqrt_nonneg _
  let ζ (a : Fin 4) : ℂ := Complex.I ^ (a : ℕ)
  let u (a b : Fin 4) : LocalVec := ![((c 0 : ℂ) * ζ a),((c 1 : ℂ) * ζ b),(c 2 : ℂ)]
  let v (a b : Fin 4) : LocalVec := star (u a b)
  let M : Op := ((16 : ℝ)⁻¹) • ∑ a : Fin 4, ∑ b : Fin 4, outer (productVec (u a b) (v a b))
  have hM_sep : Sep M := by
    refine Sep.scale (by norm_num) (sep_sum Finset.univ _ fun a _ =>
      sep_sum Finset.univ _ fun b _ => Sep.product (u a b) (v a b))
  have hsum_I : ∑ a : Fin 4, ζ a = 0 := by
    simp [ζ,Fin.sum_univ_four,pow_succ,Complex.I_sq]
  have hsum_I2 : ∑ a : Fin 4, ζ a * ζ a = 0 := by
    simp [ζ,Fin.sum_univ_four,pow_succ,Complex.I_sq]
  have hsum_char_gen (idx : Tri) (i j k l : Tri) :
      ∑ a : Fin 4,
        (if i = idx then ζ a else 1) * (if j = idx then star (ζ a) else 1) *
        (if k = idx then star (ζ a) else 1) * (if l = idx then ζ a else 1) =
      if ((if i = idx then (1 : ℤ) else 0) + (if l = idx then 1 else 0) -
          (if j = idx then 1 else 0) - (if k = idx then 1 else 0) = 0) then 4 else 0 := by
    by_cases hi : i = idx <;> by_cases hj : j = idx <;> by_cases hk : k = idx <;> by_cases hl : l = idx <;>
      simp [hi,hj,hk,hl,ζ,Fin.sum_univ_four,pow_succ,Complex.I_sq,Complex.star_def,Complex.conj_I] <;>
      norm_num
  have hM_eq : M = outer (fullY p q t) +
      √(p * q) • (Matrix.single (0,1) (0,1) 1 + Matrix.single (1,0) (1,0) 1) +
      √(p * t) • (Matrix.single (0,2) (0,2) 1 + Matrix.single (2,0) (2,0) 1) +
      √(q * t) • (Matrix.single (1,2) (1,2) 1 + Matrix.single (2,1) (2,1) 1) := by
    have hcoeff (a b : Fin 4) (i j k l : Tri) :
        (u a b i * star (u a b j)) * star (u a b k * star (u a b l)) =
        ((c i * c j * c k * c l : ℝ) : ℂ) *
        ((if i = 0 then ζ a else 1) * (if j = 0 then star (ζ a) else 1) *
         (if k = 0 then star (ζ a) else 1) * (if l = 0 then ζ a else 1)) *
        ((if i = 1 then ζ b else 1) * (if j = 1 then star (ζ b) else 1) *
         (if k = 1 then star (ζ b) else 1) * (if l = 1 then ζ b else 1)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [u,Complex.star_def,Complex.conj_ofReal] <;> ring
    have hsum_char := hsum_char_gen 0
    have hsum_char1 := hsum_char_gen 1
    have hbal (i j k l : Tri) :
        ((if i = 0 then (1 : ℤ) else 0) + (if l = 0 then 1 else 0) -
         (if j = 0 then 1 else 0) - (if k = 0 then 1 else 0) = 0 ∧
         (if i = 1 then (1 : ℤ) else 0) + (if l = 1 then 1 else 0) -
         (if j = 1 then 1 else 0) - (if k = 1 then 1 else 0) = 0) ↔
        ((i = j ∧ k = l) ∨ (i = k ∧ j = l)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
    have h0 := hc_sq 0; have h1 := hc_sq 1; have h2 := hc_sq 2
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at h0 h1 h2
    ext ⟨i,j⟩ ⟨k,l⟩
    have hMij : M (i,j) (k,l) = ((16 : ℝ)⁻¹ : ℂ) * ((c i * c j * c k * c l : ℝ) : ℂ) *
        (∑ a : Fin 4, (if i = 0 then ζ a else 1) * (if j = 0 then star (ζ a) else 1) *
          (if k = 0 then star (ζ a) else 1) * (if l = 0 then ζ a else 1)) *
        (∑ b : Fin 4, (if i = 1 then ζ b else 1) * (if j = 1 then star (ζ b) else 1) *
          (if k = 1 then star (ζ b) else 1) * (if l = 1 then ζ b else 1)) := by
      simp only [M,outer,vecMulVec_apply,v,Complex.real_smul,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      have hc := hcoeff a b i j k l
      simp only [productVec,v,Pi.star_apply] at hc ⊢
      rw [hc]
      push_cast; ring
    rw [hMij,hsum_char,hsum_char1]
    by_cases hcond : (i = j ∧ k = l) ∨ (i = k ∧ j = l)
    · obtain ⟨hc0,hc1⟩ := (hbal i j k l).mpr hcond
      rw [if_pos hc0,if_pos hc1]
      have h16 : ((16 : ℝ)⁻¹ : ℂ) * ((c i * c j * c k * c l : ℝ) : ℂ) * 4 * 4 =
          ((c i * c j * c k * c l : ℝ) : ℂ) := by push_cast; ring
      rw [h16]
      have hsq_eq (x : Tri) : c x * c x = ![√p,√q,√t] x := by
        rw [← sq]; exact hc_sq x
      have hval_diag (x : Tri) : (![√p,√q,√t] x : ℝ) = (fullY p q t (x,x)).re := by
        fin_cases x <;> simp [fullY,Zeta2.joinRows,planeY]
      rcases hcond with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have he : c i * c i * c k * c k = ![√p,√q,√t] i * ![√p,√q,√t] k := by
          rw [← hsq_eq i,← hsq_eq k]; ring
        rw [he]
        fin_cases i <;> fin_cases k <;>
          simp [outer,vecMulVec_apply,fullY,Zeta2.joinRows,planeY,Matrix.single_apply,
            Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
      · by_cases hik : i = j
        · subst j
          have he : c i * c i * c i * c i = ![√p,√q,√t] i * ![√p,√q,√t] i := by
            rw [← hsq_eq i]; ring
          rw [he]
          fin_cases i <;>
            simp [outer,vecMulVec_apply,fullY,Zeta2.joinRows,planeY,Matrix.single_apply,
              Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
        · have he : c i * c j * c i * c j = ![√p,√q,√t] i * ![√p,√q,√t] j := by
            rw [← hsq_eq i,← hsq_eq j]; ring
          rw [he]
          fin_cases i <;> fin_cases j <;> (try exact (hik rfl).elim) <;>
            simp [outer,vecMulVec_apply,fullY,Zeta2.joinRows,planeY,Matrix.single_apply,
              Complex.real_smul,Real.sqrt_mul hp,Real.sqrt_mul hq,mul_comm]
    · have hnot : ¬ ((if i = 0 then (1 : ℤ) else 0) + (if l = 0 then 1 else 0) -
          (if j = 0 then 1 else 0) - (if k = 0 then 1 else 0) = 0 ∧
          (if i = 1 then (1 : ℤ) else 0) + (if l = 1 then 1 else 0) -
          (if j = 1 then 1 else 0) - (if k = 1 then 1 else 0) = 0) :=
        fun h => hcond ((hbal i j k l).mp h)
      have hLHS0 : ((16 : ℝ)⁻¹ : ℂ) * ((c i * c j * c k * c l : ℝ) : ℂ) *
          (if (if i = 0 then (1 : ℤ) else 0) + (if l = 0 then 1 else 0) -
            (if j = 0 then 1 else 0) - (if k = 0 then 1 else 0) = 0 then (4 : ℂ) else 0) *
          (if (if i = 1 then (1 : ℤ) else 0) + (if l = 1 then 1 else 0) -
            (if j = 1 then 1 else 0) - (if k = 1 then 1 else 0) = 0 then (4 : ℂ) else 0) = 0 := by
        by_cases hA : (if i = 0 then (1 : ℤ) else 0) + (if l = 0 then 1 else 0) -
            (if j = 0 then 1 else 0) - (if k = 0 then 1 else 0) = 0
        · rw [if_neg (fun hB => hnot ⟨hA,hB⟩),mul_zero]
        · rw [if_neg hA,mul_zero,zero_mul]
      rw [hLHS0]
      push Not at hcond
      have hneq1 : ¬ (i = j ∧ k = l) := fun ⟨h1,h2⟩ => hcond.1 h1 h2
      have hneq2 : ¬ (i = k ∧ j = l) := fun ⟨h1,h2⟩ => hcond.2 h1 h2
      have hY0 : fullY p q t (i,j) * star (fullY p q t (k,l)) = 0 := by
        by_cases hij : i = j
        · have hkl : k ≠ l := fun h => hneq1 ⟨hij,h⟩
          have : fullY p q t (k,l) = 0 := by
            fin_cases k <;> fin_cases l <;>
              first
              | exact (hkl rfl).elim
              | simp [fullY,Zeta2.joinRows,planeY]
          simp [this]
        · have : fullY p q t (i,j) = 0 := by
            fin_cases i <;> fin_cases j <;>
              first
              | exact (hij rfl).elim
              | simp [fullY,Zeta2.joinRows,planeY]
          simp [this]
      have hne_ij_kl : (i,j) ≠ (k,l) := fun h => hneq2 (Prod.ext_iff.mp h)
      have hsingle0 (p0 : Ix) : Matrix.single p0 p0 (1 : ℂ) (i,j) (k,l) = 0 := by
        rw [Matrix.single_apply]
        split_ifs with h
        · exfalso; exact hne_ij_kl (h.1.symm.trans h.2)
        · rfl
      simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,outer,vecMulVec_apply,
        Pi.star_apply,hY0,hsingle0,add_zero,mul_zero]
  have hev := hM_sep.evaluate hpos
  rw [hM_eq] at hev
  have hsingle (p0 : Ix) : pairing W (Matrix.single p0 p0 1) = (W p0 p0).re := by
    change (Matrix.trace (W * Matrix.single p0 p0 1)).re = _
    rw [Matrix.trace_mul_single,MulOpposite.op_one,one_smul]
  simpa only [map_add,map_smul,smul_eq_mul,hsingle] using hev

/-! ### 3. Elementary scalar bounds from the quartic test and marginals -/

private theorem right_rA_rC_ub {p q t a c : ℝ}
    (ht0 : 0 ≤ t) (ht_lt : t < 1/5) (hq0 : 0 ≤ q) (hqp : q ≤ p) (hsum : p + q + t = 1)
    (ha_pos : 0 < a) (hc_pos : 0 < c) :
    a * √(p * q) + c * √(p * t) ≤
      a * (1 - t) / 2 + c * √(t * (1 - t) / 2) + c^2 * t / (8 * a) := by
  have hp0 : 0 ≤ p := hq0.trans hqp
  have h1mt : 0 < 1 - t := by linarith
  let s := p - q
  have hpq_ub : √(p * q) ≤ (1 - t) / 2 - s^2 / (4 * (1 - t)) := by
    have hnn : 0 ≤ (1 - t) / 2 - s^2 / (4 * (1 - t)) := by
      have hs_le : s ≤ 1 - t := by unfold s; linarith
      have hs_nn : 0 ≤ s := by unfold s; linarith
      rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
      have hs2 : s^2 ≤ (1 - t)^2 := by nlinarith only [hs_nn,hs_le]
      linarith only [hs2,sq_nonneg (1 - t)]
    apply le_of_sq_le_sq _ hnn
    rw [Real.sq_sqrt (mul_nonneg hp0 hq0)]
    have he : p * q = ((1 - t)^2 - s^2) / 4 := by
      rw [show p = (1 - t + s) / 2 by unfold s; linarith,
          show q = (1 - t - s) / 2 by unfold s; linarith]; ring
    rw [he]
    have hsq : 0 ≤ (s^2 / (4 * (1 - t)))^2 := sq_nonneg _
    have hid : ((1 - t) / 2 - s^2 / (4 * (1 - t)))^2 =
        ((1 - t)^2 - s^2) / 4 + (s^2 / (4 * (1 - t)))^2 := by
      field_simp [h1mt.ne']; ring
    linarith only [hsq,hid]
  by_cases htz : t = 0
  · have hhalf : √(p * q) ≤ (1 - t) / 2 :=
      hpq_ub.trans (by linarith [div_nonneg (sq_nonneg s) (show 0 ≤ 4 * (1 - t) by positivity)])
    simp only [htz,zero_mul,mul_zero,zero_div,Real.sqrt_zero,add_zero,sub_zero] at hhalf ⊢
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hhalf ha_pos.le
  have htpos : 0 < t := ht0.lt_of_ne (Ne.symm htz)
  let x0 := t * (1 - t) / 2
  have hx0 : 0 < x0 := by unfold x0; positivity
  have hsx : 0 < √x0 := Real.sqrt_pos.mpr hx0
  have hpt_lin : √(p * t) ≤ √x0 + s * t / (4 * √x0) := by
    have hpt_eq : p * t = x0 + s * t / 2 := by
      rw [show p = (1 - t + s) / 2 by unfold s; linarith]; unfold x0; ring
    have hrhs_nn : 0 ≤ √x0 + s * t / (4 * √x0) := by
      have hs_nn : 0 ≤ s := by unfold s; linarith
      positivity
    apply le_of_sq_le_sq _ hrhs_nn
    rw [Real.sq_sqrt (mul_nonneg hp0 ht0),hpt_eq]
    have hsq : (√x0 + s * t / (4 * √x0))^2 = x0 + s * t / 2 + (s * t / (4 * √x0))^2 := by
      field_simp [hsx.ne']; rw [Real.sq_sqrt hx0.le]; ring
    rw [hsq]; linarith only [sq_nonneg (s * t / (4 * √x0))]
  have hsq_comp : -a * s^2 / (4 * (1 - t)) + c * s * t / (4 * √x0) ≤ c^2 * t / (8 * a) := by
    have ht_eq : t * (1 - t) = 2 * (√x0)^2 := by
      rw [Real.sq_sqrt hx0.le]; unfold x0; ring
    have hdiff : c^2 * t / (8 * a) - (-a * s^2 / (4 * (1 - t)) + c * s * t / (4 * √x0)) =
        (c * √x0 - a * s)^2 / (4 * a * (1 - t)) := by
      have h1 : c^2 * t / (8 * a) = c^2 * (√x0)^2 / (4 * a * (1 - t)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination 4 * a * c^2 * ht_eq
      have h2 : c * s * t / (4 * √x0) = 2 * a * c * s * √x0 / (4 * a * (1 - t)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination 4 * a * c * s * ht_eq
      rw [h1,h2]
      field_simp [ha_pos.ne',h1mt.ne']
      ring
    have hnn : 0 ≤ (c * √x0 - a * s)^2 / (4 * a * (1 - t)) := by positivity
    linarith only [hdiff,hnn]
  have h1 := mul_le_mul_of_nonneg_left hpq_ub ha_pos.le
  have h2 := mul_le_mul_of_nonneg_left hpt_lin hc_pos.le
  have h3 : a * ((1 - t) / 2 - s^2 / (4 * (1 - t))) + c * (√x0 + s * t / (4 * √x0)) =
      a * (1 - t) / 2 + c * √x0 + (-a * s^2 / (4 * (1 - t)) + c * s * t / (4 * √x0)) := by ring
  linarith only [h1,h2,h3,hsq_comp]

theorem right_u_lt_bound {b p q t u : ℝ}
    (hb_lo : 1/2 < b) (hb_hi : b < 1)
    (ht0 : 0 ≤ t) (htq : t ≤ q) (hqp : q ≤ p) (hsum : p + q + t = 1)
    (hsq_gt : 2/5 < √(p * q))
    (hmu_ineq : ∀ μ : ℝ, μ = min 1 (2 * (1 - √(t / q))) →
      μ * ((1 - b^2) * u + 2 * b^2 * t) / (1 + b^2) < 1 - b / ((1 + b^2) * √(p * q))) :
    t < 1/5 ∧ q > t ∧ u < (1 - 6 * t) / 3 := by
  have hp0 : 0 ≤ p := ht0.trans (htq.trans hqp)
  have hq0 : 0 ≤ q := ht0.trans htq
  have hpq_gt : 4/25 < p * q := by
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2/5) hsq_gt
    rw [Real.mul_self_sqrt (mul_nonneg hp0 hq0)] at this; linarith
  have hq_gt_t : t < q := by
    by_contra! hqt
    have hqt' : q = t := le_antisymm hqt htq
    rw [hqt'] at hsum hpq_gt
    have hp_eq : p = 1 - 2 * t := by linarith
    rw [hp_eq] at hpq_gt
    nlinarith [sq_nonneg (t - 1/4)]
  have hq_pos : 0 < q := ht0.trans_lt hq_gt_t
  have hsq_pos : 0 < √(p * q) := (by norm_num : (0 : ℝ) < 2/5).trans hsq_gt
  have hsq_le_half : √(p * q) ≤ (1 - t) / 2 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Real.sq_sqrt (mul_nonneg hp0 hq0)]
    nlinarith [sq_nonneg (p - q),hsum]
  have ht_lt : t < 1/5 := by
    have : 2/5 < (1 - t) / 2 := hsq_gt.trans_le hsq_le_half
    linarith
  let μ := min 1 (2 * (1 - √(t / q)))
  have hrt_lt1 : √(t / q) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one,one_pow]
    exact (div_lt_one hq_pos).mpr hq_gt_t
  have hμ_pos : 0 < μ := lt_min zero_lt_one (by linarith)
  have hμ_le1 : μ ≤ 1 := min_le_left _ _
  have hineq0 := hmu_ineq μ rfl
  have h1b2 : 0 < 1 + b^2 := by positivity
  have h1mb2 : 0 < 1 - b^2 := by nlinarith
  have hineq1 : μ * ((1 - b^2) * u + 2 * b^2 * t) < 1 + b^2 - b / √(p * q) := by
    have := mul_lt_mul_of_pos_right hineq0 h1b2
    field_simp [h1b2.ne',hsq_pos.ne'] at this ⊢
    linarith
  have hmono_b : (1 + b^2 - b / √(p * q)) / (1 - b^2) < (5/4 - (1/2) / √(p * q)) / (3/4) := by
    let S := 1 / √(p * q)
    have hS : 2 ≤ S := by
      unfold S; rw [le_div_iff₀ hsq_pos]; linarith
    have hfac : (5/4 - S / 2) * (1 - b^2) - (1 + b^2 - S * b) * (3/4) =
        (b - 1/2) * ((1 - b) + (S - 2) * (b + 2) / 2) := by ring
    have hpos : 0 < (b - 1/2) * ((1 - b) + (S - 2) * (b + 2) / 2) :=
      mul_pos (by linarith) (by nlinarith)
    have hlt : (1 + b^2 - S * b) * (3/4) < (5/4 - S / 2) * (1 - b^2) := by linarith
    have he1 : (1 + b^2 - b / √(p * q)) / (1 - b^2) = (1 + b^2 - S * b) / (1 - b^2) := by
      unfold S; ring
    have he2 : (5/4 - (1/2) / √(p * q)) / (3/4) = (5/4 - S / 2) / (3/4) := by
      unfold S; ring
    rw [he1,he2,div_lt_div_iff₀ h1mb2 (by norm_num)]; exact hlt
  have hmono_t : (1/2) / (3/4) * t ≤ (2 * b^2) / (1 - b^2) * t := by
    have : 1/2 ≤ 2 * b^2 := by nlinarith
    have : (1/2) / (3/4) ≤ (2 * b^2) / (1 - b^2) := by
      rw [div_le_div_iff₀ (by norm_num) h1mb2]; nlinarith
    exact mul_le_mul_of_nonneg_right this ht0
  have hu_frac : u < (5 - 2 / √(p * q)) / (3 * μ) - 2 * t / 3 := by
    have h1 : u < (1 + b^2 - b / √(p * q)) / (μ * (1 - b^2)) - (2 * b^2) / (1 - b^2) * t := by
      have hpos : 0 < μ * (1 - b^2) := mul_pos hμ_pos h1mb2
      rw [lt_sub_iff_add_lt,show (2 * b^2) / (1 - b^2) * t = (μ * (2 * b^2 * t)) / (μ * (1 - b^2)) by
        field_simp [hμ_pos.ne',h1mb2.ne'],lt_div_iff₀ hpos,add_mul,
        div_mul_cancel₀ _ hpos.ne']
      linarith
    have h2 : (1 + b^2 - b / √(p * q)) / (μ * (1 - b^2)) < (5 - 2 / √(p * q)) / (3 * μ) := by
      rw [show (1 + b^2 - b / √(p * q)) / (μ * (1 - b^2)) =
            μ⁻¹ * ((1 + b^2 - b / √(p * q)) / (1 - b^2)) by
            field_simp [hμ_pos.ne',h1mb2.ne',hsq_pos.ne'],
          show (5 - 2 / √(p * q)) / (3 * μ) =
            μ⁻¹ * ((5/4 - (1/2) / √(p * q)) / (3/4)) by
            field_simp [hμ_pos.ne',hsq_pos.ne']; ring]
      exact mul_lt_mul_of_pos_left hmono_b (inv_pos.mpr hμ_pos)
    linarith
  refine ⟨ht_lt,hq_gt_t,?_⟩
  by_cases hμ1 : μ = 1
  · rw [hμ1,mul_one] at hu_frac
    have h2sq : 4 + 4 * t ≤ 2 / √(p * q) := by
      have h1 : 4 / (1 - t) ≤ 2 / √(p * q) := by
        rw [div_le_div_iff₀ (by linarith) hsq_pos]; linarith
      have h2 : 4 + 4 * t ≤ 4 / (1 - t) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
      exact h2.trans h1
    linarith
  · have hμ_eq : μ = 2 * (1 - √(t / q)) := by
      unfold μ at hμ1 ⊢
      exact min_eq_right (le_of_not_ge fun hge => hμ1 (min_eq_left hge))
    by_contra! hu_ge
    rw [hμ_eq] at hu_frac
    rw [show (5 - 2 / √(p * q)) / (3 * (2 * (1 - √(t / q)))) =
        (5 - 2 / √(p * q)) / (2 * (1 - √(t / q))) / 3 by
      field_simp [(show 0 < 1 - √(t / q) by linarith).ne',hsq_pos.ne']] at hu_frac
    have hstep1 : 1 - 4 * t < (5 - 2 / √(p * q)) / (2 * (1 - √(t / q))) := by linarith
    have hstep2 : (2 - 8 * t) * (1 - √(t / q)) < 5 - 2 / √(p * q) := by
      have hpos2 : 0 < 2 * (1 - √(t / q)) := by linarith
      have := mul_lt_mul_of_pos_right hstep1 hpos2
      rw [div_mul_cancel₀ _ hpos2.ne'] at this
      linarith
    have hsq_tq : √(p * q) * √(t / q) = √(p * t) := by
      rw [← Real.sqrt_mul (mul_nonneg hp0 hq0),
        show p * q * (t / q) = p * t by field_simp [hq_pos.ne']]
    have hstep3 : 1/2 < rA t * √(p * q) + rC t * √(p * t) := by
      have := mul_lt_mul_of_pos_right hstep2 hsq_pos
      have hcan : (2 / √(p * q)) * √(p * q) = 2 := div_mul_cancel₀ _ hsq_pos.ne'
      unfold rA rC
      nlinarith [hsq_tq,hcan]
    -- Upper bound a*√(pq) + c*√(pt) using s := p - q
    let a := rA t
    let c := rC t
    have ha_pos : 0 < a := by unfold a rA; linarith
    have hc_pos : 0 < c := by unfold c rC; linarith
    have hcomb := right_rA_rC_ub ht0 ht_lt hq0 hqp hsum ha_pos hc_pos
    have hlt_Y : rY t < 8 * a * c * √(t * (1 - t) / 2) := by
      have h4 := hstep3.trans_le hcomb
      have := mul_lt_mul_of_pos_left h4 (show 0 < 8 * a by positivity)
      unfold rY
      change 4 * a - 4 * a^2 * (1 - t) - c^2 * t < _
      field_simp [ha_pos.ne'] at this
      linarith
    have hYpos : 0 < rY t := rY_strict ht0 ht_lt.le
    have hZneg : rZ t < 0 := by
      have hsq := mul_self_lt_mul_self hYpos.le hlt_Y
      have hrr : (8 * a * c * √(t * (1 - t) / 2))^2 = 32 * a^2 * c^2 * t * (1 - t) := by
        rw [mul_pow,Real.sq_sqrt (div_nonneg (mul_nonneg ht0 (by linarith)) (by norm_num))]; ring
      unfold rZ
      change (rY t)^2 - 32 * a^2 * c^2 * t * (1 - t) < 0
      nlinarith only [hsq,hrr]
    linarith only [rZ_strict ht0 ht_lt.le,hZneg]

/-! ### 4. Maximizer over b ∈ [0,1] and trace-1 block-positive witnesses -/

theorem diag_perturbation_bound {V : Frame} {w : Spec} {b : ℝ}
    (hW : Joint.Witness V w) (hb_lo : 0 < b) (hb_hi : b < 1)
    (hβ : w 0 = -b * w 8)
    (hmax : ∀ (V' : Frame) (w' : Spec), Joint.Witness V' w' →
      (1 - b^2) * w' 8 - 2 * b * w' 0 ≤ (1 + b^2) * w 8)
    (side : Bool) :
    let W := orbit V w
    let X := V.col 8
    let Y := V.col 0
    let m := if side then ∑ k : Tri, (W (2,k) (2,k)).re else ∑ k : Tri, (W (k,2) (k,2)).re
    let uX := if side then sqLen (Zeta2.strand X 2) else sqLen (fun i => X (i,2))
    let uY := if side then sqLen (Zeta2.strand Y 2) else sqLen (fun i => Y (i,2))
    m = ((1 - b^2) * uX + 2 * b^2 * uY) / (1 + b^2) := by
  intro W X Y m uX uY
  have hα_pos : 0 < w 8 := Joint.top_positive hW.2.1 hW.2.2.1
  have h1b2 : 0 < 1 + b^2 := by positivity
  let e2 : LocalVec := Pi.single 2 1
  let P (ε : ℝ) : RowOp := 1 + ε • mark e2
  let K (ε : ℝ) : Op := if side then kronOp (P ε) 1 else kronOp 1 (P ε)
  have hK_herm (ε : ℝ) : (K ε).IsHermitian := by
    have hP : (P ε).IsHermitian := (isHermitian_one).add ((posSemidef_vecMulVec_self_star e2).1.smul (by rfl))
    unfold K; split_ifs <;>
      simp [IsHermitian,kronOp,conjTranspose_kronecker,hP.eq]
  have hW_herm : W.IsHermitian := by
    rw [IsHermitian,show W = orbit V w from rfl,orbit,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply,hij,eq_comm]
  have hK_apply (ε : ℝ) (z : Ket) (i j : Tri) :
      (K ε *ᵥ z) (i,j) = (1 + ε * if (if side then i else j) = 2 then 1 else 0) * z (i,j) := by
    cases side <;> fin_cases i <;> fin_cases j <;>
      simp [K,kronOp,P,e2,mark,vecMulVec_apply,mulVec,dotProduct,
        Fintype.sum_prod_type,Fin.sum_univ_three,one_apply,Complex.real_smul]
  have hW_eig (k : Fin 9) : W *ᵥ V.col k = (w k : ℂ) • V.col k := by
    have hcol : Vᴴ *ᵥ V.col k = Pi.single k 1 := by
      funext j
      have := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ => M j k) hW.1.1
      simpa [Matrix.mul_apply,mulVec,dotProduct,one_apply,Pi.single_apply] using this
    change (V * diagonal (fun i => (w i : ℂ)) * Vᴴ) *ᵥ V.col k = _
    rw [Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,hcol]
    funext p
    simp [mulVec,dotProduct,diagonal_apply,Pi.single_apply,mul_comm]
  have hpos_eps (ε : ℝ) : PositiveOnProducts (pairing (K ε * W * (K ε)ᴴ)) := by
    intro a b0
    have h1 : pairing (K ε * W * (K ε)ᴴ) (outer (productVec a b0)) =
        pairing W (outer ((K ε)ᴴ *ᵥ productVec a b0)) := by
      change (Matrix.trace (K ε * W * (K ε)ᴴ * outer (productVec a b0))).re = _
      rw [Matrix.mul_assoc (K ε * W),trace_mul_cycle,trace_mul_comm]
      have hout := mat_outer (K ε)ᴴ (productVec a b0)
      rw [conjTranspose_conjTranspose] at hout
      rw [hout]; rfl
    rw [h1,(hK_herm ε).eq]
    have hprod : K ε *ᵥ productVec a b0 =
        if side then productVec (P ε *ᵥ a) b0 else productVec a (P ε *ᵥ b0) := by
      unfold K; split_ifs <;> simp [kron_product]
    rw [hprod]
    split_ifs <;> exact (block_iff V w).mp hW.2.2.2 _ _
  -- Evaluate tr(K ε * W * K ε) as a quadratic in ε
  have htr_eps (ε : ℝ) : tr (K ε * W * (K ε)ᴴ) = 1 + (2 * ε + ε^2) * m := by
    have hsum1 : ∑ p : Ix, (W p p).re = 1 := by
      have ht : tr W = 1 := by rw [trace_orbit hW.1]; exact hW.2.2.1
      simpa [tr,Matrix.trace,Matrix.diag_apply,Complex.re_sum] using ht
    have hdiag (p : Ix) : (K ε * W * (K ε)ᴴ) p p =
        ((1 + ε * if (if side then p.1 else p.2) = 2 then 1 else 0)^2 : ℝ) * W p p := by
      rw [(hK_herm ε).eq]
      rcases p with ⟨i,j⟩
      cases side <;> fin_cases i <;> fin_cases j <;>
        simp [K,kronOp,P,e2,mark,vecMulVec_apply,Matrix.mul_apply,
          Fintype.sum_prod_type,Fin.sum_univ_three,one_apply,Complex.real_smul] <;> ring
    change (Matrix.trace (K ε * W * (K ε)ᴴ)).re = _
    simp only [Matrix.trace,diag_apply,hdiag,Complex.re_sum,Complex.re_ofReal_mul]
    have hsplit : ∑ p : Ix, (1 + ε * if (if side then p.1 else p.2) = 2 then 1 else 0)^2 * (W p p).re =
        ∑ p : Ix, (W p p).re + (2 * ε + ε^2) * ∑ p : Ix, (if (if side then p.1 else p.2) = 2 then (W p p).re else 0) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      split_ifs <;> ring
    have hm_eq : ∑ p : Ix, (if (if side then p.1 else p.2) = 2 then (W p p).re else 0) = m := by
      cases side <;> simp [m,Fintype.sum_prod_type,Fin.sum_univ_three]
    rw [hsplit,hsum1,hm_eq]
  -- Clean quadratic g(ε) = ε * L + ε² * C ≤ 0 for |ε| small ⇒ L = 0!
  let L : ℝ := 2 * (1 - b^2) * w 8 * uX - 4 * b * w 0 * uY - 2 * (1 + b^2) * w 8 * m
  have hg_quad : ∀ ε : ℝ, 0 < tr (K ε * W * (K ε)ᴴ) →
      ε * L + ε^2 * ((1 - b^2) * (energy W (fun p => if (if side then p.1 else p.2) = 2 then X p else 0)) -
        2 * b * (energy W (fun p => if (if side then p.1 else p.2) = 2 then Y p else 0)) -
        (1 + b^2) * w 8 * m) ≤ 0 := by
    intro ε htr_pos
    let c := tr (K ε * W * (K ε)ᴴ)
    let W' : Op := c⁻¹ • (K ε * W * (K ε)ᴴ)
    have hW'_h : W'.IsHermitian := by
      rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,hW_herm.eq,(hK_herm ε).eq,← Matrix.mul_assoc,
        show W' = c⁻¹ • (K ε * W * (K ε)ᴴ) from rfl,(hK_herm ε).eq]
    obtain ⟨V',w',hV',hw'_m,hW'_eq⟩ := decompose hW'_h
    have htr' : total w' = 1 := by
      have : tr W' = total w' := by rw [hW'_eq,trace_orbit hV']; rfl
      rw [← this,show W' = c⁻¹ • (K ε * W * (K ε)ᴴ) from rfl,map_smul,smul_eq_mul,
        inv_mul_cancel₀ htr_pos.ne']
    have hbl' : Block V' w' := by
      apply (block_iff V' w').mpr
      rw [← hW'_eq]
      intro a b0
      change 0 ≤ pairing (c⁻¹ • (K ε * W * (K ε)ᴴ)) _
      have he : pairing (c⁻¹ • (K ε * W * (K ε)ᴴ)) (outer (productVec a b0)) =
          c⁻¹ * pairing (K ε * W * (K ε)ᴴ) (outer (productVec a b0)) := by
        change (Matrix.trace (c⁻¹ • (K ε * W * (K ε)ᴴ) * outer (productVec a b0))).re = _
        rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl
      rw [he]
      exact mul_nonneg (inv_pos.mpr htr_pos).le (hpos_eps ε a b0)
    have hm' := hmax V' w' ⟨hV',hw'_m,htr',hbl'⟩
    have hX_le : pairing W' (outer X) ≤ w' 8 := by
      rw [hW'_eq,spectral_price]
      have hds : ∑ k, Complex.normSq (overlap (V'.col k) X) = 1 := by
        have := (doubly hV' hW.1)
        exact (mem_doublyStochastic_iff_sum.mp this).2.1 8
      calc ∑ k, w' k * Complex.normSq (overlap (V'.col k) X)
          ≤ ∑ k, w' 8 * Complex.normSq (overlap (V'.col k) X) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
              (hw'_m (Fin.le_last k)) (Complex.normSq_nonneg _)
        _ = w' 8 := by rw [← Finset.mul_sum,hds,mul_one]
    have hY_ge : w' 0 ≤ pairing W' (outer Y) := by
      rw [hW'_eq,spectral_price]
      have hds : ∑ k, Complex.normSq (overlap (V'.col k) Y) = 1 := by
        have := (doubly hV' hW.1)
        exact (mem_doublyStochastic_iff_sum.mp this).2.1 0
      calc w' 0 = ∑ k, w' 0 * Complex.normSq (overlap (V'.col k) Y) := by
            rw [← Finset.mul_sum,hds,mul_one]
        _ ≤ ∑ k, w' k * Complex.normSq (overlap (V'.col k) Y) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
              (hw'_m (Fin.zero_le k)) (Complex.normSq_nonneg _)
    have hval : (1 - b^2) * pairing W' (outer X) - 2 * b * pairing W' (outer Y) ≤ (1 + b^2) * w 8 := by
      have h1 := mul_le_mul_of_nonneg_left hX_le (show 0 ≤ 1 - b^2 by nlinarith)
      have h2 := mul_le_mul_of_nonneg_left hY_ge (show 0 ≤ 2 * b by linarith)
      linarith
    have hval_c : (1 - b^2) * pairing (K ε * W * (K ε)ᴴ) (outer X) -
        2 * b * pairing (K ε * W * (K ε)ᴴ) (outer Y) ≤ (1 + b^2) * w 8 * c := by
      have := mul_le_mul_of_nonneg_right hval htr_pos.le
      have hsc (z : Ket) : pairing W' (outer z) * c = pairing (K ε * W * (K ε)ᴴ) (outer z) := by
        change (Matrix.trace (c⁻¹ • (K ε * W * (K ε)ᴴ) * outer z)).re * c = _
        rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
          mul_right_comm,inv_mul_cancel₀ htr_pos.ne',one_mul]
        rfl
      rw [← hsc X,← hsc Y]
      linarith [this]
    -- Expand pairing (K ε * W * K ε) (outer z) cleanly!
    have hexp_z (k : Fin 9) :
        pairing (K ε * W * (K ε)ᴴ) (outer (V.col k)) =
        w k + 2 * ε * w k * (if side then sqLen (Zeta2.strand (V.col k) 2) else sqLen (fun i => V.col k (i,2))) +
        ε^2 * energy W (fun p => if (if side then p.1 else p.2) = 2 then V.col k p else 0) := by
      let z := V.col k
      let pz : Ket := fun p => if (if side then p.1 else p.2) = 2 then z p else 0
      have hKz : K ε *ᵥ z = z + ε • pz := by
        funext ⟨i,j⟩; rw [hK_apply]
        by_cases h2 : (if side then i else j) = 2 <;> simp [pz,h2,Complex.real_smul] <;> ring
      have he1 : pairing (K ε * W * (K ε)ᴴ) (outer z) = energy W (K ε *ᵥ z) := by
        change (Matrix.trace (K ε * W * (K ε)ᴴ * outer z)).re = _
        rw [Matrix.mul_assoc (K ε * W),trace_mul_cycle,trace_mul_comm]
        have hout := mat_outer (K ε)ᴴ z
        rw [conjTranspose_conjTranspose,(hK_herm ε).eq] at hout
        rw [(hK_herm ε).eq,hout]
        have hto : Matrix.trace (W * outer (K ε *ᵥ z)) = star (K ε *ᵥ z) ⬝ᵥ (W *ᵥ (K ε *ᵥ z)) := by
          simp only [Matrix.trace,diag_apply,Matrix.mul_apply,outer,vecMulVec_apply,
            dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro x _; ring
        rw [hto]; rfl
      rw [he1,hKz]
      have hsym : (star z ⬝ᵥ (W *ᵥ pz)).re = (star pz ⬝ᵥ (W *ᵥ z)).re := by
        rw [← Complex.conj_re (star z ⬝ᵥ (W *ᵥ pz)),← Complex.star_def,← star_dotProduct,
          dotProduct_comm,star_mulVec,hW_herm.eq,dotProduct_mulVec,dotProduct_comm]
      have he_exp : energy W (z + ε • pz) =
          energy W z + 2 * ε * (star pz ⬝ᵥ (W *ᵥ z)).re + ε^2 * energy W pz := by
        simp only [energy,star_add,star_smul,star_trivial,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
          smul_dotProduct,dotProduct_smul,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,
          hsym]
        ring
      rw [he_exp,show energy W z = (star z ⬝ᵥ (W *ᵥ z)).re from rfl,hW_eig k]
      have hzz : (star z ⬝ᵥ ((w k : ℂ) • z)).re = w k := by
        have hz1 : star z ⬝ᵥ z = 1 := by
          change overlap (V.col k) (V.col k) = 1
          rw [overlap_matrix,hW.1.1,one_apply_eq]
        rw [dotProduct_smul,hz1,smul_eq_mul,mul_one,Complex.ofReal_re]
      have hpz : (star pz ⬝ᵥ ((w k : ℂ) • z)).re =
          w k * (if side then sqLen (Zeta2.strand z 2) else sqLen (fun i => z (i,2))) := by
        rw [dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]
        congr 1
        have hdot : (star pz ⬝ᵥ z).re = sqLen pz := by
          have : star pz ⬝ᵥ z = star pz ⬝ᵥ pz := by
            simp only [dotProduct,pz]; apply Finset.sum_congr rfl; intro p _
            by_cases hp : (if side then p.1 else p.2) = 2 <;> simp [hp]
          rw [this,sqLen_dot,Complex.ofReal_re]
        rw [hdot,sqLen_sum]
        cases side <;> simp [pz,Zeta2.strand,sqLen_sum,Fintype.sum_prod_type,Fin.sum_univ_three]
      rw [hzz,hpz]; ring
    have hc_eq : c = 1 + (2 * ε + ε^2) * m := htr_eps ε
    have hX_eq := hexp_z 8
    have hY_eq := hexp_z 0
    unfold L
    rw [hX_eq,hY_eq,hc_eq] at hval_c
    change (1 - b^2) * (w 8 + 2 * ε * w 8 * uX +
      ε^2 * energy W (fun p => if (if side then p.1 else p.2) = 2 then X p else 0)) -
      2 * b * (w 0 + 2 * ε * w 0 * uY +
      ε^2 * energy W (fun p => if (if side then p.1 else p.2) = 2 then Y p else 0)) ≤
      (1 + b^2) * w 8 * (1 + (2 * ε + ε^2) * m) at hval_c
    have h0 : (1 - b^2) * w 8 - 2 * b * w 0 = (1 + b^2) * w 8 := by rw [hβ]; ring
    linarith [hval_c,h0]
  -- Deduce L = 0 from ε * L + ε² * C ≤ 0 for small |ε|!
  let C : ℝ := (1 - b^2) * (energy W (fun p => if (if side then p.1 else p.2) = 2 then X p else 0)) -
    2 * b * (energy W (fun p => if (if side then p.1 else p.2) = 2 then Y p else 0)) -
    (1 + b^2) * w 8 * m
  have hL0 : L = 0 := by
    have hsmall : ∀ ε : ℝ, |ε| ≤ 1 / (4 * (|m| + 1)) → ε * L + ε^2 * C ≤ 0 := by
      intro ε hε
      apply hg_quad ε
      rw [htr_eps ε]
      have h1 : |2 * ε + ε^2| ≤ 3 * |ε| := by
        have hε1 : |ε| ≤ 1 := hε.trans (by rw [div_le_one (by positivity)]; linarith [abs_nonneg m])
        calc |2 * ε + ε^2| ≤ |2 * ε| + |ε^2| := abs_add_le _ _
          _ = 2 * |ε| + |ε|^2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
          _ ≤ 2 * |ε| + |ε| := by nlinarith [abs_nonneg ε]
          _ = 3 * |ε| := by ring
      have h2 : |(2 * ε + ε^2) * m| < 1 := by
        rw [abs_mul]
        calc |2 * ε + ε^2| * |m| ≤ 3 * |ε| * |m| := mul_le_mul_of_nonneg_right h1 (abs_nonneg m)
          _ ≤ 3 * (1 / (4 * (|m| + 1))) * |m| := by
            have := mul_le_mul_of_nonneg_right hε (show 0 ≤ 3 * |m| by positivity)
            linarith
          _ < 1 := by
            have : 0 < |m| + 1 := by positivity
            rw [show 3 * (1 / (4 * (|m| + 1))) * |m| = (3 * |m|) / (4 * (|m| + 1)) by ring,
              div_lt_one (by positivity)]
            linarith [abs_nonneg m]
      linarith [(abs_lt.mp h2).1]
    by_contra hne
    have hLpos : 0 < |L| := abs_pos.mpr hne
    let δ := min (1 / (4 * (|m| + 1))) (|L| / (2 * (|C| + 1)))
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    let ε := if 0 < L then δ else -δ
    have hε_abs : |ε| = δ := by unfold ε; split_ifs <;> simp [abs_of_pos hδpos]
    have hε_le1 : |ε| ≤ 1 / (4 * (|m| + 1)) := hε_abs.symm ▸ min_le_left _ _
    have hε_le2 : |ε| ≤ |L| / (2 * (|C| + 1)) := hε_abs.symm ▸ min_le_right _ _
    have hεL : ε * L = δ * |L| := by
      unfold ε; split_ifs with h
      · rw [abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) hne)]; ring
    have hCbd : ε^2 * C ≥ -(δ * |L| / 2) := by
      have h1 : |ε^2 * C| ≤ δ * |L| / 2 := by
        rw [abs_mul,abs_pow,hε_abs]
        calc δ^2 * |C| = δ * (δ * |C|) := by ring
          _ ≤ δ * ((|L| / (2 * (|C| + 1))) * (|C| + 1)) := by
            apply mul_le_mul_of_nonneg_left _ hδpos.le
            apply mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg C) (by positivity)
          _ = δ * |L| / 2 := by field_simp [(show 0 < |C| + 1 by positivity).ne']
      linarith [(abs_le.mp h1).1]
    have := hsmall ε hε_le1
    linarith [mul_pos hδpos hLpos]
  unfold L at hL0
  rw [hβ] at hL0
  field_simp [h1b2.ne']
  nlinarith [hα_pos]

/-! ### 5. Main theorems: full U171 / A171 closed arc -/

private theorem signed_price_mono_witness {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1)
    {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) (h : Block V w)
    (hbad : 1 < (1 - b^2) * w 8 - 2 * b * w 0) :
    ∃ (V0 : Frame) (w0 : Spec), Joint.Witness V0 w0 ∧
      (1 - b^2) * w0 8 - 2 * b * w0 0 > 1 := by
  let W := orbit V w
  have hWh : W.IsHermitian := by
    rw [IsHermitian,show W = orbit V w from rfl,orbit,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij,eq_comm]
  obtain ⟨V0,w0,hV0,hw0,heq⟩ := decompose hWh
  have htr0 : total w0 = 1 := by
    have : tr W = total w0 := by rw [heq,trace_orbit hV0]; rfl
    rw [← this,show W = orbit V w from rfl,trace_orbit hv]; exact hw
  have hbl0 : Block V0 w0 := by
    apply (block_iff V0 w0).mpr; rw [← heq]; exact (block_iff V w).mp h
  have h8 : w 8 ≤ w0 8 := by
    have h1 : pairing W (outer (V.col 8)) = w 8 := by
      rw [show W = orbit V w from rfl,spectral_price]
      simp [overlap_matrix,hv.1,one_apply,apply_ite Complex.normSq]
    rw [heq,spectral_price] at h1
    have hds : ∑ k, Complex.normSq (overlap (V0.col k) (V.col 8)) = 1 :=
      (mem_doublyStochastic_iff_sum.mp (doubly hV0 hv)).2.1 8
    calc w 8 = ∑ k, w0 k * Complex.normSq (overlap (V0.col k) (V.col 8)) := h1.symm
      _ ≤ ∑ k, w0 8 * Complex.normSq (overlap (V0.col k) (V.col 8)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
          (hw0 (Fin.le_last k)) (Complex.normSq_nonneg _)
      _ = w0 8 := by rw [← Finset.mul_sum,hds,mul_one]
  have h0 : w0 0 ≤ w 0 := by
    have h1 : pairing W (outer (V.col 0)) = w 0 := by
      rw [show W = orbit V w from rfl,spectral_price]
      simp [overlap_matrix,hv.1,one_apply,apply_ite Complex.normSq]
    rw [heq,spectral_price] at h1
    have hds : ∑ k, Complex.normSq (overlap (V0.col k) (V.col 0)) = 1 :=
      (mem_doublyStochastic_iff_sum.mp (doubly hV0 hv)).2.1 0
    calc w0 0 = ∑ k, w0 0 * Complex.normSq (overlap (V0.col k) (V.col 0)) := by
          rw [← Finset.mul_sum,hds,mul_one]
      _ ≤ ∑ k, w0 k * Complex.normSq (overlap (V0.col k) (V.col 0)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
          (hw0 (Fin.zero_le k)) (Complex.normSq_nonneg _)
      _ = w 0 := h1
  refine ⟨V0,w0,⟨hV0,hw0,htr0,hbl0⟩,?_⟩
  have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 - b^2 by nlinarith)
  have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * b by linarith)
  linarith

private theorem signed_price_max_exists (b : ℝ) (hb : 0 ≤ b) (ht : b ≤ 1)
    {V0 : Frame} {w0 : Spec} (hW0 : Joint.Witness V0 w0) :
    ∃ (bM : ℝ) (VM : Frame) (wM : Spec),
      0 ≤ bM ∧ bM ≤ 1 ∧ Joint.Witness VM wM ∧
      ∀ b' V' w', 0 ≤ b' → b' ≤ 1 → Joint.Witness V' w' →
        (1 - b'^2) * w' 8 - 2 * b' * w' 0 ≤ (1 - bM^2) * wM 8 - 2 * bM * wM 0 := by
  have hWspec : IsCompact (Prod.snd '' { p : Frame × Spec | Joint.Witness p.1 p.2 }) :=
    Joint.witness_compact.image continuous_snd
  let S : Set (ℝ × Spec) := Icc 0 1 ×ˢ (Prod.snd '' { p : Frame × Spec | Joint.Witness p.1 p.2 })
  let f : ℝ × Spec → ℝ := fun q => (1 - q.1^2) * q.2 8 - 2 * q.1 * q.2 0
  have hS : IsCompact S := isCompact_Icc.prod hWspec
  have hf : Continuous f := by
    have h1 : Continuous fun q : ℝ × Spec => (1 : ℝ) - q.1^2 :=
      continuous_const.sub (continuous_fst.pow 2)
    have h2 : Continuous fun q : ℝ × Spec => q.2 8 :=
      (continuous_apply (8 : Fin 9)).comp continuous_snd
    have h3 : Continuous fun q : ℝ × Spec => (2 : ℝ) * q.1 :=
      continuous_const.mul continuous_fst
    have h4 : Continuous fun q : ℝ × Spec => q.2 0 :=
      (continuous_apply (0 : Fin 9)).comp continuous_snd
    exact (h1.mul h2).sub (h3.mul h4)
  obtain ⟨⟨bM,wM⟩,⟨⟨hb0,hb1⟩,⟨⟨VM,wM'⟩,hWM,hw_eq⟩⟩,hmax⟩ :=
    hS.exists_isMaxOn ⟨(b,w0),⟨hb,ht⟩,⟨(V0,w0),hW0,rfl⟩⟩ hf.continuousOn
  dsimp only at hw_eq
  rw [hw_eq] at hWM
  exact ⟨bM,VM,wM,hb0,hb1,hWM,fun b' V' w' h0 h1 hw' =>
    hmax (show (b',w') ∈ S from ⟨⟨h0,h1⟩,⟨(V',w'),hw',rfl⟩⟩)⟩

private theorem signed_price_maximizer {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1)
    {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) (h : Block V w)
    (hbad : 1 < (1 - b^2) * w 8 - 2 * b * w 0) :
    ∃ (bM : ℝ) (VM : Frame) (wM : Spec),
      1/2 < bM ∧ bM < 1 ∧ Joint.Witness VM wM ∧
      wM 0 = -bM * wM 8 ∧ 1 / (1 + bM^2) < wM 8 ∧
      (∀ (V' : Frame) (w' : Spec), Joint.Witness V' w' →
        (1 - bM^2) * w' 8 - 2 * bM * w' 0 ≤ (1 + bM^2) * wM 8) := by
  obtain ⟨V0,w0,hW0,hgt0⟩ := signed_price_mono_witness hb ht hv hw h hbad
  obtain ⟨bM,VM,wM,hbM0,hbM1,hWM,hmax⟩ := signed_price_max_exists b hb ht hW0
  have hgt : 1 < (1 - bM^2) * wM 8 - 2 * bM * wM 0 := hgt0.trans_le (hmax b V0 w0 hb ht hW0)
  have hb_lo : 1/2 < bM := by
    by_contra! hle
    exact hgt.not_ge (signed_left_price hbM0 hle hWM.1 hWM.2.2.1 hWM.2.2.2)
  have hb_hi : bM < 1 := by
    refine hbM1.lt_of_ne ?_
    rintro rfl
    have hp : U711.Pair (VM.col 8) (VM.col 0) :=
      ⟨by change overlap (VM.col 8) (VM.col 8) = 1; rw [overlap_matrix,hWM.1.1,one_apply_eq],
       by change overlap (VM.col 0) (VM.col 0) = 1; rw [overlap_matrix,hWM.1.1,one_apply_eq],
       by change overlap (VM.col 8) (VM.col 0) = 0; rw [overlap_matrix,hWM.1.1,one_apply_ne (by decide)]⟩
    have he := (plus_one_sep hp (by norm_num : (0 : ℝ) ≤ 2) le_rfl).evaluate
      ((block_iff VM wM).mp hWM.2.2.2)
    have htr_val : pairing (orbit VM wM) (1 + (2 : ℝ) • mark (VM.col 0)) = 1 + 2 * wM 0 := by
      rw [map_add,map_smul,smul_eq_mul]
      have h1 : pairing (orbit VM wM) 1 = 1 := by
        change tr (orbit VM wM * 1) = 1; rw [mul_one,trace_orbit hWM.1]; exact hWM.2.2.1
      have h2 : pairing (orbit VM wM) (mark (VM.col 0)) = wM 0 := by
        change pairing (orbit VM wM) (outer (VM.col 0)) = wM 0
        rw [spectral_price]; simp [overlap_matrix,hWM.1.1,one_apply,apply_ite Complex.normSq]
      rw [h1,h2]
    rw [htr_val] at he
    norm_num at hgt
    linarith
  have hβ : wM 0 = -bM * wM 8 := by
    let δ0 := min (bM - 1/2) (1 - bM) / 2
    have hδ0 : 0 < δ0 := by unfold δ0; positivity
    have hbound : ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
        |bM * wM 8 + wM 0| ≤ δ * |wM 8| / 2 := by
      intro δ hδ hδle
      have hp := hmax (bM + δ) VM wM
        (by unfold δ0 at hδle; linarith [min_le_left (bM-1/2) (1-bM),min_le_right (bM-1/2) (1-bM)])
        (by unfold δ0 at hδle; linarith [min_le_right (bM-1/2) (1-bM)]) hWM
      have hm := hmax (bM - δ) VM wM
        (by unfold δ0 at hδle; linarith [min_le_left (bM-1/2) (1-bM)])
        (by unfold δ0 at hδle; linarith [min_le_right (bM-1/2) (1-bM)]) hWM
      have hp' : -2 * δ * (bM * wM 8 + wM 0) ≤ δ^2 * wM 8 := by linarith
      have hm' : 2 * δ * (bM * wM 8 + wM 0) ≤ δ^2 * wM 8 := by linarith
      have h1 : |2 * (bM * wM 8 + wM 0)| ≤ δ * wM 8 := by
        rw [abs_le]
        constructor
        · have : δ * (-(δ * wM 8)) ≤ δ * (2 * (bM * wM 8 + wM 0)) := by linarith
          exact le_of_mul_le_mul_left this hδ
        · have : δ * (2 * (bM * wM 8 + wM 0)) ≤ δ * (δ * wM 8) := by linarith
          exact le_of_mul_le_mul_left this hδ
      have h2 : δ * wM 8 ≤ δ * |wM 8| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    by_contra hne
    have hD : 0 < |bM * wM 8 + wM 0| := abs_pos.mpr (by intro he; exact hne (by linarith))
    let δ := min δ0 (|bM * wM 8 + wM 0| / (|wM 8| + 1))
    have hδ : 0 < δ := lt_min hδ0 (by positivity)
    have hb1 := hbound δ hδ (min_le_left _ _)
    have hb2 : δ * |wM 8| / 2 ≤ |bM * wM 8 + wM 0| / 2 := by
      have := mul_le_mul (min_le_right δ0 (|bM * wM 8 + wM 0| / (|wM 8| + 1)))
        (show |wM 8| ≤ |wM 8| + 1 by linarith) (abs_nonneg _) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    linarith
  have hf_eq : (1 - bM^2) * wM 8 - 2 * bM * wM 0 = (1 + bM^2) * wM 8 := by rw [hβ]; ring
  have h1b2_pos : 0 < 1 + bM^2 := by positivity
  have hα_gt : 1 / (1 + bM^2) < wM 8 := by
    rw [div_lt_iff₀ h1b2_pos]; linarith
  have hmax_W : ∀ (V' : Frame) (w' : Spec), Joint.Witness V' w' →
      (1 - bM^2) * w' 8 - 2 * bM * w' 0 ≤ (1 + bM^2) * wM 8 := fun V' w' h' => by
    rw [← hf_eq]; exact hmax bM V' w' hbM0 hbM1 h'
  exact ⟨bM,VM,wM,hb_lo,hb_hi,hWM,hβ,hα_gt,hmax_W⟩

private theorem signed_price_canonical {VM : Frame} {wM : Spec} (hWM : Joint.Witness VM wM) :
    ∃ (Vf : Frame) (p q t : ℝ),
      0 ≤ t ∧ t ≤ q ∧ q ≤ p ∧ p + q + t = 1 ∧
      Joint.Witness Vf wM ∧ Vf.col 0 = fullY p q t ∧
      sqLen (Zeta2.strand (Vf.col 8) 2) ≤ sqLen (fun i => Vf.col 8 (i,2)) := by
  have hY_unit : star (VM.col 0) ⬝ᵥ VM.col 0 = 1 := by
    change overlap (VM.col 0) (VM.col 0) = 1
    rw [overlap_matrix,hWM.1.1,one_apply_eq]
  obtain ⟨U,Vloc,p,q,t,hU,hVloc,ht0,htq,hqp,hsum,hY_eq⟩ := local_frame_for_Y hY_unit
  let K := kronOp U Vloc
  have hK := kron_unitary hU hVloc
  let VM1 : Frame := K * VM
  have hVM1 : Unitary VM1 :=
    ⟨by change (K * VM)ᴴ * (K * VM) = 1
        rw [conjTranspose_mul,Matrix.mul_assoc VMᴴ,← Matrix.mul_assoc Kᴴ,hK.1,Matrix.one_mul,hWM.1.1],
     by change (K * VM) * (K * VM)ᴴ = 1
        rw [conjTranspose_mul,Matrix.mul_assoc K,← Matrix.mul_assoc VM,hWM.1.2,Matrix.one_mul,hK.2]⟩
  have hbl1 : Block VM1 wM := by
    apply (block_iff VM1 wM).mpr
    intro a b0
    have he : orbit VM1 wM = K * orbit VM wM * Kᴴ := by
      unfold VM1 orbit; simp only [conjTranspose_mul,Matrix.mul_assoc]
    change 0 ≤ (Matrix.trace (orbit VM1 wM * outer (productVec a b0))).re
    rw [he,Matrix.mul_assoc (K * orbit VM wM),trace_mul_cycle,trace_mul_comm]
    have hK' : Kᴴ * outer (productVec a b0) * K = outer (kronOp Uᴴ Vlocᴴ *ᵥ productVec a b0) := by
      have hh : Kᴴ = kronOp Uᴴ Vlocᴴ := by unfold K kronOp; rw [conjTranspose_kronecker]
      have hKeq : (kronOp Uᴴ Vlocᴴ)ᴴ = K := by rw [← hh,conjTranspose_conjTranspose]
      rw [hh,← hKeq,kron_outer]
    rw [hK',kron_product]
    exact (block_iff VM wM).mp hWM.2.2.2 _ _
  have hW1 : Joint.Witness VM1 wM := ⟨hVM1,hWM.2.1,hWM.2.2.1,hbl1⟩
  have hcol1_0 : VM1.col 0 = fullY p q t := by
    change (K * VM).col 0 = fullY p q t
    have : (K * VM).col 0 = K *ᵥ VM.col 0 := by funext i; simp [Matrix.mul_apply,mulVec,dotProduct]
    rw [this]; exact hY_eq
  let X1 := VM1.col 8
  let uA1 := sqLen (Zeta2.strand X1 2)
  let uB1 := sqLen (fun i => X1 (i,2))
  rcases le_total uA1 uB1 with hle|hle
  · exact ⟨VM1,p,q,t,ht0,htq,hqp,hsum,hW1,hcol1_0,hle⟩
  · let Vf : Frame := VM1.submatrix swapIx id
    have hVf : Unitary Vf :=
      ⟨by ext i j; have := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ => M i j) hVM1.1
          simp only [Vf,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]
          rw [swapIx.sum_comp (fun p => star (VM1 p i) * VM1 p j)]
          simpa [Matrix.mul_apply,conjTranspose_apply] using this,
       by ext ⟨i,j⟩ ⟨k,l⟩; have := congrArg (fun M : Op => M (j,i) (l,k)) hVM1.2
          simpa [Vf,Matrix.mul_apply,conjTranspose_apply,swapIx,one_apply,Prod.ext_iff,and_comm] using this⟩
    have hblf : Block Vf wM := by
      apply (block_iff Vf wM).mpr; intro a b0
      have he : pairing (orbit Vf wM) (outer (productVec a b0)) =
          pairing (orbit VM1 wM) (outer (productVec b0 a)) := by
        simp [spectral_price,overlap,dotProduct,Vf,swapIx,productVec]
        apply Finset.sum_congr rfl; intro k _; congr 2
        rw [← swapIx.sum_comp]
        apply Finset.sum_congr rfl; intro p _; simp [swapIx,mul_comm]
      rw [he]; exact (block_iff VM1 wM).mp hbl1 b0 a
    have h0 : Vf.col 0 = fullY p q t := by
      funext ⟨i,j⟩; change VM1.col 0 (j,i) = fullY p q t (i,j)
      rw [hcol1_0]; fin_cases i <;> fin_cases j <;> simp [fullY,Zeta2.joinRows,planeY]
    exact ⟨Vf,p,q,t,ht0,htq,hqp,hsum,⟨hVf,hW1.2.1,hW1.2.2.1,hblf⟩,h0,hle⟩

private theorem sqLen_upper_add_strand (X : Ket) :
    sqLen (Zeta2.upperRows X) + sqLen (Zeta2.strand X 2) = sqLen X := by
  rw [sqLen_sum,sqLen_sum,sqLen_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Zeta2.upperRows,Zeta2.strand,Fin.sum_univ_two,Fin.sum_univ_three]
  norm_num

private theorem posOnProducts_diag_nonneg {W : Op} (hpos : PositiveOnProducts (pairing W)) (p0 : Ix) :
    0 ≤ (W p0 p0).re := by
  have he := hpos (Pi.single p0.1 1) (Pi.single p0.2 1)
  have h1 : outer (productVec (Pi.single p0.1 1) (Pi.single p0.2 1)) = Matrix.single p0 p0 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [outer,vecMulVec_apply,productVec,Pi.star_apply,Matrix.single_apply,Pi.single_apply,
      Prod.ext_iff]
    by_cases hi : i = p0.1 <;> by_cases hj : j = p0.2 <;>
      by_cases hk : k = p0.1 <;> by_cases hl : l = p0.2 <;>
      simp [hi,hj,hk,hl,eq_comm]
  rw [h1] at he
  change 0 ≤ (Matrix.trace (W * Matrix.single p0 p0 1)).re at he
  rwa [Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at he

theorem signed_full_price {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1)
    {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) (h : Block V w) :
    (1 - b^2) * w 8 - 2 * b * w 0 ≤ 1 := by
  by_contra hbad
  push Not at hbad
  obtain ⟨bM,VM,wM,hb_lo,hb_hi,hWM,hβ,hα_gt,hmax_W⟩ := signed_price_maximizer hb ht hv hw h hbad
  have hbM0 : 0 < bM := by linarith
  have h1b2_pos : 0 < 1 + bM^2 := by positivity
  obtain ⟨Vf,p,q,t,ht0,htq,hqp,hsum,hWf,hY_f,hu_ord⟩ := signed_price_canonical hWM
  let Wf := orbit Vf wM
  let Xf := Vf.col 8
  let u := sqLen (Zeta2.strand Xf 2)
  have hu_nn : 0 ≤ u := sqLen_nn _
  have hY2_len : sqLen (Zeta2.strand (fullY p q t) 2) = t := by
    simp [fullY,Zeta2.join_strand,sqLen_sum,Fin.sum_univ_three,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht0]
  have hY2_col : sqLen (fun i => fullY p q t (i,2)) = t := by
    simp [fullY,Zeta2.joinRows,planeY,sqLen_sum,Fin.sum_univ_three,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht0]
  have hmAf : ∑ k : Tri, (Wf (2,k) (2,k)).re = ((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2) := by
    have := diag_perturbation_bound hWf hbM0 hb_hi hβ hmax_W true
    dsimp only at this
    rw [if_pos rfl,if_pos rfl,if_pos rfl,hY_f,hY2_len] at this
    exact this
  have hmBf : ∑ k : Tri, (Wf (k,2) (k,2)).re =
      ((1 - bM^2) * sqLen (fun i => Xf (i,2)) + 2 * bM^2 * t) / (1 + bM^2) := by
    have := diag_perturbation_bound hWf hbM0 hb_hi hβ hmax_W false
    dsimp only at this
    rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,hY_f,hY2_col] at this
    exact this
  have hpos_f : PositiveOnProducts (pairing Wf) := (block_iff Vf wM).mp hWf.2.2.2
  have hW_nn (p0 : Ix) : 0 ≤ (Wf p0 p0).re := posOnProducts_diag_nonneg hpos_f p0
  have hW_tr1 : ∑ p0 : Ix, (Wf p0 p0).re = 1 := by
    have ht' : tr Wf = 1 := by rw [show Wf = orbit Vf wM from rfl,trace_orbit hWf.1]; exact hWf.2.2.1
    simpa [tr,Matrix.trace,diag_apply,Complex.re_sum] using ht'
  have hphase := phase_avg_fullY hpos_f (ht0.trans (htq.trans hqp)) (ht0.trans htq) ht0
  have hbeta_eq : pairing Wf (outer (fullY p q t)) = wM 0 := by
    rw [← hY_f,show Wf = orbit Vf wM from rfl,spectral_price]
    simp [overlap_matrix,hWf.1.1,one_apply,apply_ite Complex.normSq]
  rw [hbeta_eq] at hphase
  have hsq_pq_gt : 2/5 < √(p * q) := by
    have hb_ratio : 2/5 < bM / (1 + bM^2) := by
      rw [div_lt_div_iff₀ (by norm_num) h1b2_pos]; nlinarith
    have hneg_beta : bM / (1 + bM^2) < -wM 0 := by
      rw [hβ]
      have := mul_lt_mul_of_pos_left hα_gt hbM0
      rw [show bM * (1 / (1 + bM^2)) = bM / (1 + bM^2) by ring] at this
      linarith
    have hsum_off : (Wf (0,1) (0,1)).re + (Wf (1,0) (1,0)).re +
        (Wf (0,2) (0,2)).re + (Wf (2,0) (2,0)).re +
        (Wf (1,2) (1,2)).re + (Wf (2,1) (2,1)).re ≤ 1 := by
      rw [← hW_tr1]; simp [Fintype.sum_prod_type,Fin.sum_univ_three]
      linarith [hW_nn (0,0),hW_nn (1,1),hW_nn (2,2)]
    have hpt_le : √(p * t) ≤ √(p * q) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htq (ht0.trans (htq.trans hqp)))
    have hqt_le : √(q * t) ≤ √(p * q) := by
      rw [mul_comm q t]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (htq.trans hqp) (ht0.trans htq))
    have : -wM 0 ≤ √(p * q) := by
      have hpt_bd := mul_le_mul_of_nonneg_right hpt_le (add_nonneg (hW_nn (0,2)) (hW_nn (2,0)))
      have hqt_bd := mul_le_mul_of_nonneg_right hqt_le (add_nonneg (hW_nn (1,2)) (hW_nn (2,1)))
      have htot := mul_le_mul_of_nonneg_left hsum_off (Real.sqrt_nonneg (p * q))
      linarith only [hphase,hpt_bd,hqt_bd,htot]
    linarith
  have hmu_ineq : ∀ μ : ℝ, μ = min 1 (2 * (1 - √(t / q))) →
      μ * ((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2) < 1 - bM / ((1 + bM^2) * √(p * q)) := by
    intro μ hμ
    have hq_gt_t : t < q := by
      by_contra! hqt
      have hqt' : q = t := le_antisymm hqt htq
      have hp_eq : p = 1 - 2 * t := by linarith
      have : p * q ≤ 1/8 := by rw [hqt',hp_eq]; nlinarith [sq_nonneg (t - 1/4)]
      have : √(p * q) ≤ 2/5 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [Real.sq_sqrt (mul_nonneg (ht0.trans (htq.trans hqp)) (ht0.trans htq))]; linarith
      linarith
    have hq_pos : 0 < q := ht0.trans_lt hq_gt_t
    have hsq_pos : 0 < √(p * q) := (by norm_num : (0 : ℝ) < 2/5).trans hsq_pq_gt
    have hμ_le1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
    have hμ_le2 : μ ≤ 2 * (1 - √(t / q)) := by rw [hμ]; exact min_le_right _ _
    have hpt_bd : √(p * t) ≤ √(p * q) * (1 - μ / 2) := by
      have he : √(p * t) = √(p * q) * √(t / q) := by
        rw [← Real.sqrt_mul (mul_nonneg (ht0.trans (htq.trans hqp)) hq_pos.le),
          show p * q * (t / q) = p * t by field_simp [hq_pos.ne']]
      rw [he]; exact mul_le_mul_of_nonneg_left (by linarith) hsq_pos.le
    have hqt_bd : √(q * t) ≤ √(p * q) * (1 - μ / 2) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp ht0)).trans hpt_bd
    have hm_sum : √(p * q) * ((μ / 2) * (∑ k : Tri, (Wf (2,k) (2,k)).re + ∑ k : Tri, (Wf (k,2) (k,2)).re)) ≤
        √(p * q) + wM 0 := by
      have hLHS : ∑ k : Tri, (Wf (2,k) (2,k)).re + ∑ k : Tri, (Wf (k,2) (k,2)).re =
          2 * (Wf (2,2) (2,2)).re + (Wf (0,2) (0,2)).re + (Wf (2,0) (2,0)).re +
          (Wf (1,2) (1,2)).re + (Wf (2,1) (2,1)).re := by
        simp [Fin.sum_univ_three]; ring
      rw [hLHS]
      have htr_exp : (Wf (0,0) (0,0)).re + (Wf (1,1) (1,1)).re + (Wf (2,2) (2,2)).re +
          (Wf (0,1) (0,1)).re + (Wf (1,0) (1,0)).re +
          (Wf (0,2) (0,2)).re + (Wf (2,0) (2,0)).re +
          (Wf (1,2) (1,2)).re + (Wf (2,1) (2,1)).re = 1 := by
        rw [← hW_tr1]; simp [Fintype.sum_prod_type,Fin.sum_univ_three]; ring
      have hc1 := mul_le_mul_of_nonneg_right hpt_bd (add_nonneg (hW_nn (0,2)) (hW_nn (2,0)))
      have hc2 := mul_le_mul_of_nonneg_right hqt_bd (add_nonneg (hW_nn (1,2)) (hW_nn (2,1)))
      have hrem : (Wf (0,1) (0,1)).re + (Wf (1,0) (1,0)).re +
          (1 - μ / 2) * ((Wf (0,2) (0,2)).re + (Wf (2,0) (2,0)).re +
            (Wf (1,2) (1,2)).re + (Wf (2,1) (2,1)).re) +
          (μ / 2) * (2 * (Wf (2,2) (2,2)).re + (Wf (0,2) (0,2)).re + (Wf (2,0) (2,0)).re +
            (Wf (1,2) (1,2)).re + (Wf (2,1) (2,1)).re) ≤ 1 := by
        have h1 : μ * (Wf (2,2) (2,2)).re ≤ (Wf (2,2) (2,2)).re :=
          mul_le_of_le_one_left (hW_nn (2,2)) hμ_le1
        linarith only [htr_exp,h1,hW_nn (0,0),hW_nn (1,1)]
      have hm := mul_le_mul_of_nonneg_left hrem hsq_pos.le
      linarith only [hphase,hc1,hc2,hm]
    have hm_ge : 2 * (((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2)) ≤
        ∑ k : Tri, (Wf (2,k) (2,k)).re + ∑ k : Tri, (Wf (k,2) (k,2)).re := by
      rw [hmAf,hmBf]
      have h1 : 0 ≤ 1 - bM^2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hu_ord h1
      have : ((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2) ≤
          ((1 - bM^2) * sqLen (fun i => Xf (i,2)) + 2 * bM^2 * t) / (1 + bM^2) :=
        div_le_div_of_nonneg_right (by linarith) h1b2_pos.le
      linarith
    have hμ_nn : 0 ≤ μ := by
      rw [hμ]; apply le_min zero_le_one
      have : √(t / q) ≤ 1 := by rw [Real.sqrt_le_left zero_le_one,one_pow]; exact (div_le_one hq_pos).mpr htq
      linarith
    have hstep : μ * ((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2) ≤ 1 + wM 0 / √(p * q) := by
      have h1 := mul_le_mul_of_nonneg_left hm_ge (mul_nonneg hsq_pos.le (by linarith : 0 ≤ μ / 2))
      rw [← mul_assoc] at hm_sum
      have h2 := h1.trans hm_sum
      have he : μ * ((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2) =
          (√(p * q) * (μ / 2) * (2 * (((1 - bM^2) * u + 2 * bM^2 * t) / (1 + bM^2)))) / √(p * q) := by
        field_simp [hsq_pos.ne',h1b2_pos.ne']
      rw [he,show 1 + wM 0 / √(p * q) = (√(p * q) + wM 0) / √(p * q) by rw [add_div,div_self hsq_pos.ne']]
      exact div_le_div_of_nonneg_right h2 hsq_pos.le
    have hlt_rhs : 1 + wM 0 / √(p * q) < 1 - bM / ((1 + bM^2) * √(p * q)) := by
      rw [hβ]
      have : bM / (1 + bM^2) < bM * wM 8 := by
        have := mul_lt_mul_of_pos_left hα_gt hbM0
        rw [show bM * (1 / (1 + bM^2)) = bM / (1 + bM^2) by ring] at this
        exact this
      have := div_lt_div_of_pos_right this hsq_pos
      have he : bM / (1 + bM^2) / √(p * q) = bM / ((1 + bM^2) * √(p * q)) := div_div _ _ _
      rw [he] at this
      rw [neg_mul,neg_div]
      linarith
    exact hstep.trans_lt hlt_rhs
  obtain ⟨_,_,hu_lt⟩ := right_u_lt_bound hb_lo hb_hi ht0 htq hqp hsum hsq_pq_gt hmu_ineq
  have hpq_gt : 4/25 < p * q := by
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2/5) hsq_pq_gt
    rw [Real.mul_self_sqrt (mul_nonneg (ht0.trans (htq.trans hqp)) (ht0.trans htq))] at this
    linarith
  have hparams : RightParams bM p q t u :=
    ⟨hb_lo,hb_hi,ht0,htq,hqp,hsum,hpq_gt,hu_nn,hu_lt.le⟩
  let x := Zeta2.upperRows Xf
  let x2 := Zeta2.strand Xf 2
  have hx_len : sqLen x = 1 - u := by
    have hXf1 : sqLen Xf = 1 := by
      have : star Xf ⬝ᵥ Xf = 1 := by
        change overlap (Vf.col 8) (Vf.col 8) = 1
        rw [overlap_matrix,hWf.1.1,one_apply_eq]
      rw [sqLen_dot] at this; exact_mod_cast this
    have hsp : sqLen x + sqLen x2 = sqLen Xf := sqLen_upper_add_strand Xf
    linarith
  have hsep := right_made_sep hparams hx_len rfl
  have hmade_eq : rightMade bM p q t x x2 =
      orbit Vf (signedSpec (1 - bM^2) (2 * bM)) := by
    rw [signed_orbit_general hWf.1,rightMade,Zeta2.join_upper Xf,hY_f,mark2,neg_smul]
    abel
  rw [hmade_eq] at hsep
  have hev := hsep.evaluate ((block_iff Vf wM).mp hWf.2.2.2)
  rw [spectral_equal hWf.1] at hev
  change 0 ≤ price (signedSpec (1 - bM^2) (2 * bM)) wM at hev
  rw [signed_price,hWf.2.2.1] at hev
  have h1 : (1 - bM^2) * wM 8 - 2 * bM * wM 0 = (1 + bM^2) * wM 8 := by rw [hβ]; ring
  have h2 := mul_lt_mul_of_pos_left hα_gt h1b2_pos
  rw [mul_one_div_cancel h1b2_pos.ne'] at h2
  linarith

theorem signed_full_sep_region {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB2 : B ≤ 2)
    (hc : A + B^2 / 4 ≤ 1) : ASep (signedSpec A B) := by
  let b := B / 2
  have hb0 : 0 ≤ b := by unfold b; linarith
  have hb1 : b ≤ 1 := by unfold b; linarith
  have hbd : ASep (signedSpec (1 - b^2) (2 * b)) := by
    by_contra hbad
    have hspec : signedSpec (1 - b^2) (2 * b) = boundarySpec b := by
      funext i; fin_cases i <;> norm_num [signedSpec,boundarySpec,Fin.ext_iff]
    have hf : Feasible (signedSpec (1 - b^2) (2 * b)) := hspec ▸ signed_feasible hb0 hb1
    obtain ⟨V,w,hv,_,h1,hbl,hneg⟩ := spectral_bad hf hbad
    change price (signedSpec (1 - b^2) (2 * b)) w < 0 at hneg
    rw [signed_price,show total w = 1 from h1] at hneg
    linarith [signed_full_price hb0 hb1 hv h1 hbl]
  intro V hv
  have hp : U711.Pair (V.col 8) (V.col 0) :=
    ⟨by change overlap (V.col 8) (V.col 8) = 1; rw [overlap_matrix,hv.1,one_apply_eq],
     by change overlap (V.col 0) (V.col 0) = 1; rw [overlap_matrix,hv.1,one_apply_eq],
     by change overlap (V.col 8) (V.col 0) = 0; rw [overlap_matrix,hv.1,one_apply_ne (by decide)]⟩
  rw [signed_orbit_general hv]
  rcases (show 0 ≤ 1 - b^2 by nlinarith).eq_or_lt with hz|hs
  · have hA0 : A = 0 := by dsimp only [b] at hz; linarith
    rw [hA0,mark2,zero_smul,zero_add,neg_smul,sub_neg_eq_add]
    exact plus_one_sep hp hB hB2
  · let s := 1 - b^2
    let t := A / s
    have ht0 : 0 ≤ t := div_nonneg hA hs.le
    have ht1 : t ≤ 1 := (div_le_one hs).mpr (by dsimp only [s,b]; linarith)
    have h1 := hbd V hv
    rw [signed_orbit_general hv] at h1
    have h2 := plus_one_sep hp hB hB2
    have hcomb : 1 - mark2 A (-B) (V.col 8) (V.col 0) =
        t • (1 - mark2 s (-(2 * b)) (V.col 8) (V.col 0)) +
        (1 - t) • (1 + B • mark (V.col 0)) := by
      have hts : t * s = A := div_mul_cancel₀ A hs.ne'
      rw [show 2 * b = B by unfold b; ring,mark2,mark2,
        smul_sub,smul_add,smul_add,smul_smul,smul_smul,hts]
      module
    rw [hcomb]
    exact Sep.add (Sep.scale ht0 h1) (Sep.scale (sub_nonneg.mpr ht1) h2)

theorem signed_full_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB2 : B ≤ 2) :
    ASep (signedSpec A B) ↔ A + B^2 / 4 ≤ 1 :=
  ⟨fun hs => signed_necessary (necessary_tests (fun V hv => (hs V hv).ppt)).1,
    signed_full_sep_region hA hB hB2⟩

theorem signed_full_appt_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB2 : B ≤ 2) :
    APPT (signedSpec A B) ↔ ASep (signedSpec A B) :=
  ⟨fun h => signed_full_sep_region hA hB hB2 (signed_necessary (necessary_tests h).1),
    fun h V hv => (h V hv).ppt⟩

#print axioms right_u_lt_bound
#print axioms signed_full_price
#print axioms signed_full_iff
#print axioms signed_full_appt_iff
end Qutrit.U171
