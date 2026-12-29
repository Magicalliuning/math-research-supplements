import CutSum
import Mathlib.Analysis.Complex.Exponential

/-! An order-independent cut bound under an independence number cap. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)}

lemma geometric_blocks (hr : 0<r) (k : ℕ) :
    (∑ i ∈ range (r*k), (3/4:ℝ)^(i/r)) = 4*r*(1-(3/4:ℝ)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hd (i) (hi : i ∈ range r) : (r*k+i)/r=k := by
      rw [add_comm,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
    rw [sum_congr rfl (show ∀ i ∈ range r, (3/4:ℝ)^((r*k+i)/r)=(3/4:ℝ)^k from
      fun i hi => by rw [hd i hi]),sum_const,card_range,nsmul_eq_mul,pow_succ]
    ring

lemma cap_exp (r : ℕ) : Real.exp (4*r) ≤ (2:ℝ)^(8*r) := by
  have h : Real.exp 1 ≤ 4 := (Real.exp_le_two_add_div_two_sub
    (by norm_num : (0:ℝ)≤1) (by norm_num)).trans (by norm_num)
  have he : Real.exp (4*r) = (Real.exp 1)^(4*r) := by
    rw [← Real.exp_nat_mul];push_cast;ring_nf
  rw [he,show 8*r=2*(4*r) by omega,pow_mul (2:ℝ) 2]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h.trans_eq (by norm_num : (4:ℝ)=2^2)) _

theorem uniform_envelope (h : Limit G r) (hr : 0<r) (S : Finset (Fin n)) :
    Z G S ≤ (2:ℝ)^(8*r) := by
  have hg : (∑ i ∈ range S.card, (3/4:ℝ)^(i/r)) ≤ 4*r := by
    have hsub := range_mono (Nat.le_mul_of_pos_left S.card hr)
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
    rw [geometric_blocks hr]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  exact (envelope h S).trans ((Real.prod_one_add_le_exp_sum _ (by intro i;positivity)).trans
    ((Real.exp_le_exp.mpr hg).trans (cap_exp r)))

def depth (r m : ℕ) := 2*(m+8*r+2)

lemma attenuation (r m : ℕ) :
    (2/3:ℝ)^depth r m * 2^(8*r) ≤ 1 / 2^(m+2) := by
  have h1 : (2/3:ℝ)^depth r m ≤ (1/2:ℝ)^(m+8*r+2) := by
    rw [depth,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ)≤2^(8*r))).trans
  rw [show m+8*r+2=m+2+8*r by omega, one_div_pow,pow_add]
  exact le_of_eq (by field_simp)

theorem tail (h : Limit G r) (hr : 0<r) (m : ℕ) :
    (∑ X ∈ (univ : Finset (Fin n)).powerset.filter (fun X => depth r m ≤ width G X),
      (1/2:ℝ)^width G X) ≤ 1 / 2^(m+2) := by
  let A := (univ : Finset (Fin n)).powerset
  let T := A.filter (fun X => depth r m ≤ width G X)
  have ht : ∑ X ∈ T, (3/4:ℝ)^width G X ≤ (2:ℝ)^(8*r) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ A) (fun _ _ _ => by positivity)).trans
      (uniform_envelope h hr univ)
  apply le_trans _ (attenuation r m)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro X hx
  have hd := (mem_filter.mp hx).2
  rw [show (1/2:ℝ)=(2/3)*(3/4) by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)
    (by positivity)

#print axioms geometric_blocks
#print axioms uniform_envelope
#print axioms tail
end OMA.S_half_connected_spanning_subgraphs.Cuts
