import Inner
import Relaxed
/-! The unequal positive two-column subproblem. The disk formulation is
used in Li–Wang, Supplement §S22, U117. Here both directions refer to the
same complex product test and the original finite product cone. -/
noncomputable section
open Matrix
open scoped Real
namespace Qutrit

def arc (a b : ℝ) : Spec :=
  fun i => if i.val = 0 then 1+a else if i.val = 1 then 1+b else 1

theorem arc_quad (a b : ℝ) (z : V) :
    2 * (z ⬝ᵥ (H (arc a b) 5 6 *ᵥ z)) =
    (2*z 1-a*z 0)^2 + (2*z 2-b*z 0)^2 + (4-a^2-b^2)*(z 0)^2 := by
  norm_num [arc,H,mulVec,dotProduct,Fin.sum_univ_succ]
  ring!

theorem arc_feasible (a b : ℝ) (ha : b ≤ a) (hb : 0 ≤ b) :
    Feasible (arc a b) ↔ a^2+b^2 ≤ 4 := by
  have hq : H (arc a b) 6 5 = H (arc a b) 5 6 := by norm_num [H,arc]
  constructor
  · intro h
    have hh := (psd_iff h.2.2.1.1).mp h.2.2.1 ![2,a,b]
    have he := arc_quad a b ![2,a,b]
    change 2 * (![2,a,b] ⬝ᵥ (H (arc a b) 5 6 *ᵥ ![2,a,b])) =
      (2*a-a*2)^2 + (2*b-b*2)^2 + (4-a^2-b^2)*2^2 at he
    linarith only [he,hh]
  · intro h
    have hp : (H (arc a b) 5 6).PosSemidef := by
      apply (psd_iff (H_symm ..)).mpr
      intro z
      have hn : 0 ≤ 4-a^2-b^2 := by linarith
      linarith [arc_quad a b z,sq_nonneg (2*z 1-a*z 0),sq_nonneg (2*z 2-b*z 0),
        mul_nonneg hn (sq_nonneg (z 0))]
    refine ⟨?_,?_,hp,hq.symm ▸ hp⟩
    · apply sorted <;> norm_num [arc] <;> linarith
    · intro i; fin_cases i <;> norm_num [arc] <;> linarith

theorem arc_price (a b : ℝ) (w : Spec) :
    price (arc a b) w = total w + a*w 0 + b*w 1 := by
  norm_num [price,arc,total,Fin.sum_univ_succ]
  ring!

def ArcClaim : Prop := ∀ a b : ℝ, b ≤ a → 0 ≤ b → a^2+b^2 ≤ 4 → ASep (arc a b)

def negPart (w : Spec) (i : Fin 9) : ℝ := max 0 (-w i)

def DiskClaim : Prop :=
  ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 → Block V w →
    4*((negPart w 0)^2 + (negPart w 1)^2) ≤ 1

theorem mixed_min (w : Spec) (i : Fin 9) : negPart w i * w i = -(negPart w i)^2 := by
  unfold negPart
  rcases le_total 0 (-w i) with h|h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

theorem disk_of_arc (h : ArcClaim) : DiskClaim := by
  intro V w hv ho hw hb
  let m := negPart w 0
  let n := negPart w 1
  have hn : 0 ≤ n := le_max_left _ _
  have hmn : n ≤ m :=
    max_le_max le_rfl (neg_le_neg (ho (show (0 : Fin 9) ≤ 1 by decide)))
  change 4*(m^2+n^2) ≤ 1
  by_contra! hgt
  let d := √(m^2+n^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hsq : d^2 = m^2+n^2 := Real.sq_sqrt (by positivity)
  let a := 2*m/d
  let b := 2*n/d
  have hba : b ≤ a := div_le_div_of_nonneg_right (by linarith) hd.le
  have hb0 : 0 ≤ b := div_nonneg (by positivity) hd.le
  have hcircle : a^2+b^2 = 4 := by
    unfold a b
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
    linarith
  have hf := (arc_feasible a b hba hb0).mpr hcircle.le
  have hpr : 0 ≤ price (arc a b) w :=
    (spectral_iff hf).mp (h a b hba hb0 hcircle.le) V w hv ho hw hb
  rw [arc_price,hw] at hpr
  have e0 : m * w 0 = -m^2 := mixed_min _ _
  have e1 : n * w 1 = -n^2 := mixed_min _ _
  have hmul := mul_nonneg hd.le hpr
  have he : d * (1+a*w 0+b*w 1) = d - 2*(m^2+n^2) := by
    unfold a b
    field_simp
    linarith
  have hhalf : 1/2 < d := by nlinarith
  nlinarith [mul_pos hd (show 0 < 2*d-1 by linarith)]

theorem arc_of_disk (h : DiskClaim) : ArcClaim := by
  intro a b ha hb hr
  apply (spectral_iff ((arc_feasible a b ha hb).mpr hr)).mpr
  intro V w hv ho hw hpos
  have hd := h V w hv ho hw hpos
  change 0 ≤ price (arc a b) w
  change total w = 1 at hw
  rw [arc_price,hw]
  have h0 := mul_le_mul_of_nonneg_left (le_max_right 0 (-w 0)) (hb.trans ha)
  have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (-w 1)) hb
  unfold negPart at hd
  linarith [sq_nonneg (a - 4*max 0 (-w 0)),sq_nonneg (b - 4*max 0 (-w 1))]

theorem arc_iff_disk : ArcClaim ↔ DiskClaim := ⟨disk_of_arc,arc_of_disk⟩

#print axioms arc_feasible
#print axioms arc_iff_disk
end Qutrit

namespace Qutrit
open scoped Real

/-- A scalar vector, without a candidate eigenbasis. -/
def cornerWeights : Spec :=
  fun i => if i.val = 0 then -9/20 else if i.val = 1 then -1/4 else 17/70

theorem corner_sorted : Monotone cornerWeights := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i <;> norm_num [cornerWeights]

theorem corner_scalar :
    Relaxed cornerWeights ∧ 0 < 1 + √2 * (cornerWeights 0 + cornerWeights 1) ∧
    1 < 4*((negPart cornerWeights 0)^2+(negPart cornerWeights 1)^2) ∧
    Feasible (arc (8/5) (6/5)) ∧ price (arc (8/5) (6/5)) cornerWeights = -1/50 := by
  refine ⟨⟨corner_sorted,?_,?_,?_⟩,?_,?_,
    (arc_feasible _ _ (by norm_num) (by norm_num)).mpr (by norm_num),?_⟩
  all_goals norm_num [price, total, squareSum, cornerWeights, negPart, arc, Fin.sum_univ_succ]
  all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem corner_all_pairs (i j : Fin 9) (hij : i ≠ j) :
    0 < 1 + √2 * (cornerWeights i + cornerWeights j) := by
  have hh : cornerWeights 0 + cornerWeights 1 ≤ cornerWeights i + cornerWeights j := by
    by_cases hi : i = 0
    · exact add_le_add (corner_sorted (Fin.zero_le _)) (corner_sorted (by omega))
    · rw [add_comm (cornerWeights i)]
      exact add_le_add (corner_sorted (Fin.zero_le _)) (corner_sorted (by omega))
  exact corner_scalar.2.1.trans_le (by gcongr)

#print axioms corner_scalar
#print axioms corner_all_pairs
end Qutrit
