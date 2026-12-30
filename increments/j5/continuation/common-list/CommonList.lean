import Qutrit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Exact projection of the admissible-list region to coordinates 1 and 3.
The definition below is definitionally the same as Six.Admissible, with
only the original spectral problem as a project dependency. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace Qutrit.CommonList

def bill (b : Fin 8 → ℝ) (x : Spec) : ℝ :=
  ∑ j : Fin 8, (x j.castSucc - x j.succ) * b j

def Valid (b : Fin 8 → ℝ) : Prop :=
  ∀ x : Spec, Feasible x → bill b x ≤ x 8

/-- Prefix sums of the pure partial transpose for the triple
(1,1,t), divided by its squared length. The order is fixed. -/
def pure (t : ℝ) (i : Fin 8) : ℝ :=
  ![1,1+t,1+2*t,1+2*t-t^2,1+t-t^2,1-t^2,-t^2,-1-t^2] i / (2+t^2)

theorem pure_zero (t : ℝ) : pure t 0 = 1 / (2+t^2) := rfl
theorem pure_two (t : ℝ) : pure t 2 = (1+2*t) / (2+t^2) := rfl

def edge (t : ℝ) : Spec := fun i =>
  if i = 0 then 3-t^2 else if i = 1 ∨ i = 2 then 1+t else 1

def Fits (a d : ℝ) : Prop :=
  ∃ b : Fin 8 → ℝ, Valid b ∧ b 0 = a ∧ b 2 = d

def Curve (a d : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (2-t^2-t)*a + t*d ≤ 1

def Region (a d : ℝ) : Prop :=
  2*a ≤ 1 ∧ d ≤ 1 ∧ (a < d → d < 3*a → (d-a)^2 ≤ 4*a*(1-2*a))

theorem valid_mono {b c : Fin 8 → ℝ} (hb : Valid b) (hc : ∀ i, c i ≤ b i) : Valid c := by
  intro x hx
  apply le_trans _ (hb x hx)
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr (hx.1 (Fin.castSucc_le_succ i)))

set_option maxHeartbeats 800000 in
theorem pure_valid (t : ℝ) : Valid (pure t) := by
  intro x hx
  let z : Fin 3 → ℝ := ![1,1,t]
  have h : 0 ≤ z ⬝ᵥ (H x 5 6 *ᵥ z) := by
    simpa using hx.2.2.1.dotProduct_mulVec_nonneg z
  have hd : 0 < 2+t^2 := by nlinarith [sq_nonneg t]
  have he : (2+t^2) * (x 8 - bill (pure t) x) * 2 = z ⬝ᵥ (H x 5 6 *ᵥ z) := by
    norm_num [bill,pure,z,H,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp
    ring!
  apply sub_nonneg.mp
  by_contra! hn
  have hh := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hn) (show (0:ℝ) < 2 by norm_num)
  exact hh.not_ge (he.symm ▸ h)

theorem edge_feasible {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Feasible (edge t) := by
  have ht : t^2 ≤ 1 := by nlinarith
  have hm : H (edge t) 6 5 = H (edge t) 5 6 := rfl
  have hp : (H (edge t) 5 6).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    · intro z
      have hq : z ⬝ᵥ (H (edge t) 5 6 *ᵥ z) =
          ((4-t^2)*(z 0-z 1)^2 + (t*(z 0+z 1)-2*z 2)^2)/2 := by
        norm_num [H, edge, Fin.ext_iff, mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      simp only [star_trivial,hq]
      exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
        (by norm_num)
  refine ⟨?_,?_,hp,hm.symm ▸ hp⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [edge,Fin.ext_iff] <;> linarith
  · intro i
    fin_cases i <;> norm_num [edge,Fin.ext_iff] <;> linarith

theorem bill_formula (b : Fin 8 → ℝ) (x : Spec) :
    bill b x = (x 0-x 1)*b 0 + (x 1-x 2)*b 1 + (x 2-x 3)*b 2 + (x 3-x 4)*b 3 +
      (x 4-x 5)*b 4 + (x 5-x 6)*b 5 + (x 6-x 7)*b 6 + (x 7-x 8)*b 7 := by
  norm_num [bill,Fin.sum_univ_succ]
  ring!

theorem edge_bill (b : Fin 8 → ℝ) (t : ℝ) :
    bill b (edge t) = (2-t^2-t)*b 0 + t*b 2 := by
  have h : bill b (edge t) =
      (3-t^2-(1+t))*b 0 + ((1+t)-(1+t))*b 1 + ((1+t)-1)*b 2 +
      (1-1)*b 3 + (1-1)*b 4 + (1-1)*b 5 + (1-1)*b 6 + (1-1)*b 7 := by
    exact bill_formula b (edge t)
  rw [h]
  ring

theorem fits_curve {a d : ℝ} (h : Fits a d) : Curve a d := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  intro t h0 h1
  have h := hb _ (edge_feasible h0 h1)
  rw [edge_bill] at h
  exact h

theorem curve_region {a d : ℝ} (h : Curve a d) : Region a d := by
  refine ⟨by simpa using h 0 le_rfl zero_le_one, by
    have he := h 1 zero_le_one le_rfl
    norm_num at he
    exact he, ?_⟩
  intro hl hu
  have ha : 0 < a := by linarith
  let t := (d-a)/(2*a)
  have ht : 0 < 2*a := by linarith
  have he : 2*a*t = d-a := mul_div_cancel₀ _ ht.ne'
  have hq := h t (div_nonneg (sub_nonneg.mpr hl.le) ht.le)
    ((div_le_one ht).mpr (by linarith))
  have hd : d = a + 2*a*t := by linarith
  rw [hd] at hq ⊢
  have hm := mul_le_mul_of_nonneg_left hq ha.le
  linear_combination 4 * hm

/-- A single pure list dominates both entries. The list is chosen once
before any gap or rank is inspected. -/
theorem region_pure {a d : ℝ} (h : Region a d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a ≤ pure t 0 ∧ d ≤ pure t 2 := by
  obtain ⟨ha,hd,hmid⟩ := h
  rcases le_or_gt d a with hda | hda
  · refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩ <;> norm_num [pure_zero,pure_two] <;> linarith
  rcases le_or_gt (3*a) d with h3 | h3
  · refine ⟨1, zero_le_one, le_rfl, ?_, ?_⟩ <;> norm_num [pure_zero,pure_two] <;> linarith
  have hap : 0 < a := by linarith
  have ht : 0 < 2*a := by linarith
  let t := (d-a)/(2*a)
  have he : 2*a*t = d-a := mul_div_cancel₀ _ ht.ne'
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hda.le) ht.le
  have h1 : t ≤ 1 := (div_le_one ht).mpr (by linarith)
  have hb : a * (2+t^2) ≤ 1 := by
    have hq := hmid hda h3
    rw [← he] at hq
    apply le_of_mul_le_mul_left _ hap
    linear_combination hq / 4
  have hp : 0 < 2+t^2 := by nlinarith [sq_nonneg t]
  refine ⟨t,h0,h1,?_,?_⟩
  · change a ≤ 1 / (2+t^2)
    exact (le_div_iff₀ hp).mpr hb
  · change d ≤ (1+2*t) / (2+t^2)
    apply (le_div_iff₀ hp).mpr
    have hd' : d = a*(1+2*t) := by linear_combination -he
    rw [hd']
    have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+2*t by linarith)
    linear_combination hmul

theorem fits_of_dominated {a d : ℝ} {b : Fin 8 → ℝ} (hb : Valid b)
    (ha : a ≤ b 0) (hd : d ≤ b 2) : Fits a d := by
  let c := fun i : Fin 8 => if i = 0 then a else if i = 2 then d else b i
  refine ⟨c, valid_mono hb ?_,rfl,rfl⟩
  intro i
  dsimp only [c]
  split_ifs with e f
  · subst i; exact ha
  · subst i; exact hd
  · exact le_rfl

theorem fits_iff (a d : ℝ) : Fits a d ↔ Region a d := by
  refine ⟨fun h => curve_region (fits_curve h), ?_⟩
  intro h
  obtain ⟨t,_,_,ha,hd⟩ := region_pure h
  exact fits_of_dominated (pure_valid t) ha hd

theorem edge_iff (a d : ℝ) : Fits a d ↔ Curve a d :=
  ⟨fits_curve, fun h => (fits_iff _ _).mpr (curve_region h)⟩

/-- Separate optimizers for the two ranks cannot be used together.
The elementary spectrum at t = 1/2 violates the combined bound by 1/8. -/
theorem separate_failure :
    Valid (pure 0) ∧ Valid (pure 1) ∧ pure 0 0 = 1/2 ∧ pure 1 2 = 1 ∧
    Feasible (edge (1/2)) ∧ ¬ Fits (1/2) 1 ∧
    (∀ b : Fin 8 → ℝ, b 0 = 1/2 → b 2 = 1 → bill b (edge (1/2)) = 9/8) := by
  refine ⟨pure_valid _, pure_valid _, by norm_num [pure_zero,pure_two], by norm_num [pure_zero,pure_two],
    edge_feasible (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [fits_iff, Region]; norm_num
  · intro b h0 h2
    rw [edge_bill,h0,h2]
    norm_num

#print axioms pure_valid
#print axioms edge_feasible
#print axioms region_pure
#print axioms fits_iff
#print axioms edge_iff
#print axioms separate_failure
end Qutrit.CommonList
