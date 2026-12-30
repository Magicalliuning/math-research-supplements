import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact validity window of a scalar row comparison for the (1,6,2)
family. Compare Pei Li and Bang-Hai Wang, supplementary comparison (D)
and analytic note c5aad4aa. The loss assumed here uses the parameter
selected by a violating price. We allow a nonlinear row allowance.
This file asserts no operator-to-scalar implication. -/
noncomputable section
namespace Qutrit.RowWindow

def A (t : ℝ) := 1-t^2
def B (t : ℝ) := t^2+2*t-1
def cost (a b : ℝ) := (12/25 : ℝ) * (a+b-(a^2+b^2)/4)
def reserve (t a b : ℝ) := A t * cost a b
def variance (a b : ℝ) := a+b-a^2-b^2
def loss (t m : ℝ) := B t * (1-2*m)/m
def room (t m a : ℝ) := 1-loss t m-A t*a

structure Pays (t m a b R : ℝ) : Prop where
  nn : 0 ≤ R
  cap : A t ≤ 1-R
  plane : ∀ x y : ℝ,
    A t*(1-b)*x^2 + (2*t-A t*a)*x*y ≤ (1-R)*(x^2+y^2)
  weak : 0 ≤ room t m a
  cross : A t^2 * variance a b ≤ R * room t m a

def AllRows (t : ℝ) : Prop :=
  ∀ m : ℝ, t/(1+t^2) ≤ m → ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 →
    ∃ R : ℝ, Pays t m a b R

theorem loss_budget {t m : ℝ} (ht : 3/4 ≤ t) (ht' : t ≤ 1)
    (hm : t/(1+t^2) ≤ m) : A t ≤ 12/25 * (1-loss t m) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < 1+t^2 := by positivity
  have hm0 := (div_pos ht0 hd).trans_le hm
  have hB : 0 ≤ B t := by unfold B; nlinarith
  have h₁ : loss t m * t ≤ B t * (1-t)^2 := by
    apply le_of_mul_le_mul_right _ hm0
    rw [mul_right_comm (loss t m),loss,div_mul_cancel₀ _ hm0.ne']
    linear_combination mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hm) hB
  have h₂ : 0 ≤ (4*t-3)*(t^2*(4-3*t)+15*t-4) :=
    mul_nonneg (by linarith) (by
      have h := mul_nonneg (sq_nonneg t) (show 0 ≤ 4-3*t by linarith)
      linarith)
  apply le_of_mul_le_mul_right _ ht0
  unfold A
  unfold B at h₁
  linear_combination (12/25)*h₁ + (1/25)*h₂

theorem cost_bounds {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    0 ≤ a+b-(a^2+b^2)/4 ∧ 0 ≤ cost a b ∧ cost a b ≤ 1 ∧
    0 ≤ 3/4*(a^2+b^2)-a*cost a b := by
  have ha' := hb.trans hba
  have hb' := hba.trans ha
  have hn : 0 ≤ a+b-(a^2+b^2)/4 := by
    nlinarith [mul_nonneg ha' (sub_nonneg.mpr ha),mul_nonneg hb (sub_nonneg.mpr hb')]
  have hq : a*(a+b) ≤ 3/2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  refine ⟨hn,mul_nonneg (by norm_num) hn,?_,?_⟩
  · unfold cost; linarith [sq_nonneg a,sq_nonneg b]
  · unfold cost
    have hx := mul_nonneg ha' (add_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith only [hq,hx,sq_nonneg a,sq_nonneg b]

theorem determinant_identity (t a b : ℝ) :
    (1-reserve t a b)*(1-reserve t a b-A t*(1-b)) - (t-A t*a/2)^2 =
    A t * ((t-12/25*(1+t^2))*a + (1-12/25*(1+t^2))*b +
      (12/25*(1+t^2)-A t)*(a^2+b^2)/4 + A t*(cost a b-b/2)^2) := by
  unfold reserve A cost
  ring

theorem determinant_nonneg {t a b : ℝ} (ht : 3/4 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1-reserve t a b)*(1-reserve t a b-A t*(1-b)) - (t-A t*a/2)^2 := by
  have hA : 0 ≤ A t := by unfold A; nlinarith
  have h₁ : 0 ≤ t-12/25*(1+t^2) := by
    have h := mul_nonneg (show 0 ≤ 4*t-3 by linarith) (show 0 ≤ 4-3*t by linarith)
    linarith
  have h₂ : 0 ≤ 1-12/25*(1+t^2) := by linarith
  have h₃ : 0 ≤ 12/25*(1+t^2)-A t := by unfold A; nlinarith
  rw [determinant_identity]
  exact mul_nonneg hA (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h₁ ha)
    (mul_nonneg h₂ hb)) (by positivity)) (mul_nonneg hA (sq_nonneg _)))

theorem pays {t m a b : ℝ} (ht : 3/4 ≤ t) (ht' : t ≤ 1) (hm : t/(1+t^2) ≤ m)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) : Pays t m a b (reserve t a b) := by
  obtain ⟨hbase,hc,hc',hcost⟩ := cost_bounds hb hba ha
  have hA : 0 ≤ A t := by unfold A; nlinarith
  have hA' : A t ≤ 7/16 := by unfold A; nlinarith
  have hR : reserve t a b ≤ A t := mul_le_of_le_one_right hA hc'
  have hp : 0 < 1-reserve t a b := by linarith
  have he := loss_budget ht ht' hm
  refine ⟨mul_nonneg hA hc,by linarith,?_,?_,?_⟩
  · intro x y
    have hd := determinant_nonneg ht ht' (hb.trans hba) hb
    apply le_of_mul_le_mul_left _ hp
    have hx := mul_nonneg hd (sq_nonneg x)
    have hy := sq_nonneg ((1-reserve t a b)*y-(t-A t*a/2)*x)
    linear_combination hx + hy
  · unfold room
    linarith only [he,mul_le_of_le_one_right hA ha,hA]
  · have hid : reserve t a b * room t m a - A t^2 * variance a b =
        A t * ((a+b-(a^2+b^2)/4) * (12/25*(1-loss t m)-A t)
          + A t * (3/4*(a^2+b^2)-a*cost a b)) := by
      unfold reserve room variance cost
      ring
    rw [← sub_nonneg,hid]
    exact mul_nonneg hA (add_nonneg (mul_nonneg hbase (sub_nonneg.mpr he)) (mul_nonneg hA hcost))

theorem below_impossible {t : ℝ} (ht : 0 < t) (ht' : t < 3/4) :
    ¬ AllRows t := by
  intro h
  let a := t*(3-4*t)/4
  let m := t/(1+t^2)
  have ha : 0 < a := by unfold a; exact div_pos (mul_pos ht (by linarith)) (by norm_num)
  have ha' : a ≤ 1 := by unfold a; nlinarith
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨R,hR⟩ := h m le_rfl a 0 le_rfl ha.le ha'
  have he : loss t m * t = B t * (1-t)^2 := by
    unfold loss
    have hd : m*(1+t^2) = t := div_mul_cancel₀ _ (by positivity)
    apply mul_right_cancel₀ hm.ne'
    rw [mul_right_comm,div_mul_cancel₀ _ hm.ne']
    linear_combination -B t * hd
  have hA : 0 < A t := by unfold A; nlinarith
  have h₁ : R * (1+t^2) ≤ A t * a * t := by
    have hh := hR.plane 1 t
    unfold A at hh ⊢
    linarith only [hh]
  have h₂ : A t*(1-a)*(1+t^2) ≤ t*room t m a := by
    have hx := mul_le_mul_of_nonneg_right hR.cross (show 0 ≤ 1+t^2 by positivity)
    have hy := mul_le_mul_of_nonneg_right h₁ hR.weak
    unfold variance at hx
    apply le_of_mul_le_mul_left _ (mul_pos hA ha)
    linear_combination hx + hy
  have hid : A t*(1-a)*(1+t^2)-t*room t m a =
      4*a - A t*(1+t^2-t)*a := by
    have hx : 4*a = t*(3-4*t) := by unfold a; ring
    unfold room A
    unfold B at he
    linear_combination he - hx
  have hh : A t*(1+t^2-t) ≤ 1 := by
    exact (mul_le_of_le_one_right hA.le (by nlinarith)).trans (by unfold A; nlinarith)
  linarith only [h₂,hid,ha,mul_le_mul_of_nonneg_right hh ha.le]

/-- Sharpness concerns the scalar inequalities at the specified loss.
The failing parameters do not supply a quantum counterexample. -/
theorem cutoff_iff {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : AllRows t ↔ 3/4 ≤ t := by
  refine ⟨fun h => le_of_not_gt fun hl => below_impossible ht hl h, ?_⟩
  exact fun hl m hm a b hb hab ha => ⟨_,pays hl ht' hm hb hab ha⟩

theorem absorb {t m a b R w z : ℝ} (h : Pays t m a b R) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hz : z^2 ≤ w*(1-w)*variance a b) :
    (1-R)*(1-w)+(A t*a+loss t m)*w+2*A t*z ≤ 1 := by
  have h₁ := mul_nonneg h.nn (sub_nonneg.mpr hw')
  have h₂ := mul_nonneg h.weak hw
  have hb : (A t*z)^2 ≤ R*(1-w)*(room t m a*w) := by
    have h₃ := mul_le_mul_of_nonneg_left hz (sq_nonneg (A t))
    have h₄ := mul_le_mul_of_nonneg_right h.cross (mul_nonneg hw (sub_nonneg.mpr hw'))
    linear_combination h₃ + h₄
  have hc : 2*(A t*z) ≤ R*(1-w) + room t m a*w := by
    apply le_of_sq_le_sq _ (add_nonneg h₁ h₂)
    linear_combination 4 * hb + sq_nonneg (R*(1-w)-room t m a*w)
  unfold room at hc
  linarith only [hc]

#print axioms loss_budget
#print axioms determinant_nonneg
#print axioms pays
#print axioms below_impossible
#print axioms cutoff_iff
#print axioms absorb
end Qutrit.RowWindow
