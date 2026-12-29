import SimplexLaw
import Mathlib.Tactic.FinCases

/-! A finite support function on a plane, without an evenness
assumption. Its symmetrized unit body will carry the marginal law. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

abbrev Plane := SimplexCone.Vec 2
abbrev Form := Plane →L[ℝ] ℝ
abbrev State := Plane × ℝ

def cross (x y : Plane) := x 0 * y 1 - x 1 * y 0

lemma cross_cont : Continuous (fun p : Plane × Plane => cross p.1 p.2) := by
  unfold cross
  fun_prop

lemma cross_add (x y z : Plane) : cross x (y+z) = cross x y + cross x z := by
  simp only [cross,Pi.add_apply]; ring

lemma cross_sub (x y z : Plane) : cross x (y-z) = cross x y - cross x z := by
  simp only [cross,Pi.sub_apply]; ring

lemma cross_self (x : Plane) : cross x x = 0 := by unfold cross; ring

lemma cross_smul (x y : Plane) (t : ℝ) : cross x (t • y) = t * cross x y := by
  simp only [cross,Pi.smul_apply,smul_eq_mul]; ring

lemma cross_cycle {x y z : Plane} (he : x+y+z = 0) : cross y z = cross x y := by
  have hz : z = -(x+y) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  rw [hz]
  simp only [cross,Pi.neg_apply,Pi.add_apply]; ring

lemma cross_kernel {x y : Plane} (hx : x ≠ 0) (he : cross x y = 0) :
    ∃ t : ℝ, y = t • x := by
  unfold cross at he
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h
      exact hx (by funext i; fin_cases i <;> simp [h,hx0])
    have hy : y 0 = 0 := by
      rw [hx0,zero_mul,zero_sub,neg_eq_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hx1
    refine ⟨y 1 / x 1,?_⟩
    funext i
    fin_cases i <;> simp [hx0,hy,div_mul_cancel₀ _ hx1]
  refine ⟨y 0 / x 0,?_⟩
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp [div_mul_cancel₀ _ hx0]
  · rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hx0]
    linarith

lemma cross_pos {x : Plane} (hx : x ≠ 0) : ∃ y : Plane, 0 < cross x y := by
  refine ⟨![-x 1,x 0],?_⟩
  change 0 < x 0*x 0-x 1*(-x 1)
  have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (by funext i; fin_cases i <;> simp [h.1,h.2])
  rcases hn with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x 0),sq_nonneg (x 1)]

structure Fan where
  forms : Finset Form
  ne : forms.Nonempty

namespace Fan

variable (F : Fan)

def p (x : Plane) : ℝ := F.forms.sup' F.ne (fun a => a x)
def width (x : Plane) := F.p x + F.p (-x)
def region := {x : Plane | F.width x ≤ 2}
def Face (x : Plane) (a : Form) := a ∈ F.forms ∧ F.p x = a x
def Single (x : Plane) := ∀ a b, F.Face x a → F.Face x b → a = b
def gap (a : Form) (y : Plane) := F.p y - a y

lemma support (x : Plane) : ∃ a, F.Face x a := Finset.exists_mem_eq_sup' F.ne _
lemma lower {a : Form} (ha : a ∈ F.forms) (x : Plane) : a x ≤ F.p x :=
  Finset.le_sup' (fun b : Form => b x) ha

lemma p_cont : Continuous F.p := by
  have he : F.p = F.forms.sup' F.ne (fun a : Form => (a : Plane → ℝ)) :=
    funext fun x => (Finset.sup'_apply F.ne (fun a : Form => (a : Plane → ℝ)) x).symm
  rw [he]
  exact Continuous.finset_sup' F.ne fun a _ => a.continuous

lemma width_cont : Continuous F.width := F.p_cont.add (F.p_cont.comp continuous_neg)
lemma gap_cont (a : Form) : Continuous (F.gap a) := F.p_cont.sub a.continuous

lemma add_le (x y : Plane) : F.p (x+y) ≤ F.p x + F.p y := by
  obtain ⟨a,ha,he⟩ := F.support (x+y)
  rw [he,map_add]
  exact add_le_add (F.lower ha x) (F.lower ha y)

lemma scale {t : ℝ} (ht : 0 ≤ t) (x : Plane) : F.p (t • x) = t * F.p x := by
  obtain ⟨a,ha,he⟩ := F.support (t • x)
  obtain ⟨b,hb,hb'⟩ := F.support x
  apply le_antisymm
  · rw [he,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (F.lower ha x) ht
  · rw [hb',← smul_eq_mul,← map_smul]
    exact F.lower hb _

lemma p_zero : F.p 0 = 0 := by
  obtain ⟨a,_,he⟩ := F.support 0
  rw [he,map_zero]

lemma width_neg (x : Plane) : F.width (-x) = F.width x := by
  simp [width,add_comm]

lemma width_scale {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    F.width (t • x) = t * F.width x := by
  rw [width,← smul_neg,F.scale ht,F.scale ht,width,mul_add]

lemma gap_add (a : Form) (x y : Plane) : F.gap a (x+y) ≤ F.gap a x + F.gap a y := by
  simp only [gap,map_add]
  linarith [F.add_le x y]

lemma gap_scale (a : Form) {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    F.gap a (t • x) = t * F.gap a x := by rw [gap,F.scale ht,map_smul,smul_eq_mul,gap,mul_sub]

lemma gap_nn {a : Form} (ha : a ∈ F.forms) (y : Plane) : 0 ≤ F.gap a y :=
  sub_nonneg.mpr (F.lower ha y)

variable {F} {x y z : Plane} {a b : Form}

lemma Face.zero (ha : F.Face x a) : F.gap a x = 0 := sub_eq_zero.mpr ha.2

lemma Face.opposite (ha : F.Face x a) : F.gap a (-x) = F.width x := by
  rw [gap,width,map_neg,ha.2]; ring

lemma Face.total (ha : F.Face x a) (he : x+y+z = 0) :
    F.gap a y + F.gap a z = F.p x + F.p y + F.p z := by
  have hh := congrArg a he
  rw [map_add,map_add,map_zero] at hh
  rw [gap,gap,ha.2]
  linarith

lemma Face.shorten (ha : F.Face x a) (hs : F.Single x)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (hy : F.gap a y ≤ u) :
    F.gap a (y + t • x) < u := by
  obtain ⟨b,hb,he⟩ := F.support (y + t • x)
  by_cases hh : a = b
  · subst b
    rw [gap,he,sub_self]
    exact hu
  have hlt : b x < a x := (F.lower hb x).lt_of_ne (fun he => hh (hs _ _ ha ⟨hb,he.symm⟩))
    |>.trans_eq ha.2
  rw [gap,he,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold gap at hy
  nlinarith [F.lower hb y]

lemma point_mem (F : Fan) (he : x+y+z = 0) (hh : F.p x + F.p y + F.p z ≤ 2) :
    x ∈ F.region := by
  have hf : -x = y+z := by rw [add_assoc] at he; exact (eq_neg_of_add_eq_zero_right he).symm
  change F.p x + F.p (-x) ≤ 2
  rw [hf]
  linarith [F.add_le y z]

end Fan
end Wang.Perimeter
