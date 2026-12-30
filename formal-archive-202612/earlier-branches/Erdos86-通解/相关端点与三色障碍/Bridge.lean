import Mathlib.Tactic

/-! Local parts of the conditional collision obstruction, over arbitrary mark types. -/
namespace E86Bridge
noncomputable section

variable {S : Type*} (K : S → S → Prop)

/-- A square is listed by the root, the two neighbours, and the far vertex. -/
def safe (x y z w : S) : Prop :=
  ¬ (K x y ∧ K x z ∧ K y w ∧ K z w)

def included (x y : S) : Prop := ∀ z, K x z → K y z

theorem oneSide {a b c d : S} (h : safe K a b c d)
    (ab : K a b) (ac : K a c) (bc : included K b c) : ¬ K b d :=
  fun e => h ⟨ab,ac,e,bc d e⟩

/-- Two successful extensions of an edge, with ordered neighbourhoods,
force three specific missing edges of a perpendicular square. -/
theorem perpendicular {a b c d e f g h : S}
    (sq₀ : safe K a b c d) (sq₁ : safe K e f g h)
    (sq₂ : safe K a b e f) (ae : K a e)
    (ab : K a b) (ac : K a c) (ef : K e f) (eg : K e g)
    (bc : included K b c) (fg : included K f g) :
    ¬ K b d ∧ ¬ K f h ∧ ¬ K b f :=
  ⟨oneSide K sq₀ ab ac bc, oneSide K sq₁ ef eg fg, fun k => sq₂ ⟨ab,ae,k,ef⟩⟩

/-- For the inequality kernel the far edge is missing as well. -/
theorem monochrome {a b d e f h : S} (h₀ : safe (fun x y : S => x ≠ y) a b b d)
    (h₁ : safe (fun x y : S => x ≠ y) e f f h)
    (h₂ : safe (fun x y : S => x ≠ y) a b e f)
    (ha : a ≠ e) (hb : a ≠ b) (hf : e ≠ f) : b = d ∧ b = f ∧ b = h := by
  have ht := perpendicular (fun x y : S => x ≠ y) h₀ h₁ h₂ ha hb hb hf hf
    (fun _ h => h) (fun _ h => h)
  simp only [ne_eq, not_not] at ht
  exact ⟨ht.1,ht.2.2,ht.2.2.trans ht.2.1⟩

open Finset
theorem weighted {I : Type*} [Fintype I] (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i*f i)^2 ≤ (∑ i, w i)*(∑ i, w i*(f i)^2) := by
  have h : 0 ≤ ∑ i, ∑ j, w i*w j*(f i - f j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  have he : (∑ i, ∑ j, w i*w j*(f i - f j)^2) =
      (∑ i, w i*(f i)^2)*(∑ j, w j) + (∑ i, w i)*(∑ j, w j*(f j)^2)
      - 2*((∑ i, w i*f i)*(∑ j, w j*f j)) := by
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  nlinarith only [h, he]

theorem charge (p t d C a : ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (collision : (t/4)^2 ≤ d*p*C) (rotate : 4*C ≤ a) :
    t^2 ≤ 4*d*p*a := by
  nlinarith only [collision, mul_le_mul_of_nonneg_left rotate (mul_nonneg hd hp)]

theorem two_step (p t u v : ℝ) (hp : 0 < p) (hv : 0 ≤ v)
    (colour : 2*t ≤ u) (density : 4*p = 2*u+2*v+3*t)
    (wedge : 4*p^2 ≤ u+2*t) : p ≤ 4/7 := by
  have h : 7*p^2 ≤ 4*p := by linarith
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<7)).mpr
    (le_of_mul_le_mul_left (by nlinarith only [h]) hp)

theorem three_axis (p t u v z : ℝ) (hp : 0 < p) (hv : 0 ≤ v)
    (colour : 2*t ≤ u) (density : 4*p = 2*u+2*v+3*t)
    (zero : z = 1-2*p+t/2) (charge : t^2 ≤ 4*p*z) : p ≤ 49/88 := by
  have ht : 7*t ≤ 4*p := by linarith
  have h : 88*p^2 ≤ 49*p := by
    nlinarith only [charge, mul_le_mul_of_nonneg_left ht hp.le,
      congrArg (fun x : ℝ => p*x) zero, sq_nonneg (7*t-4*p)]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<88)).mpr
    (le_of_mul_le_mul_left (by nlinarith only [h]) hp)

theorem obstruction :
    ((16:ℝ)/49)^2 > 4*(4/7)*(1/49) := by norm_num

end
end E86Bridge

#print axioms E86Bridge.oneSide
#print axioms E86Bridge.perpendicular
#print axioms E86Bridge.monochrome
#print axioms E86Bridge.weighted
#print axioms E86Bridge.charge
#print axioms E86Bridge.two_step
#print axioms E86Bridge.three_axis
#print axioms E86Bridge.obstruction
