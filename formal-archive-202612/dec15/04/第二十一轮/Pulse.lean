import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Pulse04
set_option maxHeartbeats 600000
theorem harmonic (n : ℤ) (h1 : -8 ≤ n) (h2 : n ≤ 8) (h3 : 5 ∣ n) :
    n = -5 ∨ n=0 ∨ n=5 := by omega

theorem root (a b c : ℝ) (ha : 0<a) (hb : 0<b) :
    ∃ t : ℝ, a*t^2+c*t-b = 0 := by
  have hs:=Real.sq_sqrt (show 0 ≤ c^2+4*a*b by
    nlinarith [mul_pos ha hb])
  refine ⟨(-c+Real.sqrt (c^2+4*a*b))/(2*a),?_⟩
  generalize Real.sqrt (c^2+4*a*b) = d at hs ⊢
  field_simp
  nlinarith

structure Form (E : Type*) [AddCommGroup E] [Module ℝ E] where
  val : E → ℝ
  polar : E → E → ℝ
  lin : ∀ (x y : E) (r s : ℝ), val (r • x + s • y) =
        r^2*val x+r*s*polar x y+s^2*val y

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem sandwich (P Q : Form E) (hn : ∀ z, Q.val z = 0 → 0 ≤ P.val z)
    (x y : E) (hx : 0 < Q.val x) (hy : Q.val y < 0) :
    -P.val x/Q.val x ≤ -P.val y/Q.val y := by
  let a := Q.val x
  let b := -Q.val y
  let c := Q.polar x y
  have ha : 0<a := hx
  have hb : 0<b := neg_pos.mpr hy
  obtain ⟨t, ht⟩ := root a b c ha hb
  have hq : Q.val y = -b := by simp [b]
  have h1 := hn (t • x + (1:ℝ) • y) (by
    rw [Q.lin,hq]
    change t^2*a + t*1*c + 1^2*(-b) = 0
    linarith)
  have h2 := hn (b • x + (-a*t) • y) (by
    rw [Q.lin,hq]
    change b^2*a + b*(-a*t)*c + (-a*t)^2*(-b) = 0
    linarith [congrArg (fun z : ℝ => a*b*z) ht])
  rw [P.lin] at h1 h2
  have comb : 0 ≤ (a*t^2+b)*(b*P.val x+a*P.val y) := by
    linarith [mul_nonneg (mul_pos ha hb).le h1]
  have hpos : 0 < a*t^2+b := add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg t)) hb
  have h := nonneg_of_mul_nonneg_right comb hpos
  rw [hq,neg_div_neg_eq]
  apply (div_le_div_iff₀ ha hb).mpr
  linarith

theorem cone (P Q : Form E) (xp xn : E) (hp : 0 < Q.val xp) (hm : Q.val xn < 0) :
    (∀ z, Q.val z = 0 → 0 ≤ P.val z) ↔
    ∃ κ : ℝ, ∀ z, 0 ≤ P.val z + κ*Q.val z := by
  constructor
  · intro hn
    let S : Set ℝ := {s | ∃ z, 0 < Q.val z ∧ s = -P.val z / Q.val z}
    have pos : S.Nonempty := ⟨_,xp,hp,rfl⟩
    have upper (z : E) (hz : Q.val z < 0) : ∀ s ∈ S, s ≤ -P.val z/Q.val z := by
      rintro _ ⟨y,hy,rfl⟩
      exact sandwich P Q hn y z hy hz
    have bdd : BddAbove S := ⟨_,upper xn hm⟩
    refine ⟨sSup S, fun z => ?_⟩
    rcases lt_trichotomy (Q.val z) 0 with h|h|h
    · have h1 := (le_div_iff_of_neg h).mp (csSup_le pos (upper z h))
      linarith
    · rw [h,mul_zero,add_zero]
      exact hn z h
    · have h1 := (div_le_iff₀ h).mp (le_csSup bdd (show -P.val z/Q.val z ∈ S from ⟨z,h,rfl⟩))
      linarith
  · rintro ⟨κ,h⟩ z hz
    specialize h z
    rwa [hz,mul_zero,add_zero] at h

theorem halfangle (A B C D F G a b c d : ℝ) :
    A*(2*b^2)*(c^2+d^2)+B*(2*d^2)*(a^2+b^2)+C*(2*a*b)*(2*c*d)
      +D*(2*b^2)*(2*c*d)+F*(2*a*b)*(2*d^2)+G*(2*b^2)*(2*d^2) =
    2*(A*(b*c)^2+B*(a*d)^2+2*C*(b*c)*(a*d)+2*D*(b*c)*(b*d)
      +2*F*(a*d)*(b*d)+(A+B+2*G)*(b*d)^2) := by ring

theorem separation : (0:ℤ)<12592*10123-6064^2 ∧ (-613:ℤ)<0 := by decide

end Pulse04
#print axioms Pulse04.harmonic
#print axioms Pulse04.root
#print axioms Pulse04.sandwich
#print axioms Pulse04.cone
#print axioms Pulse04.halfangle
#print axioms Pulse04.separation
