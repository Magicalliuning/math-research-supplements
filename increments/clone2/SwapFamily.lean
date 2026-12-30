import QuarticReduction
import Mathlib.Tactic.LinearCombination

/-! The singlet partial-swap moment family from Section 8 of
"Endpoint agreement and the referee state in two-copy quantum cloning". -/
noncomputable section
namespace Clone2.Quartic

def mA (x : ℝ) := 10+6*x
def mB (x : ℝ) := 16+24*x-18*x^3-6*x^4
def mC (x : ℝ) := 4-3*x^4
def swap (s x : ℝ) := moments s 1 (mA x) (mB x) (mA x*mC x)
  (mB x*mC x) (mA x*mC x^2)
def cycle (s : ℝ) := moments s 1 16 16 48 80 176

theorem touch (s : ℝ) (hc : s^3-2*s^2-17*s+2 = 0) :
    (s-1)*den s = 16*s*(s+1) := by
  unfold den
  linear_combination (s+1)*hc

theorem tight (s : ℝ) (hc : s^3-2*s^2-17*s+2 = 0) (r : ℝ) :
    (cycle s).cost r = 0 := by
  unfold cycle moments Data.cost
  dsimp
  linarith only [touch s hc]

def slack (s x : ℝ) :=
  16*((s^2-3)*(16-mA x)+s*(16-mB x)+48-mA x*mC x)+
  (8-s)*(2*mA x+3*mB x-mB x*mC x)+2*mB x+3*mA x*mC x-mA x*mC x^2

theorem identity (s x : ℝ) (hc : s^3-2*s^2-17*s+2 = 0) :
    -16 * (swap s x).cost (1/4) = slack s x := by
  simp only [Data.cost,swap,moments,slack]
  linarith only [touch s hc]

set_option maxHeartbeats 1000000 in
theorem west (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 7/10) :
    38 ≤ slack (5197/1000) x := by
  let u : ℝ := x - (-1)
  let v : ℝ := 7/10 - x
  have hp : 0 ≤ u := sub_nonneg.mpr hl
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have h : slack (5197/1000) x - 38 =
      (6334363328000/118587876497) * u^0 * v^9 +
      (52323257923200/118587876497) * u^1 * v^8 +
      (186120937137600/118587876497) * u^2 * v^7 +
      (371198580969600/118587876497) * u^3 * v^6 +
      (455962163775600/118587876497) * u^4 * v^5 +
      (339738286881660/118587876497) * u^5 * v^4 +
      (147222734253558/118587876497) * u^6 * v^3 +
      (26533102659285/118587876497) * u^7 * v^2 +
      (28325065080693/5929393824850) * u^8 * v^1 +
      (486301589443/5929393824850) * u^9 * v^0 := by
    unfold slack mA mB mC u v
    ring
  rw [← sub_nonneg,h]
  positivity

set_option maxHeartbeats 1000000 in
theorem east (x : ℝ) (hl : 7/10 ≤ x) (hu : x ≤ 1) :
    38 ≤ slack (5197/1000) x := by
  let u : ℝ := x - (7/10)
  let v : ℝ := 1 - x
  have hp : 0 ≤ u := sub_nonneg.mpr hl
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have h : slack (5197/1000) x - 38 =
      (486301589443/984150) * u^0 * v^9 +
      (16726084037/109350) * u^1 * v^8 +
      (68519900627/3645) * u^2 * v^7 +
      (1150562803022/6561) * u^3 * v^6 +
      (1318522360700/2187) * u^4 * v^5 +
      (88519635200/81) * u^5 * v^4 +
      (7602037491200/6561) * u^6 * v^3 +
      (1587108510400/2187) * u^7 * v^2 +
      (181992329600/729) * u^8 * v^1 +
      (717392000000/19683) * u^9 * v^0 := by
    unfold slack mA mB mC u v
    ring
  rw [← sub_nonneg,h]
  positivity

theorem box (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    16-mA x ≥ 0 ∧ 16-mB x ≥ -48 ∧ 2*mA x+3*mB x-mB x*mC x ≤ 480 := by
  have h2 : |x| ≤ 1 := abs_le.mpr ⟨hl,hu⟩
  have h3 : |x^3| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg _) h2 (n:=3)
  have h4 : |x^4| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg _) h2 (n:=4)
  have ha : mA x ≤ 16 := by unfold mA; linarith
  have hb : |mB x| ≤ 64 := by
    unfold mB
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h3,abs_le.mp h4])
  have hc : |mC x| ≤ 4 := by
    unfold mC
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h4, sq_nonneg (x^2)])
  have he := mul_le_mul hb hc (abs_nonneg (mC x)) (by norm_num)
  rw [←abs_mul] at he
  constructor
  · linarith
  constructor <;> linarith [abs_le.mp hb,abs_le.mp he]

theorem all_swaps {s x : ℝ} (hs : 5197/1000 ≤ s) (hs' : s ≤ 5198/1000)
    (hc : s^3-2*s^2-17*s+2 = 0) (hl : -1 ≤ x) (hu : x ≤ 1) :
    (swap s x).cost (1/4) ≤ -9/4 := by
  have h : 38 ≤ slack (5197/1000) x := by
    rcases le_total x (7/10) with h|h
    · exact west x hl h
    · exact east x h hu
  obtain ⟨ha,hb,hd⟩ := box x hl hu
  have t := identity s x hc
  have u := mul_nonneg (show 0 ≤ s^2-(5197/1000)^2 by nlinarith) ha
  have v := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs)
  have w := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hs)
  unfold slack at h t
  linarith only [h,t,u,v,w,hs']

end Clone2.Quartic
