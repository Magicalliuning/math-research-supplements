import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Dual form of the uniform reserve for three copies. The measure left over
may have atoms. No bounded density is needed for the remainder. -/
noncomputable section
open MeasureTheory Set
namespace CentralInterval

def Triple (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
    x+y+z = 0 → 0 ≤ f x + f y + f z

def mass (f : ℝ → ℝ) (r : ℝ) := ∫ x in -r..r, f x

variable {R : ℝ} {f : ℝ → ℝ}

private lemma tail (hf : Continuous f) (h : Triple R f)
    (t : ℝ) (p : 0 ≤ t) (q : t ≤ R) :
    0 ≤ mass f R - mass f t + mass f (R-t)/2 := by
  have aux : 0 ≤ ∫ x in t..R, f x + f (-(R+t)+x) + f (R+t-2*x) := by
    apply intervalIntegral.integral_nonneg q
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    exact h _ ⟨by linarith,by linarith⟩ _ ⟨by linarith,by linarith⟩ _
      ⟨by linarith,by linarith⟩ (by ring)
  have h₁ : Continuous (fun x => f (-(R+t)+x)) := by fun_prop
  have h₂ : Continuous (fun x => f (R+t-2*x)) := by fun_prop
  rw [intervalIntegral.integral_add ((show Continuous (fun x => f x + f (-(R+t)+x)) from hf.add h₁).intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _),intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (h₁.intervalIntegrable _ _),intervalIntegral.integral_comp_add_left,
    show -(R+t)+t = -R by ring, show -(R+t)+R = -t by ring] at aux
  have hw := intervalIntegral.integral_comp_mul_left (a := t) (b := R)
    (fun x => f (R+t-x)) (show (2 : ℝ) ≠ 0 by norm_num)
  rw [intervalIntegral.integral_comp_sub_left,smul_eq_mul,
    show R+t-2*R = -(R-t) by ring, show R+t-2*t = R-t by ring] at hw
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-R) (-t)) (hf.intervalIntegrable (-t) t)
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-R) t) (hf.intervalIntegrable t R)
  unfold mass
  linarith

theorem mass_bounds (hf : Continuous f) (h : Triple R f)
    (t : ℝ) (p : 0 ≤ t) (q : t ≤ R) :
    0 ≤ mass f R ∧ mass f t ≤ 2 * mass f R := by
  have ha := tail hf h 0 le_rfl (p.trans q)
  rw [sub_zero,show mass f 0 = 0 by simp [mass]] at ha
  have hb := tail hf h t p q
  have hc := tail hf h (R-t) (by linarith) (by linarith)
  rw [show R-(R-t) = t by ring] at hc
  constructor <;> linarith

private lemma strip (hf : Continuous f) (h : Triple R f)
    (l r c : ℝ) (hl : -R ≤ l) (hr : r ≤ R) (hlr : l ≤ r)
    (hc : c ∈ Icc (-R) R) (ha : -R ≤ -c-r) (hb : -c-l ≤ R) :
    0 ≤ (∫ x in l..r, f x) + (∫ x in -c-r..-c-l, f x) + (r-l)*f c := by
  have hs : 0 ≤ ∫ x in l..r, f x + f (-c-x) + f c := by
    apply intervalIntegral.integral_nonneg hlr
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    exact h _ ⟨by linarith,by linarith⟩ _ ⟨by linarith,by linarith⟩ c hc (by ring)
  have h₁ : Continuous (fun x => f (-c-x)) := by fun_prop
  rw [intervalIntegral.integral_add ((show Continuous (fun x => f x + f (-c-x)) from hf.add h₁).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_const,smul_eq_mul] at hs
  exact hs

private lemma tile (hf : Continuous f) (h : Triple R f)
    (s t l : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ R) (ht' : t ≤ R)
    (hl : -R ≤ l) (hr : l+(s+t) ≤ R) :
    0 ≤ (∫ x in l..l+(s+t), f x) + (∫ x in -(l+(s+t))..-l, f x) +
        (s*f t+t*f (-s)) := by
  have h₁ := strip hf h l (l+s) t hl (by linarith) (by linarith) ⟨by linarith,ht'⟩
    (by linarith) (by linarith)
  have h₂ := strip hf h (l+s) (l+(s+t)) (-s) (by linarith) hr (by linarith)
    ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
  rw [show -t-(l+s) = -(l+(s+t)) by ring] at h₁
  rw [show - -s-(l+(s+t)) = -t-l by ring,show - -s-(l+s) = -l by ring] at h₂
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) l (l+s)) (hf.intervalIntegrable _ (l+(s+t)))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-(l+(s+t))) (-t-l)) (hf.intervalIntegrable _ (-l))
  linarith

lemma tiles (hf : Continuous f) (h : Triple R f)
    (s t l : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ R) (ht' : t ≤ R)
    (hl : -R ≤ l) (k : ℕ) (hr : l+k*(s+t) ≤ R) :
    0 ≤ (∫ x in l..l+k*(s+t), f x) + (∫ x in -(l+k*(s+t))..-l, f x) +
        k*(s*f t+t*f (-s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hr ⊢
    have hkl : -R ≤ l+k*(s+t) := by
      have : 0 ≤ (k:ℝ)*(s+t) := by positivity
      linarith
    specialize ih (by linarith)
    have ht₀ := tile hf h s t (l+k*(s+t)) hs ht hs' ht' hkl (by linarith)
    rw [show l+k*(s+t)+(s+t) = l+((k:ℝ)+1)*(s+t) by ring] at ht₀
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) l (l+k*(s+t)))
      (hf.intervalIntegrable _ (l+((k:ℝ)+1)*(s+t)))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-(l+((k:ℝ)+1)*(s+t))) (-(l+k*(s+t))))
      (hf.intervalIntegrable _ (-l))
    linarith

#print axioms mass_bounds
#print axioms tiles
end CentralInterval
