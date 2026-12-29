import QuarticReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Continuity

/-! Classification of interval majorants with the necessary two contacts.
Coefficients are the difference from the degree-two Hermite numerator. -/
noncomputable section
namespace Clone2.Quartic
open Set

structure Correction where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ

def Correction.eval (p : Correction) (x : ℝ) :=
  p.c0+p.c1*x+p.c2*x^2+p.c3*x^3+p.c4*x^4

def Correction.valid (p : Correction) (s : ℝ) : Prop :=
  ∀ x : ℝ, -2 ≤ x → x ≤ 2 → 0 ≤ loss x + (s-x)*p.eval x

def Correction.hits (p : Correction) : Prop := p.eval (-1) + 2*p.eval 2 ≤ 0

theorem contacts {p : Correction} {s : ℝ} (hs : 2 < s)
    (hv : p.valid s) (hh : p.hits) : p.eval (-1) = 0 ∧ p.eval 2 = 0 := by
  have a := hv (-1) (by norm_num) (by norm_num)
  have b := hv 2 (by norm_num) (by norm_num)
  norm_num [loss] at a b
  have ha := nonneg_of_mul_nonneg_right a (by linarith : 0 < s+1)
  have hb := nonneg_of_mul_nonneg_right b (by linarith : 0 < s-2)
  unfold Correction.hits at hh
  constructor <;> linarith

theorem on_closed {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hc : Continuous f)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f x) : ∀ x ∈ Icc a b, 0 ≤ f x := by
  rw [← closure_Ioo hab.ne]
  exact fun _ hx => (closure_minimal (t := {x | 0 ≤ f x}) (fun x h' => h x h')
    (isClosed_le continuous_const hc)) hx

theorem classify {p : Correction} {s : ℝ} (hs : 2 < s)
    (hv : p.valid s) (hh : p.hits) :
    (∀ x, p.eval x = loss x * (-p.c3 - p.c4*x)) ∧
    (∀ x : ℝ, -2 ≤ x → x ≤ 2 → 0 ≤ 1+(s-x)*(-p.c3 - p.c4*x)) := by
  obtain ⟨h₁,h₂⟩ := contacts hs hv hh
  let u := -p.c2-3*p.c4
  have f (x : ℝ) : p.eval x = loss x * (-p.c3-p.c4*x)+(2-x)*(x+1)*u := by
    unfold Correction.eval at h₁ h₂ ⊢
    unfold loss u
    linear_combination (2-x)/3*h₁ + (x+1)/3*h₂
  let g := fun x : ℝ => 1+(s-x)*(-p.c3-p.c4*x)
  let k := fun x : ℝ => (x+1)*g x+(s-x)*u
  have hc : Continuous k := by unfold k g; continuity
  have hk (x : ℝ) (hl : -2 ≤ x) (hu : x < 2) : 0 ≤ (x+1)*k x := by
    have h := hv x hl hu.le
    rw [f] at h
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hu)
    unfold k g
    unfold loss at h
    linarith only [h]
  have hw := on_closed (show (-2:ℝ) < -1 by norm_num) (fun x => -k x) hc.neg
      (fun x h => by
        have hm := hk x h.1.le (by linarith [h.2])
        apply nonneg_of_mul_nonneg_right _ (show 0 < -(x+1) by linarith [h.2])
        linarith only [hm])
  have he := on_closed (show (-1:ℝ) < 2 by norm_num) k hc
      (fun x h => nonneg_of_mul_nonneg_right (hk x (by linarith [h.1]) h.2)
        (show 0 < x+1 by linarith [h.1]))
  have hu : u = 0 := by
    have h₃ := hw (-1) ⟨by norm_num,le_rfl⟩
    have h₄ := he (-1) ⟨le_rfl,by norm_num⟩
    have hh' : (s+1)*u = 0 := by
      unfold k at h₃ h₄
      linarith only [h₃,h₄]
    exact (mul_eq_zero.mp hh').resolve_left (by linarith)
  refine ⟨fun x => by simp [f x,hu],?_⟩
  have hg : Continuous g := by unfold g; continuity
  have hp (x : ℝ) (hl : -2 ≤ x) (hr : x < 2) (hne : x+1 ≠ 0) : 0 ≤ g x := by
    have h := hk x hl hr
    unfold k at h
    rw [hu,mul_zero,add_zero,← mul_assoc,← sq] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero hne)
  intro x hl hr
  rcases le_total x (-1) with hx|hx
  · exact on_closed (show (-2:ℝ) < -1 by norm_num) g hg
      (fun t ht => hp t ht.1.le (by linarith [ht.2]) (by linarith [ht.2])) x ⟨hl,hx⟩
  · exact on_closed (show (-1:ℝ) < 2 by norm_num) g hg
      (fun t ht => hp t (by linarith [ht.1]) ht.2 (by linarith [ht.1])) x ⟨hx,hr⟩

theorem reduce_degree_four {p : Correction} {s : ℝ} (hs : 2 < s)
    (hv : p.valid s) (hh : p.hits) :
    ∃ r, 1/(s+2) ≤ r ∧ r ≤ 1/(s-2) ∧ ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      num s r x ≤ s^2-3+s*x+x^2+p.eval x := by
  obtain ⟨h,hp⟩ := classify hs hv hh
  obtain ⟨r,hl,hu,hr⟩ := anchored hs (-p.c3-p.c4*s) p.c4 (by
    intro x hx hy
    linarith only [hp x hx hy])
  refine ⟨r,hl,hu,fun x hx hy => ?_⟩
  rw [h]
  linarith only [hr x hx hy]

end Clone2.Quartic
