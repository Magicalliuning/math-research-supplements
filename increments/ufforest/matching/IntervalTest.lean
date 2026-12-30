import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Testing a sign on a compact interval, subject to one polynomial gate.
Liuning Peng with OpenAI Codex (GPT-6). The forest application uses
the half-line discriminant of I. O. Bado, Section 6.
-/

noncomputable section
namespace ForestStability.Interval
open Polynomial Set Filter Topology
open scoped Classical

def critical (p : ℝ[X]) : Finset ℝ := p.derivative.roots.toFinset

theorem size (p : ℝ[X]) : (critical p).card ≤ p.natDegree - 1 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_derivative_le _))

def Test (p b : ℝ[X]) : Prop :=
  0 ≤ p.eval 1 ∧
  (b.eval 0 < 0 → 0 ≤ p.eval 0) ∧
  ∀ t ∈ critical p, 0 < t → t < 1 → b.eval t < 0 → 0 ≤ p.eval t

theorem valid (p b : ℝ[X]) (bd : ∀ t ∈ Icc (0:ℝ) 1, b.eval t = 0 → 0 ≤ p.eval t)
    (check : Test p b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (bx : b.eval x < 0) :
    0 ≤ p.eval x := by
  let S := Icc (0:ℝ) 1 ∩ {t | b.eval t ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le b.continuous continuous_const)
  have mem : x ∈ S := ⟨hx,bx.le⟩
  obtain ⟨t,ht,mn⟩ := hS.exists_isMinOn ⟨x,mem⟩ p.continuous.continuousOn
  suffices 0 ≤ p.eval t from this.trans (mn mem)
  have h : t ∈ Icc (0:ℝ) 1 := ht.1
  rcases (show b.eval t ≤ 0 from ht.2).eq_or_lt with z | neg
  · exact bd _ h z
  rcases h.1.eq_or_lt with left | lo
  · subst t
    exact check.2.1 neg
  rcases h.2.eq_or_lt with right | hi
  · subst t
    exact check.1
  by_cases der : p.derivative = 0
  · have e : p.eval t = p.eval 1 := by rw [eq_C_of_derivative_eq_zero der]; simp
    rw [e]
    exact check.1
  have near : S ∈ 𝓝 t := inter_mem (Icc_mem_nhds lo hi)
    (b.continuous.continuousAt.eventually (gt_mem_nhds neg) |>.mono fun _ q => le_of_lt q)
  have v : p.derivative.eval t = 0 := (mn.isLocalMin near).hasDerivAt_eq_zero (p.hasDerivAt _)
  exact check.2.2 t (Multiset.mem_toFinset.mpr ((mem_roots der).mpr v)) lo hi neg

theorem ray (a b c : ℝ) :
    (∀ y : ℝ, 0 ≤ y → 0 ≤ a*y^2+b*y+c) ↔
    0 ≤ a ∧ 0 ≤ c ∧ (b < 0 → 0 ≤ 4*a*c-b^2) := by
  constructor
  · intro h
    have hc : 0 ≤ c := by simpa using h 0 le_rfl
    have ha : 0 ≤ a := by
      by_contra! hn
      let y := (|b| + c + 1) / (-a) + 1
      have h1 : 1 ≤ y := le_add_of_nonneg_left (div_nonneg (by positivity) (neg_nonneg.mpr hn.le))
      have hy := zero_le_one.trans h1
      have eq : (-a)*(y-1) = |b|+c+1 := by
        dsimp only [y]
        rw [add_sub_cancel_right,mul_div_cancel₀ _ (neg_ne_zero.mpr hn.ne)]
      have k : a*y+b ≤ -c-1 := by linarith only [eq,le_abs_self b,hn]
      have v := mul_le_mul_of_nonneg_right k hy
      have m := mul_le_mul_of_nonneg_left h1 hc
      linarith only [h y hy,v,m,h1]
    refine ⟨ha,hc,?_⟩
    intro hb
    rcases ha.eq_or_lt with z|p
    · subst a
      have e := h ((c+1)/(-b)) (div_nonneg (by positivity) (neg_nonneg.mpr hb.le))
      have eq : (-b)*((c+1)/(-b)) = c+1 := mul_div_cancel₀ _ (neg_ne_zero.mpr hb.ne)
      linarith only [e,eq]
    have e := h ((-b)/(2*a)) (div_nonneg (neg_nonneg.mpr hb.le) (by positivity))
    have f := mul_nonneg (show 0 ≤ 4*a by positivity) e
    have id : 4*a*(a*((-b)/(2*a))^2+b*((-b)/(2*a))+c) = 4*a*c-b^2 := by
      field_simp
      ring
    rwa [id] at f
  rintro ⟨ha,hc,cond⟩ y hy
  by_cases hb : 0 ≤ b
  · positivity
  have neg := lt_of_not_ge hb
  have pos : 0 < a := by
    rcases ha.eq_or_lt with z|p
    · rw [← z] at cond
      nlinarith only [cond neg,neg]
    exact p
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
  linarith only [cond neg,sq_nonneg (2*a*y+b)]

end ForestStability.Interval
