import Minimum

/-!
# Complex directions at a two-ququint minimum
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

A real parameter varies along any complex vector. The homogeneous comparison
lets us test all directions without a tangent-space hypothesis.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open Filter Topology
namespace QuquintMinimum
noncomputable section

def cross (x y : ℂ) : ℝ := 2 * (x.re*y.re + x.im*y.im)
def amp (ψ η : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x, star (ψ (x+u)) * ω ^ (dot v x).val * η x
def mix (ψ η : F2 → ℂ) (u v : F2) := amp ψ η u v + amp η ψ u v
def linear (ψ η : F2 → ℂ) (u v : F2) :=
  cross (amp ψ ψ u v) (mix ψ η u v)
def quadratic (ψ η : F2 → ℂ) (u v : F2) :=
  ‖mix ψ η u v‖ ^ 2 + cross (amp ψ ψ u v) (amp η η u v)
def tangent (ψ η : F2 → ℂ) := ∑ x, cross (ψ x) (η x)

def slope (ψ η : F2 → ℂ) : ℝ :=
  (1/25) * ∑ u, ∑ v, 2 * ‖amp ψ ψ u v‖ ^ 2 * linear ψ η u v

def curvature (ψ η : F2 → ℂ) : ℝ :=
  (1/25) * ∑ u, ∑ v, ((linear ψ η u v)^2 +
    2 * ‖amp ψ ψ u v‖ ^ 2 * quadratic ψ η u v)

def line (ψ η : F2 → ℂ) (t : ℝ) (x : F2) := ψ x + (t:ℂ)*η x

private lemma measure (ψ η : F2 → ℂ) (t : ℝ) :
    mass (line ψ η t) = mass ψ + t*tangent ψ η + t^2 * mass η := by
  unfold mass tangent line
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, cross, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma vary (ψ η : F2 → ℂ) (t : ℝ) (u v : F2) :
    amp (line ψ η t) (line ψ η t) u v =
      amp ψ ψ u v + t * mix ψ η u v + (t:ℂ)^2 * amp η η u v := by
  unfold mix amp line
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private def tail (a b c d e t : ℝ) : ℝ :=
  2*a*d + 2*b*c + t*(2*a*e + 2*b*d + c^2) + t^2*(2*b*e + 2*c*d) +
    t^3*(2*c*e + d^2) + t^4*(2*d*e) + t^5*e^2

private lemma tail_sq (a b c d e t : ℝ) :
    (a+t*b+t^2*c+t^3*d+t^4*e)^2 =
      a^2+t*(2*a*b)+t^2*(b^2+2*a*c)+t^3*tail a b c d e t := by
  unfold tail
  ring

private def rem (a b c : ℂ) : ℝ → ℝ :=
  tail (‖a‖^2) (cross a b) (‖b‖^2 + cross a c) (cross b c) (‖c‖^2)

private lemma complex_fourth (a b c : ℂ) (t : ℝ) :
    ‖a+(t:ℂ)*b+(t:ℂ)^2*c‖^4 =
    ‖a‖^4 + t*(2*‖a‖^2*cross a b) + t^2*((cross a b)^2 +
      2 * ‖a‖^2 * (‖b‖^2 + cross a c)) + t^3 * rem a b c t := by
  have hx : ‖a+(t:ℂ)*b+(t:ℂ)^2*c‖^2 =
      ‖a‖^2+t*cross a b+t^2*(‖b‖^2+cross a c)+t^3*cross b c+t^4*‖c‖^2 := by
    rw [show (t : ℂ)^2 = (t:ℂ)*t by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, cross, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hx, tail_sq, pow_mul]
  rfl

private def remP (ψ η : F2 → ℂ) (t : ℝ) :=
  (1/25:ℝ) * ∑ u, ∑ v, rem (amp ψ ψ u v) (mix ψ η u v) (amp η η u v) t

private lemma pur_line (ψ η : F2 → ℂ) (t : ℝ) :
    purity (line ψ η t) = purity ψ + t*slope ψ η + t^2*curvature ψ η + t^3*remP ψ η t := by
  change (1/25:ℝ) * (∑ u, ∑ v, ‖amp (line ψ η t) (line ψ η t) u v‖^4) =
    (1/25:ℝ) * (∑ u, ∑ v, ‖amp ψ ψ u v‖^4) + _
    + t^2*curvature ψ η + t^3*remP ψ η t
  simp_rw [vary,complex_fourth]
  unfold slope curvature linear quadratic remP
  simp only [sum_add_distrib, ← mul_sum]
  ring

private def remN (b c t : ℝ) :=
  tail 1 (2*b) (b^2+2*c) (2*b*c) (c^2) t

private lemma norm_line (ψ η : F2 → ℂ) (hn : IsNormalized ψ) (t : ℝ) :
    mass (line ψ η t)^4 =
      1 + t*(4*tangent ψ η) + t^2*(6*(tangent ψ η)^2+4*mass η) +
      t^3*remN (tangent ψ η) (mass η) t := by
  rw [measure,show mass ψ=1 from hn]
  unfold remN tail
  ring

private lemma jet (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ t : ℝ, 0 ≤ t*a + t^2*b + t^3*f t) : a = 0 ∧ 0 ≤ b := by
  let g := fun t => a + t*b+t^2*f t
  have hg : Continuous g := by unfold g; fun_prop
  have hs (t) : 0 ≤ t*g t := by unfold g; linarith only [h t]
  have ha : a = 0 := by
    rcases lt_trichotomy a 0 with neg|eq|pos
    · have hn : g 0 < 0 := by simpa [g] using neg
      have e : ∀ᶠ t in 𝓝 (0:ℝ), g t < 0 :=
        hg.continuousAt.eventually_lt continuousAt_const hn
      obtain ⟨t,ht,ht'⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually e).exists
      exact False.elim ((hs t).not_gt (mul_neg_of_pos_of_neg ht ht'))
    · exact eq
    · have hp : 0 < g 0 := by simpa [g] using pos
      have e : ∀ᶠ t in 𝓝 (0:ℝ), 0 < g t :=
        continuousAt_const.eventually_lt hg.continuousAt hp
      obtain ⟨t,ht,ht'⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually e).exists
      exact False.elim ((hs t).not_gt (mul_neg_of_neg_of_pos ht ht'))
  refine ⟨ha,?_⟩
  by_contra! neg
  have hc : Continuous fun t => b+t*f t := by fun_prop
  have e : ∀ᶠ t in 𝓝 (0:ℝ), b+t*f t < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using neg)
  obtain ⟨t,ht,ht'⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually e).exists
  have neg' := mul_neg_of_pos_of_neg (pow_pos ht 2) ht'
  have he := h t
  rw [ha] at he
  linarith only [he,neg']

theorem variations {ψ : F2 → ℂ} (hs : Selected ψ) (η : F2 → ℂ) :
    slope ψ η = 4 * purity ψ * tangent ψ η ∧
    purity ψ * (6 * (tangent ψ η)^2 + 4 * mass η) ≤ curvature ψ η := by
  let f := fun t => remP ψ η t - purity ψ * remN (tangent ψ η) (mass η) t
  have cont : Continuous f := by
    unfold f remP remN rem tail
    fun_prop
  have pos (t : ℝ) :
      0 ≤ t*(slope ψ η - 4*purity ψ*tangent ψ η) +
        t^2*(curvature ψ η - purity ψ*(6*(tangent ψ η)^2+4*mass η)) + t^3*f t := by
    have h := hs.least (line ψ η t)
    rw [pur_line, norm_line ψ η hs.unit] at h
    unfold f
    linarith only [h]
  obtain ⟨a,b⟩ := jet _ _ f cont pos
  exact ⟨sub_eq_zero.mp a, sub_nonneg.mp b⟩

end
end QuquintMinimum
