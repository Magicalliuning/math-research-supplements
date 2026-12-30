import Harmonic

/-!
# The determinant test on a second circle
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintCircle
noncomputable section

structure Triple where
  a : ℝ
  b : ℝ
  c : ℝ

def Triple.val (p : Triple) (z : ℂ) := p.a + p.b*z.re + p.c*z.im

def Triple.num (p : Triple) (t : ℝ) := (p.a+p.b)+2*p.c*t+(p.a-p.b)*t^2

def Triple.dy (p : Triple) (t : ℝ) := 2*p.c + 2*(p.a-p.b)*t

def Triple.spin (p : Triple) (t : ℝ) := 2*p.c - 4*p.b*t - 2*p.c*t^2

def point (t : ℝ) : ℂ := ⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩

lemma point_unit (t : ℝ) : ‖point t‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h : (point t).re ^ 2 + (point t).im ^ 2 = 1 := by
    simp only [point]
    have hd : 0 < 1+t^2 := by positivity
    field_simp
    ring
  rw [h, Real.sqrt_one]

lemma cover {z : ℂ} (h : ‖z‖ = 1) : z = -1 ∨ ∃ t, z = point t := by
  have e := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at e
  by_cases he : 1+z.re = 0
  · left
    apply Complex.ext
    · simp; linarith
    · have h1 : z.re = -1 := by linarith
      rw [h1] at e
      simp
      nlinarith
  right
  let t := z.im/(1+z.re)
  have h1 : 1+t^2 = 2/(1+z.re) := by
    unfold t
    field_simp
    nlinarith
  have h2 : 1-t^2 = 2*z.re/(1+z.re) := by
    unfold t
    field_simp
    nlinarith
  refine ⟨t,Complex.ext ?_ ?_⟩
  · change z.re = (1-t^2)/(1+t^2)
    rw [h1,h2]
    field_simp
  · change z.im = 2*t/(1+t^2)
    rw [h1]
    unfold t
    field_simp

def form (p q r : Triple) (z : ℂ) := (p.val z)^2 - (q.val z)^2 - (r.val z)^2

def poly (p q r : Triple) (t : ℝ) := (p.num t)^2 - (q.num t)^2 - (r.num t)^2

def critical (p q r : Triple) (t : ℝ) :=
  p.num t*p.spin t - q.num t*q.spin t - r.num t*r.spin t

lemma num_point (p : Triple) (t : ℝ) : p.num t = p.val (point t) * (1+t^2) := by
  simp only [Triple.num, Triple.val, point]
  have hd : 0 < 1+t^2 := by positivity
  field_simp
  ring

lemma poly_form (p q r : Triple) (t : ℝ) :
    poly p q r t = form p q r (point t) * (1+t^2)^2 := by
  unfold poly form
  simp_rw [num_point]
  ring

lemma num_deriv (p : Triple) (t : ℝ) : HasDerivAt p.num (p.dy t) t := by
  have h := ((hasDerivAt_const t (p.a+p.b)).add
    ((hasDerivAt_id' t).const_mul (2*p.c))).add
      (((hasDerivAt_id' t).pow 2).const_mul (p.a-p.b))
  convert h using 1 <;> try rfl
  norm_num [Triple.dy]; ring

private lemma spin_eq (p : Triple) (t : ℝ) :
    p.spin t = p.dy t*(1+t^2) - 2*t*p.num t := by
  unfold Triple.spin Triple.dy Triple.num
  ring

lemma at_min (p q r : Triple) (t : ℝ)
    (h : ∀ s, form p q r (point t) ≤ form p q r (point s)) :
    critical p q r t = 0 := by
  let m := form p q r (point t)
  let g := fun x => poly p q r x - m*(1+x^2)^2
  have eq : poly p q r t = m*(1+t^2)^2 := poly_form p q r t
  have hl : IsMinOn g Set.univ t := by
    intro x _
    change g t ≤ g x
    unfold g
    rw [eq,sub_self,poly_form]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
  have hd : HasDerivAt g
      (2 * (p.num t*p.dy t - q.num t*q.dy t - r.num t*r.dy t) - 4*m*t*(1+t^2)) t := by
    have hp := (((num_deriv p t).pow 2).sub ((num_deriv q t).pow 2)).sub ((num_deriv r t).pow 2)
    have hq := (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id' t).pow 2)).pow 2).const_mul m
    convert hp.sub hq using 1 <;> try rfl
    norm_num
    ring
  have hx := (hl.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  unfold critical
  simp_rw [spin_eq]
  unfold poly at eq
  linear_combination (1+t^2)/2 * hx - 2*t*eq

def QuarticTest (p q r : Triple) : Prop :=
  0 ≤ form p q r (-1) ∧ ∀ t, critical p q r t = 0 → 0 ≤ poly p q r t

theorem quartic_iff (p q r : Triple) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ form p q r z) ↔ QuarticTest p q r := by
  constructor
  · intro h
    refine ⟨h _ (by simp), fun t _ => ?_⟩
    rw [poly_form]
    exact mul_nonneg (h _ (point_unit t)) (sq_nonneg _)
  · rintro ⟨pole,finite⟩ z hz
    have cont : Continuous (form p q r) := by unfold form Triple.val; fun_prop
    obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
      ⟨1,by simp⟩ cont.continuousOn
    rw [Metric.mem_sphere,dist_zero_right] at hw
    apply le_trans _ (hm (show z ∈ Metric.sphere (0:ℂ) 1 by simpa using hz))
    rcases cover hw with he|⟨t,he⟩
    · rwa [he]
    · subst w
      have hcrit := at_min p q r t (fun s => hm (by simpa using point_unit s))
      have hx := finite t hcrit
      rw [poly_form] at hx
      exact nonneg_of_mul_nonneg_left hx (by positivity)
end
end QuquintCircle
