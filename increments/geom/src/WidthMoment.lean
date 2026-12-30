import ConcaveWidth

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip

def area (g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, g x
def mean (g : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, x*g x) / area g

variable {g : ℝ → ℝ} {a b m : ℝ}

lemma affine_moment (a b m u v : ℝ) :
    (∫ x in u..v, (x-m)*(a-b*x)) =
      a*((v^2-u^2)/2-m*(v-u)) - b*((v^3-u^3)/3-m*((v^2-u^2)/2)) := by
  have he : (fun x => (x-m)*(a-b*x)) =
      (fun x : ℝ => a*(x-m) - b*(x^2-m*x)) := by funext x; ring
  rw [he,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,integral_pow,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  norm_num
  left
  ring

lemma Width.area_pos (h : Width g) : 0 < area g :=
  intervalIntegral.integral_pos zero_lt_one h.cont.continuousOn
    (fun x hx => h.nn (Ioc_subset_Icc_self hx))
    ⟨0,left_mem_Icc.mpr zero_le_one,by rw [h.start]; exact zero_lt_one⟩

lemma Width.moment (h : Width g) : (∫ x in (0:ℝ)..1, (x-mean g)*g x) = 0 := by
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun x => x * g x) (g := fun x => _ * g x)
    ((continuous_id.mul h.cont).intervalIntegrable _ _) ((continuous_const.mul h.cont).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h.area_pos.ne').symm

lemma Width.moment_at (h : Width g) (m : ℝ) :
    (∫ x in (0:ℝ)..1, (x-m)*g x) = (mean g-m)*area g := by
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun x => x * g x) (g := fun x => _ * g x)
    ((continuous_id.mul h.cont).intervalIntegrable _ _) ((continuous_const.mul h.cont).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mean,div_mul_cancel₀ _ h.area_pos.ne']
  rfl

lemma Width.moment_cont (h : Width g) (m : ℝ) : Continuous (fun x => (x-m)*g x) :=
  (continuous_id.sub continuous_const).mul h.cont

lemma Width.mean_lower (h : Width g) : 1/3 ≤ mean g := by
  let t := (1:ℝ)/3
  let b := (3:ℝ)/2 * g t
  have ht : t ∈ Icc (0:ℝ) 1 := by unfold t; constructor <;> norm_num
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (x-t)*(b-b*x) ≤ (x-t)*g x := by
    rcases le_total x t with hxt|htx
    · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hxt)
      have hh := h.chord hx (right_mem_Icc.mpr zero_le_one) hxt ht.2
      have hh' := mul_nonneg (sub_nonneg.mpr hxt) h.finish
      unfold b t at *
      linarith
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr htx)
      have hh := h.chord ht (right_mem_Icc.mpr zero_le_one) htx hx.2
      have hh' := mul_nonneg (sub_nonneg.mpr htx) h.finish
      unfold b t at *
      linarith
  have ht' := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) ((h.moment_cont t).intervalIntegrable _ _) he
  rw [affine_moment,h.moment_at] at ht'
  have hz : b*((1^2-0^2)/2-t*(1-0)) - b*((1^3-0^3)/3-t*((1^2-0^2)/2)) = 0 := by
    unfold t; ring
  rw [hz] at ht'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ht' h.area_pos)

lemma Width.constant_or_strict (h : Width g) :
    (∀ x ∈ Icc (0:ℝ) 1, g x = 1) ∨ mean g < 1/2 := by
  by_cases h1 : g 1 = 1
  · exact Or.inl fun x hx => le_antisymm (h.upper hx)
      (h1.symm.trans_le (h.anti hx (right_mem_Icc.mpr zero_le_one) hx.2))
  right
  let t := (1:ℝ) / 2
  have ht : t ∈ Icc (0:ℝ) 1 := by unfold t; constructor <;> norm_num
  have hle (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (x-t)*g x ≤ (x-t)*(g t - 0*x) := by
    rw [zero_mul,sub_zero]
    rcases le_total x t with hxt|htx
    · exact mul_le_mul_of_nonpos_left (h.anti (Ioc_subset_Icc_self hx) ht hxt) (sub_nonpos.mpr hxt)
    · exact mul_le_mul_of_nonneg_left (h.anti ht (Ioc_subset_Icc_self hx) htx) (sub_nonneg.mpr htx)
  have hlt : ∃ x ∈ Icc (0:ℝ) 1, (x-t)*g x < (x-t)*(g t - 0*x) := by
    rcases (h.upper ht).eq_or_lt with he|hp
    · refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
      have hu := (h.upper (right_mem_Icc.mpr zero_le_one)).lt_of_ne h1
      rw [he]
      unfold t
      linarith
    · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
      rw [h.start]
      unfold t at hp ⊢
      linarith
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (h.moment_cont t).continuousOn (Continuous.continuousOn (by fun_prop)) hle hlt
  rw [h.moment_at,affine_moment,show (((1:ℝ)^2-0^2)/2-t*(1-0)) = 0 by unfold t;ring,
    mul_zero,zero_mul,sub_zero] at hh
  exact sub_neg.mp (neg_of_mul_neg_left hh h.area_pos.le)

lemma Width.tangent_bound (h : Width g) (hm : m ∈ Icc (0:ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    (x-m)*(m*g x) ≤ (x-m)*(m-(1-g m)*x) := by
  rcases le_total x m with hxm|hmx
  · have hh := h.chord (left_mem_Icc.mpr zero_le_one) hm hx.1 hxm
    rw [h.start] at hh
    exact mul_le_mul_of_nonpos_left (by linarith) (sub_nonpos.mpr hxm)
  · have hh := h.chord (left_mem_Icc.mpr zero_le_one) hx hm.1 hmx
    rw [h.start] at hh
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmx)

lemma Width.at_mean (h : Width g) (hm : m ∈ Icc (0:ℝ) (1/2))
    (hmu : (∫ x in (0:ℝ)..1, (x-m)*g x) = 0) :
    1-g m ≤ 1/3 := by
  have hm' : m ∈ Icc (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : m*((x-m)*g x) ≤ (x-m)*(m-(1-g m)*x) := by
    rw [mul_left_comm]
    exact h.tangent_bound hm' hx
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_const.mul (h.moment_cont m)).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h1
  simp only [Pi.mul_apply] at he
  rw [intervalIntegral.integral_const_mul,hmu,affine_moment] at he
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < 1/3-m/2 by linarith [hm.2])
  nlinarith [sq_nonneg (3*m-1)]

end Wang.Strip
