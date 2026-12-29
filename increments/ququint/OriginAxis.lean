import Seventeen

/-!
# The varying collision axis and a scalar quartic inequality
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open QuquintCoarse
namespace QuquintSOS
def base (x : F2) : ℤ := (values 0 x)^2
def g (u : F2) := ∑ x, base (x+u) * base x
def j (u : F2) := 16 * (base u + base (-u))

lemma weights (x : F2) : (values 4 x)^2 = base x + if x=0 then 16 else 0 := by
  revert x; decide +kernel
lemma baseline : (∑ x, base x) = 275 := by decide +kernel
lemma g0 : g 0 = 6407 := by decide +kernel
lemma j0 : j 0 = 0 := by decide +kernel
lemma gg : (∑ u ∈ S, g u ^ 2) = 201630966 := by decide +kernel
lemma gj : (∑ u ∈ S, 2 * g u * j u) = 46905280 := by decide +kernel
lemma jj : (∑ u ∈ S, j u ^ 2) = 5301760 := by decide +kernel

noncomputable section
def sqMag (t : ℝ) (x : F2) : ℝ := (base x:ℝ) + if x=0 then 16*t^2 else 0

def axisPoly (t : ℝ) :=
  (6407+256*t^4)^2+2*(201630966+46905280*t^2+5301760*t^4)

def certPoly (t : ℝ) :=
  10808269022398 - 26863002*t - 354889587224*t^2

lemma poly_bound (t : ℝ) :
    (49/625 + 1/250000)*(275+16*t^2)^4 < axisPoly t + certPoly t / 1000000 := by
  unfold axisPoly certPoly
  let y := t^2 - 19/15
  have a := sq_nonneg (t-1)
  have b := sq_nonneg (y-1)
  have c := sq_nonneg (y^2-y)
  have d := sq_nonneg y
  have e := sq_nonneg (y^2)
  unfold y at b c d e
  linarith only [a,b,c,d,e]

lemma site_var (ξ : F2 → ℂ) (t : ℝ) (hξ : ∀ x : F2, ‖ξ x‖ = if x=0 then t else 1)
    (x : F2) : ‖phased ξ x‖^2 = sqMag t x/291 := by
  rw [phased,norm_mul,mul_pow,plus,site,hξ,weights,sqMag]
  by_cases hx : x=0
  · subst x
    rw [show base 0 = 0 by decide]
    norm_num
    ring
  · simp [hx]

lemma mass_var (ξ : F2 → ℂ) (t : ℝ) (hξ : ∀ x : F2, ‖ξ x‖ = if x=0 then t else 1) :
    (∑ x, ‖phased ξ x‖^2) = (275+16*t^2)/291 := by
  simp_rw [site_var ξ t hξ]
  rw [← sum_div]
  unfold sqMag
  rw [sum_add_distrib,← Int.cast_sum,baseline,sum_ite_eq',if_pos (mem_univ _)]
  norm_num

lemma convolution (t : ℝ) (u : F2) :
    (∑ x, sqMag t (x+u) * sqMag t x) =
    (g u:ℝ)+(j u:ℝ)*t^2 + if u=0 then 256*t^4 else 0 := by
  have hx (x : F2) : sqMag t (x+u) * sqMag t x =
      ((base (x+u)*base x:ℤ):ℝ) +
      (if x=0 then (base u:ℝ)*16*t^2 else 0) +
      (if x= -u then (base (-u):ℝ)*16*t^2 else 0) +
      (if x=0 then (if u=0 then 256*t^4 else 0) else 0) := by
    unfold sqMag
    simp only [Int.cast_mul,add_eq_zero_iff_eq_neg]
    by_cases h : x=0
    · subst x
      by_cases e : u=0 <;> simp [e] <;> ring
    · by_cases e : x= -u
      · have h0 : u ≠ 0 := by intro g; apply h; rw [e,g,neg_zero]
        simp [e,h0]
        ring
      · simp [h,e]
  simp_rw [hx]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Int.cast_sum]
  simp [g,j]
  ring

lemma axis_var (ξ : F2 → ℂ) (t : ℝ) (hξ : ∀ x : F2, ‖ξ x‖ = if x=0 then t else 1) :
    C (phased ξ) 0 ^ 2 + 2*(∑ u ∈ S, C (phased ξ) u ^ 2) = axisPoly t / 291^4 := by
  have hc (u) : C (phased ξ) u =
      ((g u:ℝ)+(j u:ℝ)*t^2 + if u=0 then 256*t^4 else 0)/291^2 := by
    rw [← convolution]
    unfold C
    simp_rw [site_var ξ t hξ]
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  have he (u) (hu : u ∈ S) :
      C (phased ξ) u ^ 2 =
      (((g u ^ 2:ℤ):ℝ) + ((2*g u*j u:ℤ):ℝ)*t^2 + ((j u ^ 2:ℤ):ℝ)*t^4)/291^4 := by
    rw [hc,if_neg (mem_erase.mp hu).1]
    push_cast
    ring
  rw [hc 0,g0,j0,if_pos rfl,sum_congr rfl he,← sum_div,
    sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← Int.cast_sum,← Int.cast_sum,
    ← Int.cast_sum,gg,gj,jj]
  unfold axisPoly
  push_cast
  ring
end
end QuquintSOS
