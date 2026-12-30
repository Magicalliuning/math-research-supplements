import AreaPhases

/-! A monomial version with a direct secant estimate up to and including
the boundary. The image convexity condition is kept visible. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart

lemma powers (m : ℕ) {R : ℝ} (hR : 0 ≤ R) {z w : ℂ} (hz : ‖z‖ ≤ R)
    (hw : ‖w‖ ≤ R) :
    ‖z^(m+1)-w^(m+1)‖ ≤ (m+1:ℝ)*R^m*‖z-w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : z^(m+1+1)-w^(m+1+1) =
        z*(z^(m+1)-w^(m+1)) + w^(m+1)*(z-w) := by ring
    rw [he]
    calc
      _ ≤ ‖z‖*‖z^(m+1)-w^(m+1)‖ + ‖w‖^(m+1)*‖z-w‖ := by
        simpa only [norm_mul,norm_pow] using
          norm_add_le (z*(z^(m+1)-w^(m+1))) (w^(m+1)*(z-w))
      _ ≤ R * ((m+1:ℝ)*R^m*‖z-w‖) + R^(m+1)*‖z-w‖ :=
        add_le_add (mul_le_mul hz ih (norm_nonneg _) hR)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

def mono (a : ℂ) (n : ℕ) (z : ℂ) : ℂ := conj a * z^n

@[simp] lemma mono_chart (a z : ℂ) (n : ℕ) :
    chart (mono a n) z = z + a * (conj z)^n := by
  simp [chart,mono]

theorem mono_inj (m : ℕ) (a : ℂ) (D : Set ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ z ∈ D, ‖z‖ ≤ R) (ha : ‖a‖*((m+1:ℝ)*R^m) < 1) :
    InjOn (chart (mono a (m+1))) D := by
  intro z hz w hw he
  by_contra hne
  have hd : 0 < ‖z-w‖ := norm_sub_pos_iff.mpr hne
  have hn : ‖z-w‖ = ‖a‖ * ‖z^(m+1) - w^(m+1)‖ := by
    have h1 : z-w = -conj (conj a * (z^(m+1)-w^(m+1))) := by
      unfold chart mono at he
      rw [mul_sub,map_sub]
      linear_combination he
    rw [h1,norm_neg,Complex.norm_conj,norm_mul,Complex.norm_conj]
  have hu := mul_le_mul_of_nonneg_left (powers m hR (hD z hz) (hD w hw)) (norm_nonneg a)
  have hl := mul_lt_mul_of_pos_right ha hd
  rw [one_mul] at hl
  rw [←mul_assoc] at hu
  linarith

lemma mono_deriv (a : ℂ) (m : ℕ) (z : ℂ) :
    HasDerivAt (mono a m) (conj a * ((m:ℂ) * z^(m-1))) z := by
  simpa only [mono,id_eq,mul_one] using ((hasDerivAt_id' z).pow m).const_mul (conj a)

lemma mono_phase {D : Set ℂ} {r : ℂ} {q : ℕ} (a : ℂ) (m : ℕ)
    (hp : IsPrimitiveRoot r q) (hr : Complex.normSq r = 1)
    (hi : ∀ z ∈ D, r*z ∈ D) :
    Phase D (mono a m) r q m := by
  refine ⟨hp,hr,hi,?_⟩
  intro z _
  simp only [mono,mul_pow]
  ring

theorem all_mono22 (e : Coordinates) (a r : ℂ) (D : Set ℂ)
    (hp : IsPrimitiveRoot r 60) (hr : Complex.normSq r = 1)
    (hi : ∀ z ∈ D, r*z ∈ D) (hD : MeasurableSet D)
    (hR : ∀ z ∈ D, ‖z‖ ≤ 200001/200000) (ha : ‖a‖ ≤ 1/500)
    (hk : IsConvexBody (e '' (chart (mono a 22) '' D))) :
    ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (uniformOn (e '' (chart (mono a 22) '' D))) := by
  apply (mono_phase a 22 hp hr hi).all60 e hk hD
    (by unfold mono; fun_prop) _ (fun z _ => mono_deriv a 22 z)
  apply mono_inj 21 a D _ (by norm_num : (0:ℝ) ≤ 200001/200000) hR
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (by positivity))
  norm_num

theorem three_mono4 (e : Coordinates) (a r : ℂ) (D : Set ℂ)
    (hp : IsPrimitiveRoot r 6) (hr : Complex.normSq r = 1)
    (hi : ∀ z ∈ D, r*z ∈ D) (hD : MeasurableSet D)
    (hR : ∀ z ∈ D, ‖z‖ ≤ 201/200) (ha : ‖a‖ ≤ 1/30)
    (hk : IsConvexBody (e '' (chart (mono a 4) '' D))) :
    CompletelyMixable 3 (uniformOn (e '' (chart (mono a 4) '' D))) := by
  apply (mono_phase a 4 hp hr hi).mix e hk hD
    (by unfold mono; fun_prop) _ (fun z _ => mono_deriv a 4 z) _
    (by decide) (k := 2) rfl (by decide) (by decide)
  apply mono_inj 3 a D _ (by norm_num : (0:ℝ) ≤ 201/200) hR
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (by positivity))
  norm_num

#print axioms mono_inj
#print axioms all_mono22
#print axioms three_mono4
end AreaChart
