import OriginAudit
import OriginAxis

/-!
# All origin amplitudes and all phases
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open QuquintCoarse QuquintAlignment OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
namespace QuquintSOS
noncomputable section

lemma off_var (ξ : F2 → ℂ) (t : ℝ) (ht : ∀ x : F2, ‖ξ x‖ = if x=0 then t else 1) :
    certPoly t ≤ 1000000 * (291^4 * off (phased ξ)) := by
  obtain ⟨a,b,c,d⟩ := totals
  have h : ∀ z ∈ table, degree z ≤ 2 := fun z hz =>
    of_decide_eq_true (List.all_eq_true.mp a z hz)
  have k := variable_certificate ξ t ht h
  change (bucket 0 table:ℝ) + (bucket 1 table:ℝ)*t + (bucket 2 table:ℝ)*t^2 ≤ _ at k
  rw [b,c,d] at k
  push_cast at k
  unfold certPoly
  linarith only [k]

lemma scaled_parts (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (b : ℂ) (z : F2 → ℂ) (he : ψ = fun x => b*z x) :
    purity ψ = ‖b‖^8 * ((C z 0)^2 + 2*(∑ u ∈ S, C z u ^ 2) + off z) := by
  have cc (u) : C ψ u = ‖b‖^4*C z u := by
    rw [he,C,C,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [norm_mul]; ring
  have cg (u w) : G ψ u w =
      (star b*b*(b*star b))* G z u w := by
    rw [he,G,G,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [star_mul]; ring
  have e : purity ψ = (C ψ 0)^2 + 2*(∑ u ∈ S, C ψ u ^ 2) + off ψ :=
    (proof_H1 ψ hn).2
  rw [e]
  unfold off
  simp only [cc,cg,norm_mul,norm_star,mul_pow,← mul_sum]
  ring

lemma parametric (ξ : F2 → ℂ) (t : ℝ) (ht : ∀ x : F2, ‖ξ x‖ = if x=0 then t else 1)
    (b : ℂ) (hb : b ≠ 0) (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (he : ψ = fun x => b * phased ξ x) :
    49/625 + 1/250000 < purity ψ := by
  have eq : ‖b‖^2*((275+16*t^2)/291) = 1 := by
    rw [← mass_var ξ t ht,mul_sum]
    rw [he] at hn
    unfold IsNormalized at hn
    simpa only [norm_mul,mul_pow] using hn
  have ineq : (49/625 + 1/250000)*((275+16*t^2)/291)^4 <
      axisPoly t / 291^4 + off (phased ξ) := by
    linarith only [poly_bound t, off_var ξ t ht]
  rw [scaled_parts ψ hn b _ he,axis_var ξ t ht]
  have h := mul_lt_mul_of_pos_left ineq (pow_pos (norm_pos_iff.mpr hb) 8)
  have e := congrArg (fun r : ℝ => r^4) eq
  linarith only [h,e]

theorem main (ψ : F2 → ℂ) (hn : IsNormalized ψ) (s : ℝ) (hs : 0 ≤ s)
    (hm : ∀ x : F2, x ≠ 0 → ‖ψ x‖ = s*‖plus x‖) :
    49/625 + 1/250000 < purity ψ := by
  rcases hs.eq_or_lt with h0|hp
  · have hz (x : F2) (hx : x ≠ 0) : ‖ψ x‖ = 0 := by rw [hm x hx,← h0,zero_mul]
    have h1 : ‖ψ 0‖^2 = 1 := by
      unfold IsNormalized at hn
      rw [sum_eq_single 0 (fun x _ hx => by simp [hz x hx]) (by simp)] at hn
      exact hn
    have hc : C ψ 0 = 1 := by
      unfold C
      rw [sum_eq_single 0 (fun x _ hx => by simp [hz x hx]) (by simp)]
      simp [h1]
    have part : purity ψ = C ψ 0 ^ 2 + 2*(∑ u ∈ S, C ψ u ^ 2)+off ψ :=
      (proof_H1 ψ hn).2
    rw [part,hc]
    have hv : 0 ≤ ∑ u ∈ S, C ψ u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have ho : 0 ≤ off ψ := by unfold off; positivity
    linarith
  let y := fun x => (s:ℂ)*plus x
  have hy (x) : ‖y x‖ = s*‖plus x‖ := by
    unfold y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs]
  have hy0 : y 0 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hy]
    apply mul_pos hp
    have h : ‖plus 0‖^2 = 16/291 := by
      rw [plus,site,show (values 4 0)^2 = 16 by decide]
      norm_num
    nlinarith [norm_nonneg (plus 0)]
  let ξ := fun x => if y x = 0 then (1:ℂ) else ψ x / y x
  have e (x) (hx : y x = 0) : ψ x = 0 := by
    have nz : x ≠ 0 := by intro g; subst x; contradiction
    apply norm_eq_zero.mp
    rw [hm x nz,← hy,hx,norm_zero]
  have ht (x : F2) : ‖ξ x‖ = if x=0 then ‖ξ 0‖ else 1 := by
    by_cases hx : x=0
    · simp [hx]
    unfold ξ
    rw [if_neg hx]
    split
    · simp
    next h =>
      rw [norm_div,hm x hx,← hy,div_self (norm_ne_zero_iff.mpr h)]
  apply parametric ξ _ ht (s:ℂ) (Complex.ofReal_ne_zero.mpr hp.ne') ψ hn
  funext x
  rw [phased,← mul_assoc]
  change ψ x = y x * ξ x
  by_cases h : y x=0
  · rw [e x h,h,zero_mul]
  · unfold ξ
    rw [if_neg h,mul_div_cancel₀ _ h]

end
end QuquintSOS
