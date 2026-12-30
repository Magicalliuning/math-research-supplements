import Rotation

/-!
# A three-phase test for the one-direction bound
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintCycle
namespace QuquintCircle
noncomputable section

def pin (i : Fin 2) : F2 := fun j => if j = i then 0 else 1

lemma pin_zero (i : Fin 2) : pin i i = 0 := by simp [pin]

lemma pin_label (u : F2) (i : Fin 2) : label u i (pin i) = 1 := by
  have h : i.rev ≠ i := by fin_cases i <;> decide
  simp [label,pin,h]

lemma globalBuild (u : F2) (i : Fin 2) (q a : F2 → ℂ) (c : ℂ) :
    build u i q (fun x => c * a x) = fun x => c * build u i q a x := by
  have bh (x) : base i (fun y => c * a y) x = c * base i a x := by
    by_cases e : x i = 0 <;> simp [base,e]
  funext x
  simp only [build,bh]
  ring

lemma globalRemaining (u : F2) (ψ : F2 → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    remaining u (fun x => c * ψ x) = remaining u ψ := by
  have he (v w : F2) : G (fun x => c * ψ x) v w = G ψ v w := by
    have h : c * star c = 1 := by rw [Complex.star_def,Complex.mul_conj',hc]; simp
    refine sum_congr rfl fun x _ => ?_
    simp only [star_mul]
    calc
      _ = (c * star c)^2 * (star (ψ (x+w+v)) * ψ (x+w) * (ψ (x+v) * star (ψ x))) := by ring
      _ = _ := by rw [h,one_pow,one_mul]
  unfold remaining
  simp_rw [he]

def values (u : F2) (i : Fin 2) (q a : F2 → ℂ) (z : ℂ) :=
  remaining u (turn (label u i) z (build u i q a))

def Test3 : Prop :=
  ∀ (u : F2) (i : Fin 2), u i ≠ 0 →
    ∀ q, Candidate u q → ∀ a : F2 → ℂ, (∀ x, x i = 0 → ‖a x‖^2 = pop u q x) →
    a 0 = (‖a 0‖:ℂ) → a (pin i) = (‖a (pin i)‖:ℂ) →
    49/625 - fixedEnergy u q + ‖coeff (values u i q a)‖ ≤ mid (values u i q a)

lemma normalize (z : ℂ) (hz : z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = (‖z‖:ℂ) := by
  refine ⟨(‖z‖:ℂ) / z,?_,div_mul_cancel₀ _ hz⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem exact3 : OrbitBound ↔ Test3 := by
  constructor
  · intro h u i hi q hq a ha _ _
    have hf : Harm (values u i q a) := turnedRemaining _ (label_add u i) _ _
    rw [← hf.minimum]
    intro z hz
    have bound := h u i hi q hq (turn (label u i) z a)
      (fun x hx => by rw [turn_norm _ hz, ha x hx])
    rw [turnBuild hi] at bound
    exact bound
  · intro h u i hi q hq a ha
    have ne (x) (hx : x i = 0) : a x ≠ 0 := by
      intro he
      have hh := ha x hx
      rw [he,norm_zero] at hh
      linarith [pop_pos hq.toData x]
    obtain ⟨c,hc,h0⟩ := normalize (a 0) (ne 0 rfl)
    let b := fun x => c * a x
    have nb (x) : ‖b x‖ = ‖a x‖ := by simp [b,hc]
    have bn : b (pin i) ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.mp (by rw [hc]; norm_num)) (ne _ (pin_zero i))
    obtain ⟨z,hz,hz₁⟩ := normalize _ bn
    let k := turn (label u i) z b
    have hk (x) : ‖k x‖ = ‖a x‖ := (turn_norm _ hz b x).trans (nb x)
    have k0 : k 0 = (‖k 0‖ : ℂ) := by
      rw [hk]
      have e : label u i 0 = 0 := by simp [label]
      simpa [k,turn,e,weight,b] using h0
    have k1 : k (pin i) = (‖k (pin i)‖ : ℂ) := by
      rw [hk,← nb]
      change b (pin i) * z ^ weight (label u i (pin i)) = _
      rw [pin_label,show weight 1 = 1 by decide,zpow_one,mul_comm,hz₁]
    have bound := h u i hi q hq k (fun x hx => by rw [hk,ha x hx]) k0 k1
    have hf : Harm (values u i q k) := turnedRemaining _ (label_add u i) _ _
    have hall := (hf.minimum _).mpr bound z⁻¹ (by simp [hz])
    have he : turn (label u i) z⁻¹ (build u i q k) = build u i q b := by
      unfold k
      rw [turnBuild hi]
      funext x
      simp only [turn,inv_zpow]
      have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
      rw [mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ nz),mul_one]
    unfold values at hall
    rw [he] at hall
    unfold b at hall
    rw [globalBuild,globalRemaining _ _ hc] at hall
    exact hall

theorem global_three :
    (∀ z, IsNormalized z → (49/625 : ℝ) ≤ purity z) ↔ Test3 :=
  QuquintCycle.global_iff.trans exact3
end
end QuquintCircle
