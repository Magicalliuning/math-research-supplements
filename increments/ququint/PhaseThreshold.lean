import Transfer
import PhaseArc

/-!
# Pure-state compensation is equivalent to a bound on weighted phase dispersion
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open QuquintAlignment PhaseBudget
namespace QuquintThreshold
noncomputable section

lemma factor (ψ : F2 → ℂ) :
    ∃ p : F2 → ℂ, UnitField p ∧ amp (fun x => ‖ψ x‖) p = ψ := by
  let p := fun x => if ψ x = 0 then (1:ℂ) else ψ x / (‖ψ x‖ : ℂ)
  refine ⟨p,?_,?_⟩
  · intro x
    by_cases h : ψ x = 0
    · simp [p,h]
    · rw [show p x = _ from if_neg (show ¬ψ x = 0 from h),
        norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  · funext x
    by_cases h : ψ x = 0
    · simp [amp,h]
    · unfold amp p
      rw [if_neg h,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

lemma magnitudes {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x) {p : F2 → ℂ} (hp : UnitField p) (x) :
    ‖amp m p x‖ = m x := by
  rw [amp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm _),hp,mul_one]

lemma normed {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x) (hn : (∑ x, m x ^ 2) = 1)
    {p : F2 → ℂ} (hp : UnitField p) : IsNormalized (amp m p) := by
  unfold IsNormalized
  simp_rw [magnitudes hm hp]
  exact hn

theorem change (M : Finset F2) {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hn : (∑ x, m x ^ 2) = 1) {p q : F2 → ℂ} (hp : UnitField p) (hq : UnitField q)
    (h : EdgeData M m p q) :
    purity (amp m q) = purity (amp m p) -
      (loss (S \ M) m q - loss (S \ M) m p) / 2 := by
  have eq : C (amp m p) = C (amp m q) := by
    funext u
    unfold C
    simp_rw [magnitudes hm hp,magnitudes hm hq]
  have ev : V (amp m p) = V (amp m q) := by unfold V; rw [eq]
  have h1 := QuquintAlignment.formula _ (normed hm hn hp)
  have h2 := QuquintAlignment.formula _ (normed hm hn hq)
  have h3 : off (amp m p) - off (amp m q) =
      energy (S \ M) (amp m p) - energy (S \ M) (amp m q) := transfer S M h
  rw [eq,ev] at h1
  rw [PhaseBudget.formula _ _ hp,PhaseBudget.formula _ _ hq]
  linarith only [h1,h2,h3]

theorem phase_iff (M : Finset F2) {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hn : (∑ x, m x ^ 2) = 1) {p q : F2 → ℂ} (hp : UnitField p) (hq : UnitField q)
    (h : EdgeData M m p q) :
    let ψ := amp m q
    let c := C ψ 0
    13/12*(c-1/25)*(37/325-c) ≤ V ψ + off ψ ↔
    loss (S \ M) m q - loss (S \ M) m p ≤ 2*(purity (amp m p)-49/625) := by
  intro ψ c
  have he := change M hm hn hp hq h
  have hf := QuquintAlignment.formula _ (normed hm hn hq)
  unfold c ψ
  constructor <;> intro e <;> linarith only [he,hf,e]

/-- With no measured phases, compare to positive magnitudes. -/
def Budget : Prop :=
  ∀ m : F2 → ℝ, (∀ x, 0 ≤ m x) → (∑ x, m x ^ 2) = 1 →
    QuquintFrame.window (amp m 1) →
    ∀ p : F2 → ℂ, UnitField p → loss S m p ≤ 2*(purity (amp m 1)-49/625)

theorem global_iff :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔ Budget := by
  have ho : UnitField (1 : F2 → ℂ) := fun _ => by simp
  have hgap (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x) (hn : ∑ x, m x^2 = 1)
      (p : F2 → ℂ) (hp : UnitField p) :
      purity (amp m p) = purity (amp m 1) - loss S m p / 2 := by
    have h := change ∅ hm hn ho hp (by intro u hu; simp at hu)
    rw [sdiff_empty,PhaseBudget.formula _ _ ho] at h
    linarith only [h]
  constructor
  · intro all m hm hn _ p hp
    linarith only [all _ (normed hm hn hp), hgap m hm hn p hp]
  · intro b
    rw [QuquintMinimum.exact]
    rintro ⟨ψ,hψ⟩
    obtain ⟨p,hp,e⟩ := factor ψ
    let m := fun x => ‖ψ x‖
    have hwin : QuquintFrame.window (amp m 1) := by
      unfold QuquintFrame.window
      simp_rw [magnitudes (show ∀ x, 0 ≤ m x from fun _ => norm_nonneg _) ho]
      exact hψ.small
    have k := b m (fun _ => norm_nonneg _) hψ.unit hwin p hp
    have t := hgap m (fun _ => norm_nonneg _) hψ.unit p hp
    change amp m p = ψ at e
    rw [e] at t
    linarith only [k,t,hψ.below]
end
end QuquintThreshold
