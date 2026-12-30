import ResidualCaps

/-! The elementary block relaxation has an exact size-two test.
Every nonnegative split of the trace gives a scalar extremal tuple.
This necessity argument is not a matrix realizability statement. -/
noncomputable section
namespace Qutrit.Residual

def ModelBound (g k : ℝ) : Prop :=
  ∀ b c s u h j D K, Blocks g b c s u h j D K → K ≤ k*(b+c)^2

theorem attain {g b c : ℝ} (hg : 0 < g) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ h j D K : ℝ, Blocks g b c c (b/2) h j D K ∧ 2*g^2*K = cost g b c := by
  let t := τ g c c (b/2)
  let h := t/(2*g)
  let j := 2*b*t
  let D := t^2-2*g*(b/2)*(1+g^2)*c-g^2*(2+g^2)*c^2
  let K := b^2+2*(h^2-(b/2)^2)+2*j+D
  have ht : 0 ≤ t := by unfold t τ; positivity
  have he : 2*g*h = t := mul_div_cancel₀ _ (by positivity)
  refine ⟨h,j,D,K,⟨hb,le_rfl,by positivity,by linarith,
    div_nonneg ht (by positivity),he.le,?_,le_rfl,le_rfl⟩,?_⟩
  · change 2*b*t ≤ b*(t+2*g*h)
    rw [he];exact le_of_eq (by ring)
  · rw [← value_top]
    unfold value
    change 2*g^2*K =
      2*g^2*(b^2-2*(b/2)^2+4*b*t-2*g*(b/2)*(1+g^2)*c-g^2*(2+g^2)*c^2) +
        (1+2*g^2)*t^2
    unfold K j D
    linear_combination congrArg (fun z : ℝ => z^2) he

theorem model_iff {g : ℝ} (hg : 0 < g) (hg2 : g^2 ≤ 2) (k : ℝ) :
    ModelBound g k ↔ Safe (alpha g) (beta g) (gamma g) (2*g^2*k) := by
  constructor
  · intro h
    apply (safe_iff ..).mpr
    intro b c hb hc
    obtain ⟨y,j,D,K,hb',he⟩ := attain hg hb hc
    change cost g b c ≤ _
    rw [← he,mul_assoc (2*g^2) k]
    exact mul_le_mul_of_nonneg_left (h _ _ _ _ _ _ _ _ hb') (by positivity)
  · intro h b c s u y j D K a
    exact a.bound hg hg2 h

theorem upper_iff {g : ℝ} (hg : 0 < g) (hg2 : g^2 ≤ 2) (k : ℝ) :
    ModelBound g k ↔
      alpha g ≤ 2*g^2*k ∧ gamma g ≤ 2*g^2*k ∧
      (beta g ≤ 2*g^2*k ∨
        (beta g-2*g^2*k)^2 ≤ (2*g^2*k-alpha g)*(2*g^2*k-gamma g)) :=
  model_iff hg hg2 k

def optimum (g : ℝ) : ℝ :=
  if beta g ≤ alpha g then alpha g / (2*g^2)
  else (alpha g + (beta g-alpha g)^2 / (2*beta g-alpha g-gamma g))/(2*g^2)

theorem exact_min {P Q R k : ℝ} (hqr : R ≤ Q) :
    Safe P Q R k ↔ (if Q ≤ P then P else P+(Q-P)^2/(2*Q-P-R)) ≤ k := by
  split
  · next h => exact ⟨fun h' => h'.1,fun h' => ⟨h',(hqr.trans h).trans h',.inl (h.trans h')⟩⟩
  next h =>
    have hd : 0 < 2*Q-P-R := by linarith
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    have hh : (2*Q-P-R)*(k-P)-(Q-P)^2 = (k-P)*(k-R)-(Q-k)^2 := by ring
    constructor
    · rintro ⟨hp,hr,hl⟩
      rcases hl with hl|hl
      · have h₁ : 0 ≤ Q-P := by linarith
        have h₂ : Q-P ≤ k-P := by linarith
        have h₃ : Q-P ≤ 2*Q-P-R := by linarith
        simpa only [pow_two] using mul_le_mul h₂ h₃ h₁ (h₁.trans h₂)
      · linarith only [hh,hl]
    · intro hl
      have hp : P ≤ k := by
        have hs := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hl) hd
        linarith only [hs]
      have hr : R ≤ k := by
        have hh' : (Q-R)^2 ≤ (k-R)*(2*Q-P-R) := by linarith only [hl]
        have hs := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hh') hd
        linarith only [hs]
      exact ⟨hp,hr,.inr (by linarith only [hh,hl])⟩

theorem optimal_iff {g : ℝ} (hg : 0 < g) (hg2 : g^2 ≤ 2) (k : ℝ) :
    ModelBound g k ↔ optimum g ≤ k := by
  rw [model_iff hg hg2,exact_min (beta_ge hg.le)]
  unfold optimum
  split <;> rw [div_le_iff₀ (by positivity : 0 < 2*g^2),mul_comm k]

#print axioms attain
#print axioms model_iff
#print axioms upper_iff
#print axioms exact_min
#print axioms optimal_iff
end Qutrit.Residual
