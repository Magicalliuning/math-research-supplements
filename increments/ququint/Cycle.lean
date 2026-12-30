import Density

/-!
# Reconstruction from a single multiplicative difference in characteristic five
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintCycle
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
noncomputable section

def edges (u : F2) (ψ : F2 → ℂ) (x : F2) := star (ψ (x+u)) * ψ x
def pop (u : F2) (q : F2 → ℂ) (x : F2) : ℝ :=
  ‖q x‖ * ‖q (x+u+u)‖ * ‖q (x+u+u+u+u)‖ / (‖q (x+u)‖ * ‖q (x+u+u+u)‖)
def ratio (u : F2) (q : F2 → ℂ) (x : F2) := q x / (pop u q (x+u) : ℂ)
def circuit (u : F2) (b : F2 → ℂ) (x : F2) :=
  b x * b (x+u) * b (x+u+u) * b (x+u+u+u) * b (x+u+u+u+u)

lemma fifth (x u : F2) : x+u+u+u+u+u = x := by
  funext i
  have h : ∀ a b : ZMod 5, a+b+b+b+b+b = a := by decide
  exact h (x i) (u i)

theorem populations (u : F2) (ψ : F2 → ℂ) (h : ∀ x, ψ x ≠ 0) (x : F2) :
    pop u (edges u ψ) x = ‖ψ x‖^2 := by
  have nz (y) : ‖ψ y‖ ≠ 0 := norm_ne_zero_iff.mpr (h y)
  simp only [pop,edges,norm_mul,norm_star,fifth]
  field_simp [nz]

theorem doubled (u : F2) (ψ : F2 → ℂ) (x : F2) :
    edges (u+u) ψ x * edges u ψ (x+u+u+u) =
      star (edges u ψ (x+u+u) * edges u ψ (x+u+u+u+u)) := by
  simp only [edges, fifth, star_mul, star_star, ← add_assoc]
  ring

lemma ratio_edge (u : F2) (ψ : F2 → ℂ) (h : ∀ x, ψ x ≠ 0) (x : F2) :
    ratio u (edges u ψ) x = ψ x / ψ (x+u) := by
  unfold ratio
  rw [populations u ψ h,Complex.ofReal_pow,← Complex.mul_conj']
  unfold edges
  rw [Complex.star_def]
  have hz := h (x+u)
  have hh : starRingEnd ℂ (ψ (x+u)) ≠ 0 := by simpa using hz
  field_simp

structure Data (u : F2) (q : F2 → ℂ) : Prop where
  nz : ∀ x, q x ≠ 0
  mass : ∑ x, pop u q x = 1
  closes : ∀ x, circuit u (ratio u q) x = 1

theorem data_of (u : F2) (ψ : F2 → ℂ) (hn : IsNormalized ψ) (h : ∀ x, ψ x ≠ 0) :
    Data u (edges u ψ) := by
  constructor
  · intro x
    simp [edges,h]
  · simp_rw [populations u ψ h]
    exact hn
  · intro x
    unfold circuit
    simp_rw [ratio_edge u ψ h,fifth]
    field_simp [h]

lemma pop_pos {u : F2} {q : F2 → ℂ} (hq : Data u q) (x) : 0 < pop u q x := by
  have h (y) := norm_pos_iff.mpr (hq.nz y)
  unfold pop
  exact div_pos (mul_pos (mul_pos (h _) (h _)) (h _)) (mul_pos (h _) (h _))

lemma product_pop {u : F2} {q : F2 → ℂ} (hq : Data u q) (x) :
    pop u q x * pop u q (x+u) = ‖q x‖^2 := by
  have nz (y) : ‖q y‖ ≠ 0 := norm_ne_zero_iff.mpr (hq.nz y)
  simp only [pop,fifth]
  field_simp [nz]

lemma ratio_sq {u : F2} {q : F2 → ℂ} (hq : Data u q) (x) :
    ‖ratio u q x‖^2 * pop u q (x+u) = pop u q x := by
  have hp := pop_pos hq (x+u)
  rw [ratio,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_pow,← product_pop hq]
  field_simp

def base (i : Fin 2) (a : F2 → ℂ) (x : F2) := if x i = 0 then a x else 0

def build (u : F2) (i : Fin 2) (q a : F2 → ℂ) (x : F2) : ℂ :=
  let b := ratio u q
  let z := base i a
  z x + b x * (z (x+u) + b (x+u) * (z (x+u+u) + b (x+u+u) *
    (z (x+u+u+u) + b (x+u+u+u) * z (x+u+u+u+u))))

theorem shift {u : F2} {q : F2 → ℂ} (hq : Data u q) (i : Fin 2) (a : F2 → ℂ) (x : F2) :
    build u i q a x = ratio u q x * build u i q a (x+u) := by
  have hc := hq.closes x
  unfold circuit at hc
  simp only [build,fifth]
  linear_combination -(base i a x) * hc

theorem onBase {u : F2} {i : Fin 2} (hi : u i ≠ 0) (q a : F2 → ℂ) {x : F2}
    (hx : x i = 0) : build u i q a x = a x := by
  have hn : ∀ t : ZMod 5, t ≠ 0 → t+t ≠ 0 ∧ t+t+t ≠ 0 ∧ t+t+t+t ≠ 0 := by decide
  obtain ⟨h2,h3,h4⟩ := hn _ hi
  simp [build,base,hx,hi,h2,h3,h4]

lemma propagate {u : F2} {i : Fin 2} (hi : u i ≠ 0) (P : F2 → Prop)
    (start : ∀ x, x i = 0 → P x) (step : ∀ x, P (x+u) → P x) (x : F2) : P x := by
  have hit : ∀ a b : ZMod 5, b ≠ 0 →
      a = 0 ∨ a+b = 0 ∨ a+b+b = 0 ∨ a+b+b+b = 0 ∨ a+b+b+b+b = 0 := by decide
  rcases hit (x i) _ hi with h|h|h|h|h
  · exact start x h
  · exact step x (start _ h)
  · exact step x (step _ (start _ h))
  · exact step x (step _ (step _ (start _ h)))
  · exact step x (step _ (step _ (step _ (start _ h))))

theorem rebuild {u : F2} {i : Fin 2} (hi : u i ≠ 0) (ψ : F2 → ℂ)
    (hn : IsNormalized ψ) (h : ∀ x, ψ x ≠ 0) :
    build u i (edges u ψ) ψ = ψ := by
  funext x
  refine propagate hi (fun y => build u i (edges u ψ) ψ y = ψ y)
    (fun y hy => onBase hi _ _ hy) ?_ x
  intro y hy
  rw [shift (data_of u ψ hn h), hy, ratio_edge u ψ h, div_mul_cancel₀ _ (h _)]

theorem realise {u : F2} {i : Fin 2} (hi : u i ≠ 0) {q : F2 → ℂ} (hq : Data u q)
    (a : F2 → ℂ) (ha : ∀ x, x i = 0 → ‖a x‖^2 = pop u q x) :
    let z := build u i q a
    IsNormalized z ∧ (∀ x, z x ≠ 0) ∧ (∀ x, ‖z x‖^2 = pop u q x) ∧ edges u z = q := by
  intro z
  have he : ∀ x, ‖z x‖^2 = pop u q x := by
    apply propagate hi
    · intro y hy
      rw [show z y = a y from onBase hi q a hy,ha y hy]
    · intro y hy
      have hh : z y = ratio u q y * z (y+u) := shift hq i a y
      rw [hh, norm_mul,mul_pow,hy,ratio_sq hq]
  refine ⟨?_,?_,he,?_⟩
  · unfold IsNormalized
    simp_rw [he]
    exact hq.mass
  · intro x hx
    have e := he x
    rw [hx,norm_zero] at e
    linarith [pop_pos hq x]
  · funext x
    have hh : z x = ratio u q x * z (x+u) := shift hq i a x
    have hp : (↑(pop u q (x+u)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pop_pos hq _).ne'
    have hn : z (x+u) * star (z (x+u)) = (↑(pop u q (x+u)) : ℂ) := by
      rw [Complex.star_def,Complex.mul_conj', ← Complex.ofReal_pow,he]
    rw [edges,hh,ratio]
    calc
      _ = (q x / (pop u q (x+u) : ℂ)) * (z (x+u) * star (z (x+u))) := by ring
      _ = _ := by rw [hn, div_mul_cancel₀ _ hp]

end
end QuquintCycle
