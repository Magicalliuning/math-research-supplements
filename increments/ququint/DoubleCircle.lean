import Quartic

/-!
# An exact two-circle inequality from a four-by-four sample
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintCircle
noncomputable section

def samples (f : ℂ → ℝ) : Triple := ⟨mid f,(coeff f).re,(coeff f).im⟩

lemma viaSamples {f : ℂ → ℝ} (h : Harm f) {s : ℂ} (hs : ‖s‖ = 1) :
    f s = (samples f).val (s^5) := by
  rw [h.samples s hs,Triple.val,samples,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  dsimp only
  ring

lemma Harm.affine {f g : ℂ → ℝ} (hf : Harm f) (hg : Harm g) (x y c : ℝ) :
    Harm (fun s => x*f s + y*g s + c) := by
  obtain ⟨a,b,d,h⟩ := hf
  obtain ⟨a',b',d',h'⟩ := hg
  refine ⟨x*a+y*a'+c,x*b+y*b',x*d+y*d',fun s hs => ?_⟩
  dsimp only
  rw [h s hs,h' s hs]
  ring

def A (f : ℂ → ℂ → ℝ) (t : ℝ) (s : ℂ) := mid (f s) - t
def B (f : ℂ → ℂ → ℝ) (s : ℂ) := (coeff (f s)).re
def D (f : ℂ → ℂ → ℝ) (s : ℂ) := (coeff (f s)).im

def Check16 (f : ℂ → ℂ → ℝ) (t : ℝ) : Prop :=
  ‖coeff (A f t)‖ ≤ mid (A f t) ∧ QuarticTest (samples (A f t)) (samples (B f)) (samples (D f))

lemma lower (f : ℂ → ℂ → ℝ) (t : ℝ) (s : ℂ) :
    t + ‖coeff (f s)‖ ≤ mid (f s) ↔
    0 ≤ A f t s ∧ 0 ≤ (A f t s)^2 - (B f s)^2 - (D f s)^2 := by
  have h := Complex.sq_norm (coeff (f s))
  rw [Complex.normSq_apply] at h
  unfold A B D
  have hn := norm_nonneg (coeff (f s))
  constructor
  · intro e
    have ha : ‖coeff (f s)‖ ≤ mid (f s) - t := by linarith
    have hd := pow_le_pow_left₀ hn ha 2
    exact ⟨by linarith,by nlinarith⟩
  · rintro ⟨ha,hb⟩
    have hx : ‖coeff (f s)‖^2 ≤ (mid (f s)-t)^2 := by nlinarith
    linarith [(sq_le_sq₀ hn ha).mp hx]

lemma root (z : ℂ) (hz : ‖z‖ = 1) : ∃ w : ℂ, ‖w‖ = 1 ∧ w^5=z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0<5 by decide)
  refine ⟨w,?_,hw⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (5:ℕ) ≠ 0 by decide)).mp
  rw [← norm_pow,hw,hz,one_pow]

theorem check16_iff (f : ℂ → ℂ → ℝ) (t : ℝ)
    (hf : ∀ z, Harm (fun s => f s z)) :
    (∀ s : ℂ, ‖s‖ = 1 → t + ‖coeff (f s)‖ ≤ mid (f s)) ↔ Check16 f t := by
  have ha : Harm (A f t) := by
    convert (hf 1).affine (hf (-1)) (1/2) (1/2) (-t) using 1
    funext s
    unfold A mid
    ring
  have hb : Harm (B f) := by
    convert (hf 1).affine (hf (-1)) (1/2) (-1/2) 0 using 1
    funext s
    simp only [B,coeff]
    ring
  have hd : Harm (D f) := by
    convert (hf Complex.I).affine (hf (-Complex.I)) (1/2) (-1/2) 0 using 1
    funext s
    simp only [D,coeff]
    ring
  have eq (s : ℂ) (hs : ‖s‖ = 1) :
      (A f t s)^2 - (B f s)^2 - (D f s)^2 =
        form (samples (A f t)) (samples (B f)) (samples (D f)) (s^5) := by
    unfold form
    rw [viaSamples ha hs,viaSamples hb hs,viaSamples hd hs]
  have mh := ha.minimum 0
  rw [zero_add] at mh
  unfold Check16
  rw [← mh, ← quartic_iff]
  constructor
  · intro h
    refine ⟨fun s hs => ((lower f t s).mp (h s hs)).1,?_⟩
    intro z hz
    obtain ⟨s,hs,rfl⟩ := root z hz
    rw [← eq s hs]
    exact ((lower f t s).mp (h s hs)).2
  · rintro ⟨h₁,h₂⟩ s hs
    apply (lower f t s).mpr
    refine ⟨h₁ s hs,?_⟩
    rw [eq s hs]
    exact h₂ _ (by rw [norm_pow,hs,one_pow])
end
end QuquintCircle
