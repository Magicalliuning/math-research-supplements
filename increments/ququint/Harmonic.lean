import CycleBound

/-!
# One circle from four samples
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open Finset
namespace QuquintCircle
noncomputable section

def Harm (f : ℂ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ z : ℂ, ‖z‖ = 1 → f z = a + b * (z^5).re + c * (z^5).im

lemma Harm.add {f g : ℂ → ℝ} (hf : Harm f) (hg : Harm g) :
    Harm (fun z => f z + g z) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,l,k⟩ := hg
  exact ⟨a+d,b+e,c+l,fun z hz => by dsimp only; rw [h z hz,k z hz]; ring⟩

lemma Harm.sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℝ) (h : ∀ x, Harm (f x)) :
    Harm (fun z => ∑ x ∈ s, f x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,fun z _ => by simp⟩
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x).add ih

lemma star_zpow_unit {z : ℂ} (hz : ‖z‖ = 1) (n : ℤ) : star (z^n) = z^(-n) := by
  have hn : ‖z^n‖ = 1 := by rw [norm_zpow,hz,one_zpow]
  rw [zpow_neg,Complex.star_def]
  exact (eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj',hn]; simp))

lemma singleMode (B : ℂ) (n : ℤ) (h : n = 0 ∨ n = 5 ∨ n = -5) :
    Harm (fun z => (B * z^n).re) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨B.re,0,0,fun z _ => by simp⟩
  · refine ⟨0,B.re,-B.im,fun z _ => ?_⟩
    change (B * z^(5:ℕ)).re = _
    rw [Complex.mul_re]; ring
  · refine ⟨0,B.re,B.im,fun z hz => ?_⟩
    dsimp only; rw [← star_zpow_unit hz 5]
    change (B * star (z^(5:ℕ))).re = _
    rw [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]; ring

lemma modSquare {ι : Type} [Fintype ι] (z : ι → ℂ) :
    ‖∑ i, z i‖^2 = ∑ i, ∑ j, (z i * star (z j)).re := by
  rw [show ‖∑ i, z i‖^2 = ((∑ i, z i) * star (∑ i, z i)).re by
    rw [Complex.star_def, Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]]
  rw [star_sum,sum_mul,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum,Complex.re_sum]

lemma Harm.squares {ι : Type} [Fintype ι] (v : ι → ℂ) (n : ι → ℤ)
    (h : ∀ x y, n x - n y = 0 ∨ n x - n y = 5 ∨ n x - n y = -5) :
    Harm (fun z => ‖∑ i, v i * z ^ n i‖^2) := by
  have hx : Harm (fun z => ∑ x, ∑ y, ((v x * star (v y)) * z^(n x - n y)).re) :=
    Harm.sum univ (fun x z => ∑ y, ((v x * star (v y)) * z^(n x - n y)).re)
      fun x => Harm.sum univ (fun y z => ((v x * star (v y)) * z^(n x - n y)).re)
        fun y => singleMode _ _ (h x y)
  obtain ⟨a,b,c,hf⟩ := hx
  refine ⟨a,b,c,fun z hz => ?_⟩
  dsimp only; rw [← hf z hz, modSquare]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [star_mul,star_zpow_unit hz,sub_eq_add_neg,zpow_add₀ nz]
  congr 1
  ring

def mid (f : ℂ → ℝ) := (f 1 + f (-1))/2
def coeff (f : ℂ → ℝ) : ℂ :=
  ⟨(f 1 - f (-1))/2,(f Complex.I - f (-Complex.I))/2⟩

lemma Harm.samples {f : ℂ → ℝ} (hf : Harm f) (z : ℂ) (hz : ‖z‖ = 1) :
    f z = mid f + (star (coeff f) * (z^5)).re := by
  obtain ⟨a,b,c,h⟩ := hf
  have ip : Complex.I^5 = Complex.I := by
    rw [show (5:ℕ) = 2*2+1 by decide,pow_succ,pow_mul,Complex.I_sq]
    ring
  have ineg : (-Complex.I)^5 = -Complex.I := by rw [show (-Complex.I)^5 = -(Complex.I^5) by ring,ip]
  unfold mid coeff
  rw [h z hz,h 1 (by simp),h (-1) (by simp),h Complex.I (by simp),h (-Complex.I) (by simp),
    Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,ip,ineg]
  norm_num
  ring

lemma Harm.minimum {f : ℂ → ℝ} (hf : Harm f) (t : ℝ) :
    (∀ z : ℂ, ‖z‖ = 1 → t ≤ f z) ↔ t + ‖coeff f‖ ≤ mid f := by
  constructor
  · intro h
    by_cases he : coeff f = 0
    · have hp := h 1 (by simp)
      rw [hf.samples 1 (by simp),he] at hp
      simpa [he] using hp
    have hn : ‖coeff f‖ ≠ 0 := norm_ne_zero_iff.mpr he
    let w := -(coeff f) / (‖coeff f‖ : ℂ)
    have hw : ‖w‖ = 1 := by
      unfold w
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),div_self hn]
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 5 by decide)
    have hez : ‖z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (5:ℕ) ≠ 0 by decide)).mp
      rw [← norm_pow,hz,hw,one_pow]
    have a := h z hez
    rw [hf.samples z hez,hz] at a
    have hc : star (coeff f) * w = -(‖coeff f‖ : ℂ) := by
      unfold w
      rw [← mul_div_assoc, mul_neg, mul_comm, Complex.star_def, Complex.mul_conj']
      have nc : (‖coeff f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      field_simp
    rw [hc,Complex.neg_re, Complex.ofReal_re] at a
    linarith
  · intro h z hz
    rw [hf.samples z hz]
    have hx := Complex.re_le_norm (-(star (coeff f) * z^5))
    rw [Complex.neg_re,norm_neg,norm_mul,norm_star,norm_pow,hz,one_pow,mul_one] at hx
    linarith
end
end QuquintCircle
