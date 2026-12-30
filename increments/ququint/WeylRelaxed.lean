import WeylCertificates
import MaskReduction

/-!
# A continuous family passing Fourier self-duality but failing the exterior test
Liuning Peng (@Magicalliuning), with OpenAI Codex.
These are real tables, without any assumption or conclusion of pure-state realizability.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open private OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2.test_bound from MaskReduction

namespace QuquintMask
noncomputable section

def vertical : Finset P4 := univ.image (fun v : F2 => ((0:F2),v))

lemma vertical_card : vertical.card = 25 := by
  have hi : Function.Injective (fun v : F2 => ((0:F2),v)) := fun _ _ h => (Prod.mk.inj h).2
  rw [vertical, card_image_of_injective _ hi, card_univ]
  simp [F2,ZMod.card]

lemma vertical_mem (a : P4) : a ∈ vertical ↔ a.1 = 0 := by
  rcases a with ⟨u,v⟩
  simp [vertical,eq_comm]

lemma vertical_comm {a b : P4} (ha : a ∈ vertical) (hb : b ∈ vertical) : symp a b = 0 := by
  simp [symp, (vertical_mem _).mp ha, (vertical_mem _).mp hb, dot]

lemma vertical_cos (a : P4) :
    ∑ b ∈ vertical, cosine a b = if a ∈ vertical then 25 else 0 := by
  have hi : Function.Injective (fun v : F2 => ((0:F2),v)) := fun _ _ h => (Prod.mk.inj h).2
  simp only [vertical_mem a]
  rw [vertical, sum_image hi.injOn]
  have hd (v : F2) : symp a (0,v) = dot v a.1 := by
    simp [symp,dot,Fin.sum_univ_two]
    <;> ring
  have hc := congrArg Complex.re (sum_chi_dot_F2_sg a.1)
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.re_ofNat, Complex.zero_re] at hc
  simp only [cosine,hd]
  exact hc

def model (q : ℝ) (a : P4) : ℝ :=
  (24-q)/600 + (q/24-(24-q)/600) * bit vertical a + (if a = 0 then 1-q/24 else 0)

lemma model_zero (q : ℝ) : model q 0 = 1 := by
  simp only [model,bit,vertical_mem,Prod.fst_zero,↓reduceIte]
  ring

lemma model_in (q : ℝ) {a : P4} (ha : a ∈ vertical.erase 0) : model q a = q/24 := by
  rw [model,bit,if_pos (mem_erase.mp ha).2,if_neg (mem_erase.mp ha).1]
  ring

lemma model_out (q : ℝ) {a : P4} (ha : a ∉ vertical) : model q a = (24-q)/600 := by
  have h0 : a ≠ 0 := fun he => ha ((vertical_mem _).mpr (by rw [he]; rfl))
  rw [model,bit,if_neg ha,if_neg h0]
  ring

theorem model_dual (q : ℝ) (a : P4) :
    ∑ b, cosine a b * model q b = 25 * model q a := by
  have hk : (∑ b, cosine a b) = if a = 0 then 625 else 0 := by
    have hc := congrArg Complex.re (total a)
    simp only [Complex.re_sum, apply_ite Complex.re, Complex.re_ofNat, Complex.zero_re] at hc
    exact hc
  have hp (b : P4) : cosine a b * model q b =
      (24-q)/600 * cosine a b + (q/24-(24-q)/600) * (bit vertical b * cosine a b) +
      (if b = 0 then 1-q/24 else 0) := by
    by_cases hb : b = 0
    · subst b
      have he : cosine a 0 = 1 := by simp [cosine,symp,dot,chi_zero_sg]
      rw [he,model]; ring
    · rw [model,if_neg hb]; ring
  simp_rw [hp]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hk,sum_bit,vertical_cos,
    sum_ite_eq',if_pos (mem_univ _),model,bit]
  split_ifs <;> ring

lemma model_stats (q : ℝ) :
    (∑ a ∈ vertical.erase 0, model q a) = q ∧
    (∑ a, model q a ^ 2) = 49/25 - q * (24-13*q)/300 := by
  have hz : (0:P4) ∈ vertical := (vertical_mem _).mpr rfl
  have ha : (vertical.erase 0).card = 24 := by rw [card_erase_of_mem hz,vertical_card]
  have hb : (univ \ vertical).card = 600 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_P4,vertical_card]
  constructor
  · rw [sum_congr rfl (fun _ h => model_in q h),sum_const,ha,nsmul_eq_mul]
    push_cast; ring
  rw [← sum_sdiff (subset_univ vertical) (f := fun a => model q a ^ 2),
    ← add_sum_erase _ (fun a => model q a ^ 2) hz,model_zero]
  have ho (a : P4) (h : a ∈ univ \ vertical) : model q a ^ 2 = ((24-q)/600)^2 := by
    rw [model_out q (mem_sdiff.mp h).2]
  have hi (a : P4) (h : a ∈ vertical.erase 0) : model q a ^ 2 = (q/24)^2 := by
    rw [model_in q h]
  rw [sum_congr rfl ho, sum_congr rfl hi, sum_const,sum_const,ha,hb,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

theorem relaxed_obstruction (q : ℝ) (hlo : 0 < q) (hhi : q ≤ 12 / 13) :
    let A := vertical.erase 0
    let B := univ \ A
    let r := model q
    r 0 = 1 ∧ (∑ a, r a) = 25 ∧
    (∀ a ≠ (0:P4), 0 < r a ∧ r a < 1 / 25) ∧
    (∀ a, ∑ b, cosine a b * r b = 25 * r a) ∧
    (∑ a ∈ A, r a) = q ∧
    (∀ T : Finset P4, 0 ∉ T → T.card = 24 → q ≤ ∑ a ∈ T, r a) ∧
    (∀ a ∈ vertical, ∀ b ∈ vertical, symp a b = 0) ∧
    (∀ u : P4 → ℝ, (∑ b ∈ B, r b ^ 2) +
      2 * (∑ a ∈ A, u a * ∑ b ∈ B, cosine a b * r b) -
      (∑ a ∈ A, (25 * u a - ∑ b ∈ A, cosine b a * u b) ^ 2) < 49/25) := by
  intro A B r
  have h (a : P4) (ha : a ≠ 0) : q/24 ≤ r a ∧ r a < 1/25 := by
    unfold r
    by_cases hv : a ∈ vertical
    · rw [model_in q (mem_erase.mpr ⟨ha,hv⟩)]
      constructor <;> linarith only [hhi]
    · rw [model_out q hv]
      constructor <;> linarith only [hlo,hhi]
  refine ⟨model_zero q, ?_, fun a ha => ⟨lt_of_lt_of_le (by linarith only [hlo]) (h a ha).1,
    (h a ha).2⟩, model_dual q, (model_stats q).1, ?_, fun _ ha _ hb => vertical_comm ha hb, ?_⟩
  · have e := model_dual q 0
    have ek (b : P4) : cosine 0 b = 1 := by simp [cosine,symp,dot,chi_zero_sg]
    simpa only [ek,one_mul,model_zero,mul_one] using e
  · intro T ht hc
    have en : (∑ _a ∈ T, q/24) = q := by
      rw [sum_const,hc,nsmul_eq_mul]; push_cast; ring
    exact en.ge.trans (sum_le_sum fun a ha => (h a (by rintro rfl; exact ht ha)).1)
  · intro u
    refine lt_of_le_of_lt (OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2.test_bound
      cosine r u A (model_dual q)) ?_
    change (∑ a, model q a ^ 2) < _
    rw [(model_stats q).2]
    have hp : 0 < q * (24-13*q) := mul_pos hlo (by linarith only [hhi])
    linarith only [hp]

end
end QuquintMask
#print axioms QuquintMask.model_dual
#print axioms QuquintMask.model_stats
#print axioms QuquintMask.relaxed_obstruction
