import WeylPlateau
/-!
# Weighted commutation identity at an arbitrary cap
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

def cost (ψ : F2 → ℂ) (b : ℝ) : ℝ :=
  ∑ a ∈ nz, ∑ x ∈ nz, ker a x * shortfall ψ b a * shortfall ψ b x

lemma cost_nonneg (ψ : F2 → ℂ) (b : ℝ) (hb : ∀ a ≠ (0 : P4), weylPow ψ a ≤ b) :
    0 ≤ cost ψ b :=
  sum_nonneg fun a ha => sum_nonneg fun x hx => mul_nonneg
    (mul_nonneg (ker_nonneg _ _) (sub_nonneg.mpr (hb a (mem_erase.mp ha).1)))
    (sub_nonneg.mpr (hb x (mem_erase.mp hx).1))

theorem cost_identity (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ) :
    8125 * (purity ψ - 49/625) + 13 * cost ψ b = 12 * (625 * (26*b-1)^2 - 1) := by
  have he (a : P4) (ha : a ∈ nz) :
      (∑ x ∈ nz, ker a x * shortfall ψ b a * shortfall ψ b x) =
        25 * ((26*b-1) * shortfall ψ b a - shortfall ψ b a ^ 2) := by
    have h1 := shortfall_balance ψ hn b a (mem_erase.mp ha).1
    calc
      _ = shortfall ψ b a * (∑ x ∈ nz, ker a x * shortfall ψ b x) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1]; ring
  have hs : ∑ a ∈ nz, shortfall ψ b a ^ 2 =
      624 * b ^ 2 - 48 * b + (25 * purity ψ - 1) := by
    have e (a : P4) : shortfall ψ b a ^ 2 =
        b ^ 2 - (2*b) * weylPow ψ a + weylPow ψ a ^ 2 := by unfold shortfall; ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold nz
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, card_P4, nsmul_eq_mul,
      sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
      sum_weylPow_all ψ hn, ← purity_eq_weylPow, weylPow_zero_eq_one ψ hn]
    norm_num
    ring
  unfold cost
  rw [sum_congr rfl he, ← mul_sum, sum_sub_distrib, ← mul_sum, hs, total_shortfall ψ hn]
  ring

/-- Any nonidentity cap can be used. One may take the actual maximum. -/
theorem cost_iff (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ) :
    49 / 625 ≤ purity ψ ↔ 13 * cost ψ b ≤ 12 * (625 * (26*b-1)^2 - 1) := by
  constructor <;> intro h <;> linarith only [cost_identity ψ hn b, h]

theorem cap_criterion (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hb : ∀ a ≠ (0 : P4), weylPow ψ a ≤ 1 / 25) :
    49 / 625 ≤ purity ψ ↔
      ∀ a ≠ (0 : P4), ∀ x ≠ (0 : P4), weylPow ψ a < 1 / 25 →
        weylPow ψ x < 1 / 25 → symp a x = 0 := by
  have hd (x : P4) (hx : x ∈ nz) : 0 ≤ shortfall ψ (1/25) x :=
    sub_nonneg.mpr (hb x (mem_erase.mp hx).1)
  rw [cost_iff ψ hn (1/25)]
  constructor
  · intro h a ha x hx ha' hx'
    have hc : cost ψ (1/25) = 0 := by linarith only [h,cost_nonneg ψ _ hb]
    unfold cost at hc
    have h1 := (sum_eq_zero_iff_of_nonneg
      (fun i hi => sum_nonneg fun j hj => mul_nonneg
        (mul_nonneg (ker_nonneg i j) (hd i hi)) (hd j hj))).mp hc a (mem_erase.mpr ⟨ha,mem_univ _⟩)
    have h2 := (sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (mul_nonneg (ker_nonneg a j) (hd a (mem_erase.mpr ⟨ha,mem_univ _⟩)))
        (hd j hj))).mp h1 x (mem_erase.mpr ⟨hx,mem_univ _⟩)
    by_contra hax
    have hk : 0 < ker a x := lt_of_lt_of_le (by norm_num) (ker_gap a x hax)
    exact (mul_pos (mul_pos hk (sub_pos.mpr ha')) (sub_pos.mpr hx')).ne' h2
  intro h
  have hc : cost ψ (1/25) = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun x hx => ?_
    rcases (hb a (mem_erase.mp ha).1).eq_or_lt with he | ha'
    · rw [shortfall,he,sub_self,mul_zero,zero_mul]
    rcases (hb x (mem_erase.mp hx).1).eq_or_lt with he | hx'
    · simp only [shortfall,he,sub_self,mul_zero]
    rw [ker,h a (mem_erase.mp ha).1 x (mem_erase.mp hx).1 ha' hx',
      chi_zero_sg,Complex.one_re,sub_self,zero_mul,zero_mul]
  rw [hc]
  norm_num

end
end QuquintMask
#print axioms QuquintMask.cost_identity
#print axioms QuquintMask.cost_iff
#print axioms QuquintMask.cap_criterion
