import Count
import OMAReductions.R_oeis_a266191_R1_H1_R1

/-!
# Small-product abundance forces genuine odd values in both classes
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Conditional on just one residue of the small-product hypothesis of
@MonMothma1ABY (#392646). No digit-extension estimate is used.
-/

namespace Odd266.Count
open Filter OMA.S_oeis_a266191

lemma polynomial_cost (K : ℕ) : ∃ M : ℕ, ∀ d : ℕ, M ≤ d →
    3 * ((2 * height d + 1) * (K * 9^d)) < 10^d := by
  let A : ℕ := 3 * (2 * 4000^7 * 7^8 + 1) * K
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 8
    (show (0 : ℝ) ≤ 9/10 by norm_num) (by norm_num)
  have h' := h.const_mul (A : ℝ)
  rw [mul_zero] at h'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨M+1, fun d hd => ?_⟩
  have hh : (A : ℝ) * ((d : ℝ)^8 * (9/10 : ℝ)^d) < 1 := hM d (by omega)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hh
  have he : A * (d^8 * 9^d) < 10^d := by exact_mod_cast hh
  have hd1 : 1 ≤ d^8 := Nat.one_le_pow 8 d (by omega)
  have hh' : 2 * height d + 1 ≤ (2 * 4000^7 * 7^8 + 1) * d^8 := by
    have hle := Nat.pow_le_pow_left (show 4*d+3 ≤ 7*d by omega) 8
    rw [mul_pow] at hle
    unfold height
    omega
  refine lt_of_le_of_lt ?_ he
  calc
    _ ≤ 3 * (((2 * 4000^7 * 7^8 + 1) * d^8) * (K * 9^d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh')
    _ = _ := by unfold A; ring

/-- The same d works for the two residue classes. Only infinitely many
unrestricted windows with at least 10^d small products are needed. -/
theorem simultaneous (source : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧ 10^d ≤ (pairs d).card)
    (K B : ℕ) : ∃ d : ℕ, B ≤ d ∧ K * 9^d < (odds d 1).card ∧
      K * 9^d < (odds d 3).card := by
  obtain ⟨M,hM⟩ := polynomial_cost K
  obtain ⟨d,hd,hp⟩ := source (B+M)
  have hr (r : ℕ) (h : r = 1 ∨ r = 3) : K * 9^d < (odds d r).card := by
    by_contra! he
    exact (hM d (by omega)).not_ge
      (hp.trans ((inventory d r h).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))))
  exact ⟨d,by omega,hr 1 (.inl rfl),hr 3 (.inr rfl)⟩

/-- Even one of the two old residue classes would suffice. -/
theorem source_of_one {r : ℕ}
    (h : ∀ K : ℕ, ∃ d : ℕ,
      K * 10^d < ((Finset.range (16^d)).filter (fun i =>
        core (a (i+2)*a (i+3)) < 256^d ∧ core (a (i+2)*a (i+3)) % 4 = r)).card)
    (M : ℕ) : ∃ d : ℕ, M ≤ d ∧ 10^d ≤ (pairs d).card := by
  obtain ⟨d,hd⟩ := h (16^M)
  have hl : 16^M * 10^d < (pairs d).card := by
    apply hd.trans_le
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,hp⟩
  have hb : (pairs d).card ≤ 16^d := by
    simpa only [pairs,Finset.card_range] using Finset.card_le_card
      (Finset.filter_subset (fun i => core (a (i+2)*a (i+3)) < 256^d) (Finset.range (16^d)))
  refine ⟨d,?_, (Nat.le_mul_of_pos_left _ (by positivity)).trans hl.le⟩
  by_contra! hlt
  exact hl.not_ge (hb.trans ((Nat.pow_le_pow_right (by decide) hlt.le).trans
    (Nat.le_mul_of_pos_right _ (by positivity))))

theorem from_small_products (h : OMA.R_oeis_a266191_R1_H1_R1.H1) (K B : ℕ) :
    ∃ d : ℕ, B ≤ d ∧ K * 9^d < (odds d 1).card ∧ K * 9^d < (odds d 3).card :=
  simultaneous (source_of_one (r := 1) (h 1 (.inl rfl))) K B

end Odd266.Count
