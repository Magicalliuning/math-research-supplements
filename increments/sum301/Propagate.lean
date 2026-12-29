import Dilution

/-!
# Propagation of full growth through a defective counting recurrence
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301
open scoped Classical

/-- Full growth beats even a fixed linear overhead at any fixed base.
The exponent witnessing the strict inequality is positive. -/
theorem beats_linear {P : ℕ → Prop} (full : FullGrowth P)
    (b C : ℕ) (hb : 1 < b) :
    ∃ j : ℕ, 0 < j ∧ (1+C*j)*(b-1)^j < (below P (b^j)).card := by
  obtain ⟨M,hM,hs⟩ := choose_block b C hb
  obtain ⟨j,hj⟩ := full (b^M) (Nat.one_lt_pow hM.ne' hb)
  have hp : 0 < j := by
    by_contra! h
    have hz : j=0 := by omega
    subst j
    have h0 := hj {0} (by intro x hx _; simp at hx; simp [show x=0 by omega])
    simp at h0
  have high := hj (below P ((b^M)^j)) (fun x hx h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hx,h⟩)
  rw [← pow_mul] at high
  refine ⟨M*j,Nat.mul_pos hM hp,lt_of_le_of_lt ?_ high⟩
  have ub := Nat.pow_le_pow_left hs j
  rw [mul_pow,←pow_mul] at ub
  have co : 1+C*(M*j) ≤ (1+2*C*b*M)^j := by
    refine le_trans ?_ (bernoulli_nat _ _)
    have hcb : C ≤ 2*C*b := (by
      have h1 : C ≤ C*b := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.mul_assoc];omega)
    rw [←Nat.mul_assoc C M]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcb)) _
  exact (Nat.mul_le_mul_right _ co).trans ub

theorem price (u v : ℕ → ℕ) (b C : ℕ)
    (init : u 0 ≤ 1)
    (step : ∀ j, u (j+1) ≤ (b-1)*u j + C*v (j+1))
    (cheap : ∀ j, 0 < j → v j ≤ (b-1)^j) (j : ℕ) :
    u j ≤ (1+C*j)*(b-1)^j := by
  induction j with
  | zero => simpa
  | succ j ih =>
    refine (step j).trans ((Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (cheap _ (by omega)))).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Losing at least one leading block at each sufficiently large
base forces the exceptional set G itself to have full growth. -/
theorem propagate {P G : ℕ → Prop} (hg : FullGrowth P)
    (recurrence : ∀ K, ∃ b ≥ K, 1 < b ∧ ∃ C : ℕ, ∀ j : ℕ,
      (below P (b^(j+1))).card ≤
        (b-1)*(below P (b^j)).card + C*(below G (b^(j+1))).card) :
    FullGrowth G := by
  by_contra bad
  obtain ⟨K,hK⟩ := dilute bad 1 (by decide)
  obtain ⟨b,hb,hb',C,step⟩ := recurrence K
  obtain ⟨j,hj,hi⟩ := beats_linear hg b C hb'
  refine hi.not_ge (price (fun t => (below P (b^t)).card)
    (fun t => (below G (b^t)).card) b C ?_ step ?_ j)
  · rw [pow_zero]
    exact (Finset.card_filter_le (Finset.range 1) P).trans (by rw [Finset.card_range])
  · intro i h
    simpa only [one_mul] using hK b hb i h

end Sum301
