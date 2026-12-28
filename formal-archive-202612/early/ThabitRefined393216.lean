import ThabitCertified122Through393216
import ThabitCertified30Through262144
import ThabitRemaining7Within196608
import ThabitThirdClass388619

/-! Combine the first hard-factor exclusion in the upper interval with the two
refined lower lists. All three range boundaries are included. -/
namespace ThabitRefined393216
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := ThabitCertified122Through393216.remaining.filter fun n =>
  (decide (196608<n) || ThabitRemaining7Within196608.remaining.contains n) &&
  (decide (262144<n) || ThabitCertified30Through262144.remaining.contains n) && (n != 388619)

theorem candidates {n : ℕ} (hn : 7<n) (hi : n ≤ 393216) (yes : Triple n) : n∈remaining := by
  apply List.mem_filter.mpr
  refine ⟨ThabitCertified122Through393216.candidates hn hi yes,?_⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases lt : 196608<n
    · exact Or.inl lt
    · exact Or.inr (ThabitRemaining7Within196608.candidates hn (by omega) yes)
  · by_cases lt : 262144<n
    · exact Or.inl lt
    · exact Or.inr (ThabitCertified30Through262144.candidates hn (by omega) yes)
  · rintro rfl; exact ThabitThirdClass388619.excluded (by decide) (Nat.ModEq.refl _) yes

theorem count : remaining.length=118 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitRefined393216
