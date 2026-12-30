import ThabitWindowSmoothCandidates

/-! The factor 19508844049 of the first entry at 351328 trims the list and
preserves the finite equivalence to smoothness of the divisor sum. -/
namespace ThabitAdditional351328
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ArithmeticFunction

def remaining := ThabitWindowAfter162399.remaining.erase 351328

theorem excluded : ¬Triple 351328 := ThabitArchivedSieve.sound (d:=19508844049) (by decide +kernel)

theorem candidates {n : ℕ} (hn : 7<n) (hi : n ≤ 393216) (h : Triple n) : n ∈ remaining := by
  have ne : n ≠ 351328 := by rintro rfl; exact excluded h
  exact (List.mem_erase_of_ne ne).mpr (ThabitWindowAfter162399.candidates hn hi h)

theorem count : remaining.length=114 ∧ remaining.Nodup := by decide +kernel

theorem exists_iff : (∃ n, 7<n ∧ n ≤ 393216 ∧ Triple n) ↔ ∃ n ∈ remaining, Smooth (sigma 1 (product n)) := by
  constructor
  · rintro ⟨n,hn,hi,hp⟩
    exact ⟨n,candidates hn hi hp,(ThabitWindowSmoothCandidates.pointwise (ThabitWindowAfter162399.candidates hn hi hp)).mp hp⟩
  · rintro ⟨n,mem,sm⟩
    exact ThabitWindowSmoothCandidates.exists_iff.mpr ⟨n,List.mem_of_mem_erase mem,sm⟩

#print axioms candidates
#print axioms count
#print axioms exists_iff
end ThabitAdditional351328
