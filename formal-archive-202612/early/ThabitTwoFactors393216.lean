import ThabitRefined393216

/-! Two proper divisors reduce the certified interval list to 116 exponents. -/
namespace ThabitTwoFactors393216
open ThabitIntervalSieve (Triple)

private def factors : List (ℕ × ℕ) := [(329059, 13210874423), (334180, 181725125317)]
def remaining := ThabitRefined393216.remaining.filter fun n => !(factors.map Prod.fst).contains n

private theorem checked : factors.all (fun (n,d) => ThabitArchivedSieve.test n d) = true := by decide +kernel

theorem candidates {n : ℕ} (lo : 7 < n) (hi : n ≤ 393216) (triple : Triple n) : n ∈ remaining := by
  apply List.mem_filter.mpr
  refine ⟨ThabitRefined393216.candidates lo hi triple, ?_⟩
  cases h : (factors.map Prod.fst).contains n with
  | false => rfl
  | true =>
    obtain ⟨⟨m,d⟩, mem, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp checked _ mem) triple)

theorem count : remaining.length = 116 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitTwoFactors393216
