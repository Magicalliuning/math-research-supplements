import ThabitFrontier16384

/-! Refine the full interval using explicit divisors from the deeper trial sieve. -/
namespace ThabitFrontier26163071
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [26139959, 26140324, 26141848, 26143019, 26144467, 26145916, 26146687, 26147447, 26151439, 26151808, 26152127, 26152991, 26157887, 26159476, 26159759]
private def extra : List (ℕ × ℕ) := [(26150608, 286217453), (26150851, 679981703), (26156527, 903638969), (26147527, 2265010151)]

private theorem valid : extra.all (fun (n,d) => ThabitArchivedSieve.test n d) = true := by decide +kernel

private theorem cover : (ThabitFrontier16384.remaining ++ ThabitFrontier4896.remaining ++ [26139959,26140324]).all (fun n => remaining.contains n || (extra.map Prod.fst).contains n) = true := by decide +kernel

theorem candidates {n : ℕ} (lo : 26139138≤n) (hi : n≤26163071) (hp : Triple n) : n∈remaining := by
  have hm := ThabitFrontier16384.combined lo hi hp
  have h : n∈(ThabitFrontier16384.remaining ++ ThabitFrontier4896.remaining ++ [26139959,26140324]) := by
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  have cl := List.all_eq_true.mp cover n h
  simp only [Bool.or_eq_true,List.contains_iff_mem] at cl
  rcases cl with done|bad
  · exact done
  · obtain ⟨⟨a,d⟩,mem,rfl⟩ := List.mem_map.mp bad
    exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp valid _ mem) hp)

theorem count : remaining.length=15 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitFrontier26163071
