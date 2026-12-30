import ThabitPeriodic55440

/-! Local counting consequence of the 55,440-period sieve. The bound holds
for arbitrary translates, not just for intervals starting at zero. -/
namespace ThabitPeriodicCounting
open ThabitIntervalSieve (Triple)
open ThabitPeriodic55440 (residues)

/-- At most 3,649 indices in any 55,440 consecutive positions can satisfy all
three primality constraints. `indices` can be any finite set of such positions. -/
theorem interval_bound (start : ℕ) (indices : Finset ℕ)
    (bounds : ∀ n ∈ indices, start≤n ∧ n<start+55440)
    (prime : ∀ n ∈ indices, 7<n ∧ Triple n) : indices.card ≤ 3649 := by
  rw [←ThabitPeriodic55440.residues_card]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => (n-1)%55440)
  · intro n hn
    exact ThabitPeriodic55440.residue_obstruction (prime n hn).1 (prime n hn).2
  · intro n hn m hm equal
    obtain ⟨nl,nh⟩ := bounds n hn; obtain ⟨ml,mh⟩ := bounds m hm
    have np := (prime n hn).1; have mp := (prime m hm).1
    change (n-1)%55440=(m-1)%55440 at equal
    omega

#print axioms interval_bound
end ThabitPeriodicCounting
