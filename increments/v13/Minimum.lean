import Mattioni
import Six

noncomputable section
namespace V13

theorem nonempty : ∃ n, attainable n := ⟨14,Tet.Example14.upper⟩

open scoped Classical in
def minimum : ℕ := Nat.find nonempty

theorem least : IsLeast {n | attainable n} minimum := by
  classical
  exact ⟨Nat.find_spec nonempty,fun _ h => Nat.find_min' nonempty h⟩

theorem interval : 7 ≤ minimum ∧ minimum ≤ 14 :=
  ⟨lower least.1,least.2 Tet.Example14.upper⟩

def obstruction (n : ℕ) :=
  ∀ v : Fin n → E, (interior (hull v)).Nonempty →
    ∃ s, pack (hull v) s ∧ (∀ a ∈ s, a.2 ≤ 1/2) ∧ split v s

theorem obstruction_iff (n : ℕ) : obstruction n ↔ n < minimum := by
  have eq := not_congr (atMost n)
  push Not at eq
  change (∀ m ≤ n, ¬attainable m) ↔ obstruction n at eq
  exact eq.symm.trans ⟨fun no => lt_of_not_ge fun le => no _ le least.1,
    fun lt _ le h => (lt_of_le_of_lt le lt).not_ge (least.2 h)⟩

theorem fourteen_iff : minimum = 14 ↔ obstruction 13 := by
  rw [obstruction_iff]
  have := interval.2
  omega

theorem thirteen_iff : minimum = 13 ↔ obstruction 12 ∧ ¬obstruction 13 := by
  rw [obstruction_iff,obstruction_iff]
  omega

end V13
