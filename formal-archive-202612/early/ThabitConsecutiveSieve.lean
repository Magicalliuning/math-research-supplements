import ThabitArchivedSieve

/-! A small-factor sieve for a consecutive interval at high exponents. Zero
factor entries are allowed only for explicitly retained positions. -/
namespace ThabitConsecutiveSieve
open ThabitIntervalSieve (Triple)

def check (remain : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | start, d::more => (remain.contains start || ThabitArchivedSieve.test start d) && check remain (start+1) more

theorem sound {remain factors : List ℕ} {start n : ℕ} (h : check remain start factors=true)
    (lo : start≤n) (hi : n<start+factors.length) (hp : Triple n) : n∈remain := by
  induction factors generalizing start with
  | nil => simp only [List.length_nil,Nat.add_zero] at hi; omega
  | cons d more ih =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
    by_cases atStart : n=start
    · subst n; exact h.1.resolve_right (fun bad => ThabitArchivedSieve.sound bad hp)
    · apply ih h.2 (by omega)
      simp only [List.length_cons] at hi; omega

#print axioms sound
end ThabitConsecutiveSieve
