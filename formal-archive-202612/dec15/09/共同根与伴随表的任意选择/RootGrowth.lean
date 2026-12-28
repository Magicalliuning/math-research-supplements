import Mathlib.Tactic

namespace Erdos564RootGrowth

/-- The color of the slot clique is allowed to reverse the two budgets. -/
def inc (a r : ℕ) (u e d : Bool) := a + if (u ^^ e) = d then r else 0

theorem total (a b r : ℕ) (e d : Bool) :
    inc a r false e d + inc b r true e d = a+b+r := by
  cases e <;> cases d <;> simp [inc] <;> omega

/-- Symmetric triples. A true flag marks a copy of the shared root.
    On the side which does not grow there is at most one such vertex. -/
theorem merged {V : Type*} (F : V → V → V → Bool) (flag : V → Bool)
    (u e d : Bool)
    (swap₁ : ∀ a b c, F a b c = F b a c)
    (swap₂ : ∀ a b c, F a b c = F a c b)
    (direct : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      flag a = false → flag b = false → F a b c = (u ^^ e))
    (link : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      flag a = false → flag b = true → flag c = true → F a b c = d)
    (inside : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      flag a = true → flag b = true → flag c = true → F a b c = d)
    (only : ∀ a b, a ≠ b → flag a = true → flag b = true → d = (u ^^ e))
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    F a b c = (u ^^ e) := by
  cases ha : flag a <;> cases hb : flag b <;> cases hc : flag c
  · exact direct a b c ab ac bc ha hb
  · exact direct a b c ab ac bc ha hb
  · exact (swap₂ a b c).trans (direct a c b ac ab bc.symm ha hc)
  · exact (link a b c ab ac bc ha hb hc).trans (only b c bc hb hc)
  · exact (swap₁ a b c).trans ((swap₂ b a c).trans
      (direct b c a bc ab.symm ac.symm hb hc))
  · exact (swap₁ a b c).trans ((link b a c ab.symm bc ac hb ha hc).trans (only a c ac ha hc))
  · exact (swap₂ a b c).trans ((swap₁ a c b).trans
      ((link c a b ac.symm bc.symm ab hc ha hb).trans (only a b ab ha hb)))
  · exact (inside a b c ab ac bc ha hb hc).trans (only a b ab ha hb)

/-- A run with at most B exceptional steps. Charges each reset the full upper
    bound U. The required increment is r at every other step. -/
theorem charge (A bad : ℕ → ℕ) (n U r : ℕ)
    (small : ∀ i ≤ n, A i ≤ U)
    (step : ∀ i < n, A i + r ≤ A (i+1) + bad i * (U+r)) :
    n*r ≤ U + (∑ i ∈ Finset.range n, bad i) * (U+r) := by
  suffices h : A 0 + n*r ≤ A n + (∑ i ∈ Finset.range n, bad i) * (U+r) by
    have := small n le_rfl
    omega
  clear small
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => step i (by omega))
    have := step n (by omega)
    rw [Finset.sum_range_succ, Nat.succ_mul, add_mul]
    omega

#print axioms total
#print axioms merged
#print axioms charge
end Erdos564RootGrowth
