import UnitRepair
#print axioms BlockRepair.smooth
#print axioms BlockRepair.wider
#print axioms BlockRepair.join
#print axioms BlockRepair.solve
#print axioms BlockRepair.main

open Finset
example : BlockRepair.H1 → BlockRepair.H2 →
  ∀ m t : ℕ, 1 ≤ m → ∀ a b u : Fin m → ℕ,
    (∀ i j, i ≤ j → a i ≤ a j ∧ a j + i.val ≤ a i + j.val) →
    (∀ i j, i ≤ j → b i ≤ b j ∧ b j + i.val ≤ b i + j.val) →
    Monotone u →
    (∑ i, (a i + b i + u i)) = ∑ i : Fin m, (t+i.val) →
    (∀ k : ℕ, (∑ i : Fin m with i.val < k, (a i + b i + u i)) ≤
      ∑ i : Fin m with i.val < k, (t+i.val)) →
    ∃ p q : Equiv.Perm (Fin m),
      let z := fun i => a (p i) + b (q i)
      (∀ i j, i ≤ j → z i ≤ z j ∧ z j + i.val ≤ z i + j.val) ∧
      ∀ k : ℕ, (∑ i : Fin m with i.val < k, (z i + u i)) ≤
        ∑ i : Fin m with i.val < k, (t+i.val) := BlockRepair.main
