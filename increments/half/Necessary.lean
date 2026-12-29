import Double
import Prune

namespace OMA.S_half_connected_spanning_subgraphs.Join
open SimpleGraph

private lemma square_two (m : ℕ) : (2^m)^2 % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ 2 m, mul_pow, Nat.mul_mod, ih]
    decide

private lemma pair_mod (a b m : ℕ) (he : 17*a^2 = 16*(2^m)^2 + 4*b^2) :
    ¬ 3 ∣ a ∧ ¬ 3 ∣ b := by
  have h := congrArg (fun n : ℕ => n % 3) he
  change 17*a^2 % 3 = (16*(2^m)^2 + 4*b^2) % 3 at h
  rw [Nat.add_mod, Nat.mul_mod 16, square_two, Nat.mul_mod 17, Nat.mul_mod 4,
    Nat.pow_mod a, Nat.pow_mod b] at h
  have ax : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have bx : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ax with ha|ha|ha <;> rcases bx with hb|hb|hb <;>
    rw [ha,hb] at h <;> first | contradiction | omega

variable {k : ℕ} {H : Piece k}

theorem prime_three (he : NormHit H) : ¬3 ∣ Y H ∧ ¬3 ∣ B H :=
  pair_mod _ _ H.edgeSet.ncard he

/-- Every nonempty set of internal vertices closed under interior adjacency
must contain a vertex joined to exactly one terminal. -/
theorem exclusive_contact (he : NormHit H)
    (P : Fin (k+2) → Prop) (hs : ¬P (s k)) (ht : ¬P (t k))
    (hp : ∃ i, P i)
    (hc : ∀ i j, P i → ¬P j → H.Adj i j → j = s k ∨ j = t k) :
    ∃ i, P i ∧ ¬ (H.Adj (s k) i ↔ H.Adj (t k) i) := by
  classical
  by_contra h
  apply (prime_three he).1
  exact paired_cut (st_ne k) P hs ht hp hc (fun i hi => by
    by_contra hn
    exact h ⟨i,hi,hn⟩)

theorem no_twin_double (H : Piece k) (hf : Free H) (hk : 0 < k)
    (hsym : ∀ i, i ≠ s k → i ≠ t k → (H.Adj (s k) i ↔ H.Adj (t k) i)) :
    ¬IsHalfConnected (doubleGraph H) := by
  intro hh
  let P := fun i => i ≠ s k ∧ i ≠ t k
  have hp : ∃ i, P i := by
    refine ⟨⟨2, by omega⟩, ?_⟩
    exact ⟨fun he => (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val he),
      fun he => (by decide : (2:ℕ) ≠ 1) (congrArg Fin.val he)⟩
  obtain ⟨i,hi,hn⟩ := exclusive_contact ((exact_double H hf).mp hh) P
    (fun h => h.1 rfl) (fun h => h.2 rfl) hp (by
      intro i j _ h _
      by_cases e : j = s k
      · exact Or.inl e
      · exact Or.inr (Classical.byContradiction (fun ne => h ⟨e,ne⟩)))
  exact hn (hsym i hi.1 hi.2)

#print axioms prime_three
#print axioms exclusive_contact
#print axioms no_twin_double
end OMA.S_half_connected_spanning_subgraphs.Join
