import FanExcess

/-! Type compatibility with the R2.H2 expression in the public OMA reduction.
No declaration from the upstream statement is used as a proof. -/
namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Arrays Bags
open scoped Classical

def target : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (E : Finset (Sym2 (Fin n))) (u : Finset (Fin n) → ℕ),
    0 < n ∧ (∀ p ∈ E, ¬p.IsDiag) ∧ (∑ S, u S) = k ∧
    (∀ S, u S ≠ 0 → k < S.card) ∧
    2 * (∑ c : Fin n → Fin n,
        let l := (Finset.univ.image c).card
        let e := (E.filter (fun p => (p.map c).IsDiag)).card
        let W := fun S : Finset (Fin n) =>
          ∑ x ∈ S, (2:ℕ)^(S.filter (fun y => y < x ∧ c y = c x)).card
        ((n-l).factorial:ℤ) *
          ((-1:ℤ)^(l-1) * (l-1).factorial * 2^e * ∏ S, (W S:ℤ)^u S)) =
      (n.factorial:ℤ) * 2^(E.card + ∑ S, u S*S.card)

def largeTarget : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (E : Pairs n) (u : Bag n),
    0<n ∧ loopless E ∧ count u=k ∧
    (∀ S, u S≠0 → k<S.card) ∧
    2*test E u=(n.factorial:ℤ)*2^(E.card+edges u) ∧
    ∀ t, threshold t≤k → k+t+1<n

theorem target_iff : target ↔ largeTarget := by
  constructor
  · intro h k
    obtain ⟨n,E,u,hn,he,hc,hu,hh⟩ := h k
    exact ⟨n,E,u,hn,he,hc,hu,hh,fun _ ht => array_floor ht E u hn he hc hu hh⟩
  intro h k
  obtain ⟨n,E,u,hn,he,hc,hu,hh,_⟩ := h k
  exact ⟨n,E,u,hn,he,hc,hu,hh⟩

#print axioms target_iff
end OMA.S_half_connected_spanning_subgraphs.Reserve
