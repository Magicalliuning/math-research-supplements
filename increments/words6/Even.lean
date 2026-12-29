import Forced
import EvenUpper

/-! Sharp representation number on every even left side of size at
least six. The right part of U(n) is the full powerset, with incidence
as the edge relation. The smaller witness is indexed by omitted sets. -/
namespace Words6.EvenSide

theorem exact_of_omissions {L R : Type} [Fintype L] [Fintype R] {k : ℕ}
    (hk : 3 ≤ k) (size : Fintype.card L = 2*k) {E : L → R → Prop}
    (h : Omissions E k) : Number E (k+1) :=
  ⟨by omega,upper (by omega) size E, fun _ pos small => lower hk size h pos small⟩

theorem incidence_number {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}
    (hk : 3 ≤ k) (size : Fintype.card L = 2*k) :
    Number (fun (i : L) (S : Finset L) => i ∈ S) (k+1) := by
  apply exact_of_omissions hk size
  exact fun D _ _ => ⟨Dᶜ,fun i => by simp⟩

def incidence (n : ℕ) (i : Fin n) (S : Finset (Fin n)) : Prop := i ∈ S

theorem universal (k : ℕ) (hk : 3 ≤ k) :
    Number (incidence (2*k)) (k+1) :=
  incidence_number hk (Fintype.card_fin _)

abbrev Small (k : ℕ) := {D : Finset (Fin (2*k)) // D.Nonempty ∧ D.card < k}

def truncated (k : ℕ) (i : Fin (2*k)) (D : Small k) : Prop := i ∉ D.val

theorem still_sharp (k : ℕ) (hk : 3 ≤ k) :
    Number (truncated k) (k+1) := by
  apply exact_of_omissions hk (Fintype.card_fin _)
  intro D hn hc
  exact ⟨⟨D,hn,hc⟩,fun i => by simp [truncated]⟩

#print axioms exact_of_omissions
#print axioms universal
#print axioms still_sharp
end Words6.EvenSide
