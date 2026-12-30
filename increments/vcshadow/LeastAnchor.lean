import DropBlocked
import ModeShadow

/-!
# A single induction for every dimension and both conclusions

At the least failing dimension both deleted points of a bad pair
can be excluded from the simultaneous pattern. Every member has a
cut consisting only of such pairs. Every coordinate must also pass
the blocked-tail and simultaneous-shortening tests.
-/
namespace VCShadow.Descent
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {d k : ℕ} {B : Finset α}

def BadEdge (d : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  (cut x y (shadow d F)).card < (cut x y F).card ∧
    ∃ Q I, Pattern d F Q I ∧ x ∉ Q ∪ I ∧ y ∉ Q ∪ I

structure Barrier (d : ℕ) (F : Finset (Finset α)) : Prop extends High.Core d F where
  everyCut : ∀ B ∈ F, ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C, BadEdge d F x y
  everyPoint : ∀ x ∈ usedPoints F, ∃ T, T.card = d ∧ (blocked F x).Shatters T
  everySelection : ∀ x G, Selection F x G →
    ∃ T, x ∉ T ∧ T.card = d ∧ (positive F x G).Shatters T ∧ (negative F x G).Shatters T

theorem Least.barrier (h : Least d F) : Barrier d F := by
  refine ⟨h.toCore,?_,fun _ hx => h.blocked_full hx,fun _ _ hg => h.test hg⟩
  have hd := h.toResidualFamily.three_le
  cases d with
  | zero => omega
  | succ k =>
    intro A ha
    have hk : 1 ≤ k := by omega
    obtain ⟨C,hc,hn,hh⟩ := split_of_failure hk (h.below k hk (by omega))
      h.ac h.vc h.large h.tight.equal.ge h.toResidualFamily.not_layer ha
    refine ⟨C,hc,hn,?_⟩
    intro x hx y hy
    have he := hh x hx y hy
    refine ⟨he,?_⟩
    rw [cut_as_trace,cut_as_trace] at he
    obtain ⟨Q,I,hq,hi,hp⟩ := pattern_of_excess h.vc
      (fun A hA => Nat.le_of_succ_le (h.large _ hA)) he
    exact ⟨Q,I,hp,fun he' => notMem_erase _ _ (mem_erase.mp (union_subset hq hi he')).2,
      fun he' => notMem_erase _ _ (union_subset hq hi he')⟩

def NoBarrier (α : Type*) [DecidableEq α] : Prop :=
  ∀ (d : ℕ) (G : Finset (Finset α)), ¬ Barrier d G

theorem solve_without_barrier (h : NoBarrier α) (d : ℕ) (hd : 1 ≤ d) : SolvesAt α d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hn ha hv hl
    by_cases hlt : G.card < (shadow d G).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL : Layer d G := by
      by_contra hno
      obtain ⟨K,_,hk⟩ := residual_below hd hn ha hv hl (le_of_not_gt hlt) hno
      obtain ⟨H,hH⟩ := least_at_dimension hk (fun j hj hlt' => ih j hlt' hj)
      exact h _ H hH.barrier
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem conjecture_iff_no_barrier : Conjecture ↔ ∀ n : ℕ, NoBarrier (Fin n) := by
  constructor
  · intro h n d G hg
    have hr := hg.toResidualFamily
    exact hr.not_layer ((h n d (le_trans (by decide) hr.dimension) G
      hg.tight.nonempty hg.ac hg.vc hg.large).2.mp hg.tight.equal)
  exact fun h n d hd => solve_without_barrier (h n) d hd

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.barrier
#print axioms VCShadow.Descent.conjecture_iff_no_barrier
