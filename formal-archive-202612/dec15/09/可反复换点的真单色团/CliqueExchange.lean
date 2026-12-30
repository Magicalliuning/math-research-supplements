import Mathlib.Tactic

namespace Erdos564CliqueExchange
open Finset

/-- Blocks carry one colour/condition label. Root names include the label.
    A block lost at deletion of an edge cannot have all its edges deleted
    under its own label. Only low-degree root deletions use the budget. -/
theorem prune {Edge Root Block Label : Type*}
    [DecidableEq Edge] [DecidableEq Root] [DecidableEq Block] [Nonempty Label]
    (edges : Block → Finset Edge) (faces : Block → Finset Root)
    (tag : Block → Label) (eligible : Edge → Label → Prop) (B : ℕ)
    (A : Finset Edge) (R : Finset Root) (X : Finset Block)
    (he : ∀ x ∈ X, edges x ⊆ A)
    (hr : ∀ x ∈ X, faces x ⊆ R)
    (hn : ∀ x ∈ X, (edges x).Nonempty) :
    ∃ G ⊆ A, ∃ Y ⊆ X, ∃ d : Edge → Label, ∃ Z : Finset Block,
      Z.card ≤ R.card * (B - 1) ∧
      (∀ x ∈ Y, edges x ⊆ G) ∧
      (∀ e ∈ G, ∀ c, eligible e c → ∃ x ∈ Y, e ∈ edges x ∧ tag x = c) ∧
      (∀ x ∈ Y, ∀ u ∈ faces x, B ≤ (Y.filter (fun y => u ∈ faces y)).card) ∧
      (∀ e ∈ A, e ∉ G → eligible e (d e)) ∧
      (∀ x ∈ X, (∀ e ∈ edges x, e ∉ G ∧ d e = tag x) → x ∈ Z) := by
  classical
  generalize ht : A.card + R.card = n
  induction n using Nat.strong_induction_on generalizing A R X with
  | h n ih =>
    by_cases low : ∃ u ∈ R, (X.filter (fun y => u ∈ faces y)).card < B
    · obtain ⟨u,hu,hsmall⟩ := low
      let D := X.filter (fun y => u ∈ faces y)
      have sub : X \ D ⊆ X := sdiff_subset
      have rr : ∀ x ∈ X \ D, faces x ⊆ R.erase u := by
        intro x hx v hv
        refine mem_erase.mpr ⟨?_,hr x (sub hx) hv⟩
        intro h
        subst v
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,hv⟩)
      have count := card_erase_add_one hu
      have less : A.card + (R.erase u).card < n := by omega
      obtain ⟨G,g,Y,y,d,Z,z,inside,cover,deg,lab,bad⟩ :=
        ih _ less A (R.erase u) (X \ D) (fun x hx => he x (sub hx))
          rr (fun x hx => hn x (sub hx)) rfl
      refine ⟨G,g,Y,fun _ hy => sub (y hy),d,Z ∪ D,?_,inside,cover,deg,lab,?_⟩
      · have hd : D.card < B := hsmall
        calc
          _ ≤ Z.card + D.card := card_union_le _ _
          _ ≤ (R.erase u).card * (B - 1) + (B - 1) := Nat.add_le_add z (by omega)
          _ = R.card * (B - 1) := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, count]
      · intro x hx hall
        by_cases h : x ∈ D
        · exact mem_union_right _ h
        · exact mem_union_left _ (bad x (mem_sdiff.mpr ⟨hx,h⟩) hall)
    by_cases missing : ∃ e ∈ A, ∃ c, eligible e c ∧
        ¬ ∃ x ∈ X, e ∈ edges x ∧ tag x = c
    · obtain ⟨e,ha,c,hc,miss⟩ := missing
      let D := X.filter (fun x => e ∉ edges x)
      have sub : D ⊆ X := filter_subset _ _
      have ee : ∀ x ∈ D, edges x ⊆ A.erase e := by
        intro x hx v hv
        refine mem_erase.mpr ⟨?_,he x (sub hx) hv⟩
        intro h
        subst v
        exact (mem_filter.mp hx).2 hv
      have count := card_erase_add_one ha
      have less : (A.erase e).card + R.card < n := by omega
      obtain ⟨G,g,Y,y,d,Z,z,inside,cover,deg,lab,bad⟩ :=
        ih _ less (A.erase e) R D ee (fun x hx => hr x (sub hx))
          (fun x hx => hn x (sub hx)) rfl
      refine ⟨G,fun _ hv => (mem_erase.mp (g hv)).2,Y,fun _ hy => sub (y hy),
        Function.update d e c,Z,z,inside,cover,deg,?_,?_⟩
      · intro v hv ng
        by_cases eq : v = e
        · subst v
          simpa using hc
        · rw [Function.update_of_ne eq]
          exact lab v (mem_erase.mpr ⟨eq,hv⟩) ng
      · intro x hx hall
        have ne : e ∉ edges x := by
          intro hit
          have eq := (hall e hit).2
          rw [Function.update_self] at eq
          exact miss ⟨x,hx,hit,eq.symm⟩
        apply bad x (mem_filter.mpr ⟨hx,ne⟩)
        intro v hv
        have heq : v ≠ e := fun h => ne (h ▸ hv)
        simpa [Function.update_of_ne heq] using hall v hv
    push Not at low missing
    obtain ⟨c⟩ := ‹Nonempty Label›
    refine ⟨A,Subset.rfl,X,Subset.rfl,fun _ => c,∅,by simp,he,missing,?_,?_,?_⟩
    · exact fun x hx u hu => low u (hr x hx hu)
    · exact fun _ h h' => False.elim (h' h)
    · intro x hx hall
      obtain ⟨e,hu⟩ := hn x hx
      exact False.elim ((hall e hu).1 (he x hx hu))

#print axioms prune
end Erdos564CliqueExchange
