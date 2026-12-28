import Mathlib.Tactic

/- Local certificates for the rooted-packing argument.
No graph theorem or conjecture is assumed here. -/
namespace RootedPacking
open Finset

section Routes
variable {P R : Type*}

/-- If an outside row is touched, strictly descending choices cannot
delete its last contact. The relation 'lost' is defined only on contacts. -/
theorem survive (A : Finset P) (hit lost : P → R → Prop) (dist : P → ℕ)
    (r : R) (ha : ∃ x ∈ A, hit x r)
    (step : ∀ x ∈ A, hit x r → lost x r → ∃ y ∈ A, hit y r ∧ dist y < dist x) :
    ∃ x ∈ A, hit x r ∧ ¬lost x r := by
  classical
  obtain ⟨x, hx, hx'⟩ := ha
  have hn : (A.filter (fun y => hit y r)).Nonempty :=
    ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image _ dist hn
  obtain ⟨hzA, hzr⟩ := mem_filter.mp hz
  refine ⟨z, hzA, hzr, ?_⟩
  intro h
  obtain ⟨y, hy, hyt, hlt⟩ := step z hzA hzr h
  exact (not_lt.mpr (hmin y (mem_filter.mpr ⟨hy, hyt⟩))) hlt

/-- Thin contacts at the outside of a predecessor-closed set are impossible. -/
theorem no_entry (A : Set P) (arc : P → P → Prop) (thin : P → R → Prop)
    (hit : P → R → Prop)
    (makeArc : ∀ u v r, u ≠ v → thin u r → hit v r → arc u v)
    (closed : ∀ u v, arc u v → v ∈ A → u ∈ A)
    {x y : P} {r : R} (hx : x ∉ A) (hy : y ∈ A) (hr : hit y r) :
    ¬thin x r := by
  intro h
  have hne : x ≠ y := fun hxy => hx (hxy ▸ hy)
  exact hx (closed x y (makeArc x y r hne h hr) hy)
end Routes

section Counts
variable {E P : Type*}

/-- Each dirty retained edge has a witness using some omitted edge.
Each omitted edge has only one outside row and that row has only
one retained contact if it serves as a witness. -/
theorem dirty_bound (dirty drop : Finset E) (charge : E → E)
    (mem : ∀ e ∈ dirty, charge e ∈ drop)
    (unique : ∀ e ∈ dirty, ∀ f ∈ dirty, charge e = charge f → e = f) :
    dirty.card ≤ drop.card := by
  classical
  exact card_le_card_of_injOn charge mem unique

/-- The actual pigeonhole step with an arbitrary owner map. -/
theorem two_exits (kept dirty exits : Finset E) (owners : Finset P)
    (owner : E → P)
    (size : kept.card = 2 * owners.card + 1)
    (budget : dirty.card + 1 ≤ owners.card)
    (mem : ∀ e ∈ kept, owner e ∈ owners)
    (single : ∀ e ∈ kept, e ∉ dirty → e ∉ exits →
              ∀ f ∈ kept, f ∉ dirty → f ∉ exits → owner e = owner f → e = f) :
    2 ≤ exits.card := by
  classical
  let B := kept \ (dirty ∪ exits)
  have hin : ∀ e ∈ B, owner e ∈ owners :=
    fun e he => mem e (mem_sdiff.mp he).1
  have hsingle : Set.InjOn owner ↑B := by
    intro e he f hf hef
    obtain ⟨ek, eout⟩ := mem_sdiff.mp he
    obtain ⟨fk, fout⟩ := mem_sdiff.mp hf
    exact single e ek (fun h => eout (mem_union_left _ h))
      (fun h => eout (mem_union_right _ h)) f fk
      (fun h => fout (mem_union_left _ h))
      (fun h => fout (mem_union_right _ h)) hef
  have h₁ : B.card ≤ owners.card := card_le_card_of_injOn owner hin hsingle
  have h₂ : kept ⊆ B ∪ (dirty ∪ exits) := by
    intro e he
    by_cases h : e ∈ dirty ∪ exits
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
  have h₃ := card_le_card h₂
  have h₄ := card_union_le B (dirty ∪ exits)
  have h₅ := card_union_le dirty exits
  omega

/-- Replacing two edges by one. The sole remaining two-hit obligation
is explicitly required in the first alternative. -/
theorem replace_two [DecidableEq E] (C : Finset E) (a b x : E) (ne : a ≠ b)
    (ha : a ∈ C) (hb : b ∈ C)
    (rows : Set (Finset E))
    (covers : ∀ r ∈ rows, (∃ y ∈ C, y ∈ r ∧ y ≠ a ∧ y ≠ b) ∨ x ∈ r) :
    ∃ D : Finset E, D.card < C.card ∧ ∀ r ∈ rows, ∃ y ∈ D, y ∈ r := by
  refine ⟨insert x ((C.erase a).erase b), ?_, ?_⟩
  · have h₁ := card_erase_of_mem ha
    have h₂ := card_erase_of_mem (show b ∈ C.erase a from mem_erase.mpr ⟨ne.symm,hb⟩)
    have h₃ := card_insert_le x ((C.erase a).erase b)
    have h₄ := card_pos.mpr (show (C.erase a).Nonempty from
      ⟨b, mem_erase.mpr ⟨ne.symm,hb⟩⟩)
    omega
  · intro r hr
    rcases covers r hr with ⟨y, hy, hyr, hya, hyb⟩ | hx
    · exact ⟨y, mem_insert_of_mem (mem_erase.mpr ⟨hyb, mem_erase.mpr ⟨hya,hy⟩⟩), hyr⟩
    · exact ⟨x, mem_insert_self _ _, hx⟩
end Counts

theorem residual (k q n t : ℕ) (app : q + n ≤ k) (sub : t ≤ 2*n)
    (lift : 2*k+1 ≤ t + (2*q+1)) :
    q+n = k ∧ t = 2*n := by omega

theorem cyclic_reduction (k q n t : ℕ) (app : q+n ≤ k) (sub : t ≤ 2*n)
    (lift : 2*k+1 ≤ t + 2*q) : False := by omega

theorem side_counts (x y h : ℕ) (tree : h+x+y = 3*x+1) :
    h+y = 2*x+1 := by omega

theorem even_path (t : ℕ) (ht : 0 < t) :
    t + (t - 1) + 1 = 2*t := by omega

theorem distinct_ports (n p : ℕ) (tree : 0 < n) (inc : p + 2*(n-1) = 3*n) :
    p = n + 2 := by omega

end RootedPacking
#print axioms RootedPacking.survive
#print axioms RootedPacking.no_entry
#print axioms RootedPacking.dirty_bound
#print axioms RootedPacking.two_exits
#print axioms RootedPacking.replace_two
#print axioms RootedPacking.residual
#print axioms RootedPacking.cyclic_reduction
#print axioms RootedPacking.side_counts
#print axioms RootedPacking.even_path
#print axioms RootedPacking.distinct_ports
