import MaskSum

/-!
A compact checker for rooted integer tables. The execution path uses only
lists, comparisons and natural numbers. Both the edge-count table and
the component-count table are checked against the actual graph.
-/

open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Masks

variable {n : ℕ} {r : Fin n} {L : List (Fin n × Fin n)} {w : Fin n → ℕ}
variable {V : List (Fin n)} {e f : ℕ → ℕ}

def raw (pairs : List (ℕ × ℕ)) (u : List ℕ) : ℕ :=
  (pairs.filter fun x => u.contains x.1 && u.contains x.2).length

def pairsOf (w : Fin n → ℕ) (L : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  L.map (fun x => (w x.1, w x.2))

theorem raw_spec (hn : L.Nodup) (hd : ∀ x ∈ L, x.1 < x.2)
    (hw : Function.Injective w) (u : List (Fin n)) :
    raw (pairsOf w L) (u.map w) = (edgeList L.toFinset u.toFinset).card := by
  let q := fun x : Fin n × Fin n =>
    (u.map w).contains (w x.1) && (u.map w).contains (w x.2)
  have he : (L.toFinset.filter fun x =>
      x.1 ≠ x.2 ∧ x.1 ∈ u.toFinset ∧ x.2 ∈ u.toFinset) = (L.filter q).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, q, Bool.and_eq_true,
      List.contains_iff_mem, List.mem_map_of_injective hw]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hd _ h.1).ne, h.2⟩⟩
  have hi : Set.InjOn (fun x : Fin n × Fin n => s(x.1,x.2)) ↑(L.filter q).toFinset := by
    intro x hx y hy h
    have ax := hd x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have ay := hd y (List.mem_filter.mp (List.mem_toFinset.mp hy)).1
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · rw [h₁, h₂] at ax
      exact False.elim (lt_asymm ax ay)
  unfold edgeList raw pairsOf
  rw [he, Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup (hn.filter q),
    List.filter_map, List.length_map]
  rfl

def test (pairs : List (ℕ × ℕ)) (root : ℕ) (e f : ℕ → ℕ) (u : List ℕ) : Bool :=
  (e u.sum == raw pairs u) &&
  (e (root + u.sum) == raw pairs (root :: u)) &&
  row root e f u

def verify (L : List (Fin n × Fin n)) (r : Fin n) (V : List (Fin n))
    (w : Fin n → ℕ) (e f : ℕ → ℕ) : Bool :=
  visit (test (pairsOf w L) (w r) e f) (V.map w) []

private theorem recover (hn : L.Nodup) (hd : ∀ x ∈ L, x.1 < x.2)
    (hw : Function.Injective w) (hv : V.toFinset = univ.erase r)
    (h : verify L r V w e f = true) (S : Finset (Fin n)) (hr : r ∉ S) :
    e (code w S) = (edgeList L.toFinset S).card ∧
    e (code w (insert r S)) = (edgeList L.toFinset (insert r S)).card ∧
    2 ^ e (code w (insert r S)) =
      ∑ T ∈ subs (insert r S) r,
        f (code w T) * 2 ^ e (code w (insert r S \ T)) := by
  have hs : S ⊆ V.toFinset := by
    rw [hv]
    intro i hi
    exact mem_erase.mpr ⟨fun h => hr (h ▸ hi), mem_univ _⟩
  obtain ⟨u, hu, he, ht⟩ := visit_spec w _ _ [] h hs
  subst S
  rw [List.append_nil, test, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht
  refine ⟨?_, ?_, row_spec w e f u hu hr ht.2⟩
  · rw [code, List.sum_toFinset _ hu]
    exact ht.1.1.trans (raw_spec hn hd hw u)
  · rw [code_insert w hr, code, List.sum_toFinset _ hu, ht.1.2]
    simpa only [List.map_cons, List.toFinset_cons] using raw_spec hn hd hw (r :: u)

theorem counts (hn : L.Nodup) (hd : ∀ x ∈ L, x.1 < x.2)
    (hw : Function.Injective w) (hv : V.toFinset = univ.erase r)
    (h : verify L r V w e f = true) :
    connectingCount (listed L.toFinset) = f (code w univ) ∧
    (listed L.toFinset).edgeSet.ncard = e (code w univ) := by
  have he : ∀ S, e (code w S) = (inside (listed L.toFinset) S).edgeSet.ncard := by
    intro S
    rw [← edgeList_correct]
    by_cases hr : r ∈ S
    · have a := (recover hn hd hw hv h (S.erase r) (notMem_erase _ _)).2.1
      rwa [Finset.insert_erase hr] at a
    · exact (recover hn hd hw hv h S hr).1
  have h0 := he ∅
  rw [show code w ∅ = 0 by simp [code], inside_empty, edgeSet_bot, Set.ncard_empty] at h0
  have hc : check r (fun S => e (code w S)) (fun S => f (code w S)) := by
    apply check_of_rows w e f h0
    intro S hr
    have a := (recover hn hd hw hv h (S.erase r) (notMem_erase _ _)).2.2
    rwa [Finset.insert_erase hr] at a
  have hh := valid he hc univ (mem_univ _)
  have hl := he univ
  rw [inside_full] at hl
  rw [count_full] at hh
  exact ⟨hh.symm, hl.symm⟩

theorem sound (hn : L.Nodup) (hd : ∀ x ∈ L, x.1 < x.2)
    (hw : Function.Injective w) (hv : V.toFinset = univ.erase r)
    (hnv : V.Nodup) (h : verify L r V w e f = true)
    (hz : 2 * f (w r + (V.map w).sum) = 2 ^ e (w r + (V.map w).sum)) :
    IsHalfConnected (listed L.toFinset) := by
  obtain ⟨hc, he⟩ := counts hn hd hw hv h
  have ht : code w univ = w r + (V.map w).sum := by
    rw [← List.sum_toFinset w hnv, hv]
    exact (Finset.add_sum_erase univ w (mem_univ r)).symm
  unfold IsHalfConnected
  rw [hc, he, ht, hz]

#print axioms raw_spec
#print axioms counts
#print axioms sound

end OMA.S_half_connected_spanning_subgraphs.RootDP.Masks
