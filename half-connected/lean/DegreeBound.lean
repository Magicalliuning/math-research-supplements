import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
For a fixed root, encode a connected spanning subgraph H and a second
arbitrary spanning subgraph K by a family of directed neighbourhoods.
Each non-root vertex needs a nonempty row. The lexicographic order on
(distance to the root in H, vertex) is recoverable from the output.
-/

open SimpleGraph
open scoped Classical

namespace OMA.S_half_connected_spanning_subgraphs

noncomputable def connectingCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard

def IsHalfConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 * connectingCount G = 2 ^ G.edgeSet.ncard

variable {n : ℕ} {G H K H' K' : SimpleGraph (Fin n)} {r i j : Fin n}

theorem all_count (G : SimpleGraph (Fin n)) :
    {K : SimpleGraph (Fin n) | K ≤ G}.ncard = 2 ^ G.edgeSet.ncard := by
  rw [← Set.ncard_powerset G.edgeSet]
  apply Set.ncard_congr (fun K _ => K.edgeSet)
  · exact fun _ h => edgeSet_mono h
  · exact fun _ _ _ _ h => edgeSet_injective h
  · intro S h
    have hs : S ⊆ G.edgeSet := h
    have he : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ext fun _ =>
        ⟨fun ha => ha.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hs ha)⟩⟩
    refine ⟨fromEdgeSet S, ?_, he⟩
    exact edgeSet_subset_edgeSet.mp (he.symm ▸ hs : (fromEdgeSet S).edgeSet ⊆ G.edgeSet)

private def earlier (H : SimpleGraph (Fin n)) (r i j : Fin n) : Prop :=
  H.dist j r < H.dist i r ∨ H.dist j r = H.dist i r ∧ j < i

private noncomputable def rows (r : Fin n) (H K : SimpleGraph (Fin n)) (i : Fin n) :
    Set (Fin n) :=
  {j | if earlier H r i j then H.Adj i j else K.Adj i j}

private lemma mem_rows (r : Fin n) (H K : SimpleGraph (Fin n)) (i j : Fin n) :
    j ∈ rows r H K i ↔ if earlier H r i j then H.Adj i j else K.Adj i j := Iff.rfl

private lemma step_down (hc : H.Connected) (hne : i ≠ r) :
    ∃ j, H.Adj i j ∧ H.dist j r < H.dist i r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist i r
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons a b c e p =>
    refine ⟨b, e, ?_⟩
    rw [← hp, Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le p)

private lemma down_mem (e : H.Adj i j) (d : H.dist j r < H.dist i r) :
    j ∈ rows r H K i := by
  rw [mem_rows, if_pos (show earlier H r i j from Or.inl d)]
  exact e

private lemma row_step (hc : H.Connected) (hm : j ∈ rows r H K i) :
    H.dist i r ≤ H.dist j r + 1 := by
  by_cases d : H.dist j r < H.dist i r
  · rw [mem_rows, if_pos (show earlier H r i j from Or.inl d)] at hm
    have e : H.dist i j = 1 := dist_eq_one_iff_adj.mpr hm
    have t : H.dist i r ≤ H.dist i j + H.dist j r := hc.dist_triangle
    omega
  · omega

private lemma dist_compare (hc : H.Connected) (hc' : H'.Connected)
    (h : rows r H K = rows r H' K') (i : Fin n) :
    H'.dist i r ≤ H.dist i r := by
  suffices ∀ b : ℕ, ∀ x, H.dist x r ≤ b → H'.dist x r ≤ H.dist x r by
    exact this _ i le_rfl
  intro b
  induction b with
  | zero =>
    intro x hx
    have hxr := hc.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
    subst x
    simp
  | succ b ih =>
    intro x hx
    by_cases hxr : x = r
    · subst x
      simp
    obtain ⟨y, e, d⟩ := step_down hc hxr
    have hm : y ∈ rows r H' K' x := by
      rw [← h]
      exact down_mem e d
    have h1 := ih y (by omega)
    have h2 := row_step hc' hm
    omega

private lemma rows_injective (hc : H.Connected) (hc' : H'.Connected)
    (h : rows r H K = rows r H' K') : H = H' ∧ K = K' := by
  have hd (x : Fin n) : H.dist x r = H'.dist x r :=
    le_antisymm (dist_compare hc' hc h.symm x) (dist_compare hc hc' h x)
  have same (a b : Fin n) : earlier H r a b ↔ earlier H' r a b := by
    unfold earlier
    rw [hd a, hd b]
  have test (a b : Fin n) :
      (if earlier H r a b then H.Adj a b else K.Adj a b) ↔
      (if earlier H r a b then H'.Adj a b else K'.Adj a b) := by
    have q : b ∈ rows r H K a ↔ b ∈ rows r H' K' a := by rw [h]
    rw [mem_rows, mem_rows, ← propext (same a b)] at q
    exact q
  have both (a b : Fin n) : (H.Adj a b ↔ H'.Adj a b) ∧ (K.Adj a b ↔ K'.Adj a b) := by
    by_cases hab : a = b
    · subst b
      simp
    have ht := test a b
    have hs := test b a
    by_cases q : earlier H r a b
    · have q' : ¬ earlier H r b a := by unfold earlier at *; omega
      rw [if_pos q, if_pos q] at ht
      rw [if_neg q', if_neg q'] at hs
      exact ⟨ht, (K.adj_comm a b).trans (hs.trans (K'.adj_comm b a))⟩
    · have q' : earlier H r b a := by unfold earlier at *; omega
      rw [if_neg q, if_neg q] at ht
      rw [if_pos q', if_pos q'] at hs
      exact ⟨(H.adj_comm a b).trans (hs.trans (H'.adj_comm b a)), ht⟩
  exact ⟨SimpleGraph.ext (funext fun a => funext fun b => propext (both a b).1),
    SimpleGraph.ext (funext fun a => funext fun b => propext (both a b).2)⟩

private def choices (G : SimpleGraph (Fin n)) (r i : Fin n) : Set (Set (Fin n)) :=
  if i = r then 𝒫 (G.neighborSet i) else 𝒫 (G.neighborSet i) \ {∅}

private lemma rows_allowed (r : Fin n) (hH : H ≤ G) (hc : H.Connected)
    (hK : K ≤ G) (i : Fin n) : rows r H K i ∈ choices G r i := by
  have hsub : rows r H K i ⊆ G.neighborSet i := by
    intro j hj
    rw [mem_rows] at hj
    split at hj
    · exact hH hj
    · exact hK hj
  unfold choices
  split
  · exact hsub
  · rename_i hne
    obtain ⟨j, e, d⟩ := step_down hc hne
    exact ⟨hsub, Set.nonempty_iff_ne_empty.mp ⟨j, down_mem e d⟩⟩

private lemma choices_card (G : SimpleGraph (Fin n)) (r i : Fin n) :
    (choices G r i).ncard =
      if i = r then 2 ^ (G.neighborSet i).ncard else 2 ^ (G.neighborSet i).ncard - 1 := by
  unfold choices
  split
  · exact Set.ncard_powerset _
  · rw [Set.ncard_sdiff_singleton_of_mem
      (show (∅ : Set (Fin n)) ∈ 𝒫 (G.neighborSet i) from Set.empty_subset _),
      Set.ncard_powerset]

theorem row_bound (G : SimpleGraph (Fin n)) (r : Fin n) :
    connectingCount G * 2 ^ G.edgeSet.ncard ≤
      ∏ i, if i = r then 2 ^ (G.neighborSet i).ncard else 2 ^ (G.neighborSet i).ncard - 1 := by
  let S := {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected} ×ˢ
    {K : SimpleGraph (Fin n) | K ≤ G}
  let f : S → ((i : Fin n) → choices G r i) := fun p i =>
    ⟨rows r p.val.1 p.val.2 i, rows_allowed r p.property.1.1 p.property.1.2 p.property.2 i⟩
  have hinj : Function.Injective f := by
    intro p q he
    have h : rows r p.val.1 p.val.2 = rows r q.val.1 q.val.2 :=
      funext fun i => congrArg Subtype.val (congrFun he i)
    have hb := rows_injective p.property.1.2 q.property.1.2 h
    exact Subtype.ext (Prod.ext hb.1 hb.2)
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Nat.card_pi] at h
  unfold S at h
  rw [Set.ncard_prod, all_count] at h
  simp_rw [Nat.card_coe_set_eq, choices_card] at h
  exact h

theorem total_rows (G : SimpleGraph (Fin n)) :
    (∏ i, (2 : ℕ) ^ (G.neighborSet i).ncard) =
      2 ^ G.edgeSet.ncard * 2 ^ G.edgeSet.ncard := by
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at hs
  have hd : (∑ i, (G.neighborSet i).ncard) = 2 * G.edgeSet.ncard := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  rw [Finset.prod_pow_eq_pow_sum, hd, two_mul, pow_add]

theorem half_product (hg : IsHalfConnected G) (r : Fin n) :
    (∏ i, (2 : ℕ) ^ (G.neighborSet i).ncard) ≤
      2 * ∏ i, if i = r then 2 ^ (G.neighborSet i).ncard else
        2 ^ (G.neighborSet i).ncard - 1 := by
  calc
    _ = 2 ^ G.edgeSet.ncard * 2 ^ G.edgeSet.ncard := total_rows G
    _ = 2 * (connectingCount G * 2 ^ G.edgeSet.ncard) := by
      rw [← mul_assoc, show 2 * connectingCount G = _ from hg]
    _ ≤ _ := Nat.mul_le_mul_left _ (row_bound G r)

#print axioms all_count
#print axioms row_bound
#print axioms half_product

end OMA.S_half_connected_spanning_subgraphs
