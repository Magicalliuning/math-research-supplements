import MarkedBonds

/-! Fix every bit outside a separator. If any connected completion is
possible, at least one two-block terminal split is possible. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {X D F : Edges n} {u v : Fin n}

lemma cnt_zero_fibre (h : ¬success (X ∪ D)) : cnt D X success = 0 :=
  cnt_zero fun _ hy hc => h (Connected.mono (grow (union_subset_union Subset.rfl hy)) hc)

lemma one_split (h : ¬(g X).Reachable u v) (hc : success (X ∪ D)) :
    1 ≤ cnt D X (sep u v) := by
  obtain ⟨Y,hx,hy,hs⟩ := extend_sep hc subset_union_left h
  have he : X ∪ (Y ∩ D) = Y := by
    ext e
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim (fun hx' => hx hx') And.left,
      fun h' => (mem_union.mp (hy h')).imp_right (fun hd => ⟨h',hd⟩)⟩
  have hm : Y ∩ D ∈ cells D X (sep u v) :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,he.symm ▸ hs⟩
  have hp : 1 ≤ (cells D X (sep u v)).card := card_pos.mpr ⟨_,hm⟩
  unfold cnt
  exact_mod_cast hp

lemma fibre_cap (D : Edges n) (h : ¬(g X).Reachable u v) :
    cells D X success ⊆ D.powerset.erase ∅ := by
  intro Y hy
  obtain ⟨hm,hc⟩ := mem_filter.mp hy
  refine mem_erase.mpr ⟨?_,hm⟩
  intro he
  rw [he,union_empty] at hc
  unfold success at hc
  exact h (hc u v)

lemma open_count (D : Edges n) :
    ((D.powerset.erase ∅).card:ℝ) = 2^D.card-1 := by
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,
    Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

lemma ratio_fibre (D : Edges n) (h : ¬(g X).Reachable u v) :
    cnt D X success ≤ (2^D.card-1)*cnt D X (sep u v) := by
  rw [← open_count]
  by_cases hc : success (X ∪ D)
  · exact le_trans (Nat.cast_le.mpr (card_le_card (fibre_cap D h)))
      (le_mul_of_one_le_right (by positivity) (one_split h hc))
  rw [cnt_zero_fibre hc]
  unfold cnt
  positivity

lemma ratio_fibre_lt (h : ¬(g X).Reachable u v) (hc : success (X ∪ D)) {Y : Edges n}
    (hy : Y ⊆ D) (hp : Y.Nonempty) (hn : ¬success (X ∪ Y)) :
    cnt D X success < (2^D.card-1)*cnt D X (sep u v) := by
  have hh : cells D X success ⊂ D.powerset.erase ∅ := by
    apply (ssubset_iff_of_subset (fibre_cap D h)).mpr
    exact ⟨Y,mem_erase.mpr ⟨nonempty_iff_ne_empty.mp hp,mem_powerset.mpr hy⟩,
      fun he => hn (mem_filter.mp he).2⟩
  rw [← open_count]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (card_lt_card hh))
    (le_mul_of_one_le_right (by positivity) (one_split h hc))

lemma split_D (hd : D ⊆ F) (P : Edges n → Prop) :
    cnt F ∅ P = ∑ X ∈ (F \ D).powerset, cnt D X P := by
  rw [by_block (show F \ D ⊆ F from sdiff_subset)]
  have he : F \ (F \ D) = D := by
    ext e
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
      fun he => ⟨hd he,fun h => h.2 he⟩⟩
  simp only [empty_union,he]

theorem separator_ratio (hd : D ⊆ F) (h : ¬(g (F \ D)).Reachable u v) :
    cnt F ∅ success ≤ (2^D.card-1)*cnt F ∅ (sep u v) := by
  rw [split_D hd,split_D hd (sep u v),mul_sum]
  exact sum_le_sum fun _ hx =>
    ratio_fibre D (fun r => h (r.mono (grow (mem_powerset.mp hx))))

#print axioms separator_ratio
end OMA.S_half_connected_spanning_subgraphs.CutFlower
