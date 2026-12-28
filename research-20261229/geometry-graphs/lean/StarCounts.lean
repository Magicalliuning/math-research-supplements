import StarVertex

/-! Count stars on top of the bit cube for the original graph. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {G : Graph n} {A B : Finset (Fin n)} {X F : Edges n}

lemma old_edges (hx : X ⊆ G.edgeSet.toFinset) :
    g X ≤ G ∧ (g X).edgeSet.toFinset = X := by
  have hs : (X : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    rw [← Set.coe_toFinset G.edgeSet, Finset.coe_subset]
    exact hx
  have he : (g X).edgeSet = ↑X := by
    rw [g,edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (hs h)⟩⟩
  exact ⟨edgeSet_subset_edgeSet.mp (he.symm ▸ hs),coe_injective (by rw [Set.coe_toFinset,he])⟩

lemma pair_count (G : Graph n) (A : Finset (Fin n)) (P : Graph (n+1) → Prop) :
    ((G.edgeSet.toFinset.powerset ×ˢ A.powerset).filter
      (fun z => P (addVertex (g z.1) z.2))).card =
      {H | H ≤ addVertex G A ∧ P H}.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun z _ => addVertex (g z.1) z.2) ?_ ?_ ?_
  · rintro ⟨X,B⟩ hz
    obtain ⟨hm,hp⟩ := mem_filter.mp hz
    obtain ⟨hx,hb⟩ := mem_product.mp hm
    exact ⟨star_le.mpr ⟨(old_edges (mem_powerset.mp hx)).1,mem_powerset.mp hb⟩,hp⟩
  · rintro ⟨X,B⟩ ⟨Y,C⟩ hx hy he
    have h₁ := (old_edges (mem_powerset.mp (mem_product.mp (mem_filter.mp hx).1).1)).2
    have h₂ := (old_edges (mem_powerset.mp (mem_product.mp (mem_filter.mp hy).1).1)).2
    obtain ⟨hh,hb⟩ := star_inj.mp he
    exact Prod.ext (h₁.symm.trans ((congrArg (fun H : Graph n => H.edgeSet.toFinset) hh).trans h₂)) hb
  · intro H hh
    obtain ⟨K,B,rfl⟩ := star_surj H
    obtain ⟨hk,hb⟩ := star_le.mp hh.1
    have he : addVertex (g K.edgeSet.toFinset) B = addVertex K B := by simp [g]
    refine ⟨(K.edgeSet.toFinset,B),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
      (Set.toFinset_subset_toFinset.mpr (edgeSet_mono hk)),mem_powerset.mpr hb⟩,?_⟩,he⟩
    exact he.symm ▸ hh.2

lemma star_space (G : Graph n) (A : Finset (Fin n)) :
    (2:ℕ)^(addVertex G A).edgeSet.ncard = 2^G.edgeSet.ncard * 2^A.card := by
  have h := pair_count G A (fun _ => True)
  simp only [and_true,all_count] at h
  simpa [Set.ncard_eq_toFinset_card'] using h.symm

def options (A : Finset (Fin n)) (X : Edges n) :=
  A.powerset.filter (serves (g X))

theorem star_count (G : Graph n) (A : Finset (Fin n)) :
    (connectingCount (addVertex G A):ℝ) =
      ∑ X ∈ G.edgeSet.toFinset.powerset, ((options A X).card:ℝ) := by
  rw [connectingCount,← pair_count G A (fun H => H.Connected)]
  have he : ∀ X : Edges n, ∀ B : Finset (Fin n), (addVertex (g X) B).Connected ↔
      serves (g X) B := fun _ _ => star_connected
  simp_rw [he]
  rw [← sum_boole,sum_product]
  exact sum_congr rfl fun X _ => sum_boole (serves (g X)) _

lemma options_live (hc : success X) (s : Fin n) :
    ((options A X).card:ℝ) = 2^A.card-1 := by
  have he : options A X = A.powerset.erase ∅ := by
    ext B
    simp only [options,mem_filter,mem_erase]
    unfold success at hc
    constructor
    · rintro ⟨hb,h⟩
      obtain ⟨w,hw,_⟩ := h s
      exact ⟨nonempty_iff_ne_empty.mp ⟨w,hw⟩,hb⟩
    rintro ⟨hn,hb⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hn
    exact ⟨hb,fun i => ⟨j,hj,hc j i⟩⟩
  rw [he,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,
    Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

def rescue (A : Finset (Fin n)) (X : Edges n) : ℝ :=
  if success X then 0 else (options A X).card

theorem star_iff (h : IsHalfConnected G) (s : Fin n) (A : Finset (Fin n)) :
    IsHalfConnected (addVertex G A) ↔
      (∑ X ∈ G.edgeSet.toFinset.powerset, rescue A X) = cnt G.edgeSet.toFinset ∅ success := by
  have he : (connectingCount (addVertex G A):ℝ) =
      (∑ X ∈ G.edgeSet.toFinset.powerset, rescue A X) +
      (2^A.card-1)*cnt G.edgeSet.toFinset ∅ success := by
    rw [star_count,sum_cells,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro X _
    rw [empty_union,rescue]
    split
    · rename_i hc
      rw [zero_add,mul_one,options_live hc s]
    ring
  rw [IsHalfConnected,star_space,← h]
  have hh : 2*connectingCount (addVertex G A) = 2*connectingCount G * 2^A.card ↔
      (2:ℝ)*connectingCount (addVertex G A) = 2*connectingCount G * 2^A.card := by norm_cast
  rw [hh,he,success_count]
  constructor <;> intro hh' <;> linarith only [hh']

#print axioms pair_count
#print axioms star_count
#print axioms star_iff
end OMA.S_half_connected_spanning_subgraphs.CutFlower
