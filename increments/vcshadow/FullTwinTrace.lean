import LayerTraces

/-!
# The support forced by a full exchange layer at the size ceiling

Equality on the two-point projection propagates to the support Q
of the exchange layer. Its traces of the shadow then exhaust exactly
the two layers counted by the avoidance lemma.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k m : ℕ} {Q A : Finset α} {x y : α}

def restOf (x y : α) [Fintype α] := ((univ : Finset α).erase x).erase y

variable [Fintype α]

structure TopExchange (k m : ℕ) (F : Finset (Finset α)) (x y : α) (Q : Finset α) : Prop where
  positive : 1 ≤ k
  room : k+2 ≤ m
  ac : IsAC F
  vc : F.vcDim ≤ k+1
  minimum : ∀ A ∈ F, m ≤ A.card
  maximum : ∀ A ∈ F, (restOf x y ∩ A).card ≤ m
  equal : (cut x y F).card = (cut x y (shadow (k+1) F)).card
  size : Q.card = m+k
  full : Q.powersetCard m ⊆ twins x y F

theorem TopExchange.away (h : TopExchange k m F x y Q) : Q ⊆ restOf x y := by
  intro i hi
  have hm := h.room
  have hq := h.size
  obtain ⟨U,hiu,hu,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    (show ({i} : Finset α).card ≤ m by rw [card_singleton];omega) (by omega)
  obtain ⟨hx,hy,_,_⟩ := twins_lift h.ac (h.full (mem_powersetCard.mpr ⟨hu,hc⟩))
  have hh := singleton_subset_iff.mp hiu
  exact mem_erase.mpr ⟨fun e => hy (e ▸ hh),mem_erase.mpr ⟨fun e => hx (e ▸ hh),mem_univ _⟩⟩

theorem TopExchange.no_x (h : TopExchange k m F x y Q) : x ∉ Q :=
  fun hh => notMem_erase _ _ (mem_erase.mp (h.away hh)).2

theorem TopExchange.no_y (h : TopExchange k m F x y Q) : y ∉ Q :=
  fun hh => notMem_erase _ _ (h.away hh)

theorem TopExchange.all_m (h : TopExchange k m F x y Q) :
    Q.powersetCard m ⊆ traces Q F := by
  intro U hu
  obtain ⟨_,_,hf,_⟩ := twins_lift h.ac (h.full hu)
  exact mem_image.mpr ⟨_,hf,(inter_insert_of_notMem h.no_x).trans
    (inter_eq_right.mpr (mem_powersetCard.mp hu).1)⟩

theorem TopExchange.lift (h : TopExchange k m F x y Q) {S : Finset α}
    (hs : S ⊆ Q) (hc : S.card ≤ m) :
    ∃ U, S ⊆ U ∧ U.card = m ∧ insert x U ∈ F ∧ insert y U ∈ F := by
  obtain ⟨U,hsu,hu,he⟩ := exists_subsuperset_card_eq hs hc
    (show m ≤ Q.card by rw [h.size];omega)
  obtain ⟨_,_,hx,hy⟩ := twins_lift h.ac (h.full (mem_powersetCard.mpr ⟨hu,he⟩))
  exact ⟨U,hsu,he,hx,hy⟩

theorem TopExchange.shadow_traces (h : TopExchange k m F x y Q) :
    Q.powersetCard k ∪ Q.powersetCard (k+1) = traces Q (shadow (k+1) F) := by
  have hm := h.room
  have hle : (traces Q (shadow (k+1) F)).card ≤ (traces Q F).card := by
    have h0 := h.equal
    rw [cut_as_trace,cut_as_trace] at h0
    change (traces (restOf x y) F).card =
      (traces (restOf x y) (shadow (k+1) F)).card at h0
    have h1 := fitted_deficit (show k+1 ≤ m by omega) h.vc h.maximum h.minimum h.away
    omega
  have hmax (A : Finset α) (ha : A ∈ F) : (Q ∩ A).card ≤ m :=
    (card_le_card (inter_subset_inter h.away Subset.rfl)).trans (h.maximum A ha)
  refine eq_of_subset_of_card_le ?_ (hle.trans (two_layer_trace_bound h.size hm h.vc h.all_m hmax))
  intro S hs
  rcases mem_union.mp hs with he | he
  · obtain ⟨hsq,hc⟩ := mem_powersetCard.mp he
    obtain ⟨U,hsu,_,hu,_⟩ := h.lift hsq (by omega)
    have hxs : x ∉ S := fun hh => h.no_x (hsq hh)
    exact mem_image.mpr ⟨insert x S,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hxs,hc],_,hu,insert_subset_insert _ hsu⟩,
      (inter_insert_of_notMem h.no_x).trans (inter_eq_right.mpr hsq)⟩
  obtain ⟨hsq,hc⟩ := mem_powersetCard.mp he
  obtain ⟨U,hsu,_,hu,_⟩ := h.lift hsq (by omega)
  exact mem_image.mpr ⟨S,mem_shadow.mpr ⟨hc,_,hu,hsu.trans (subset_insert _ _)⟩,
    inter_eq_right.mpr hsq⟩

theorem TopExchange.outside (h : TopExchange k m F x y Q) (ha : A ∈ F) :
    (A \ Q).card ≤ 1 := by
  by_contra! hn
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show 2 ≤ (A \ Q).card from hn)
  have hm := h.room
  have hk := h.positive
  obtain ⟨T,hbt,hta,ht⟩ := exists_subsuperset_card_eq (hb.trans sdiff_subset)
    (show B.card ≤ k+1 by omega) (by have := h.minimum A ha;omega)
  have hh : Q ∩ T ∈ traces Q (shadow (k+1) F) :=
    mem_image.mpr ⟨T,mem_shadow.mpr ⟨ht,A,ha,hta⟩,rfl⟩
  rw [← h.shadow_traces] at hh
  have hlow : k ≤ (Q ∩ T).card := by
    rcases mem_union.mp hh with hs | hs <;> have := (mem_powersetCard.mp hs).2 <;> omega
  have hsub : B ⊆ T \ Q := subset_sdiff.mpr ⟨hbt,(subset_sdiff.mp hb).2⟩
  have hcard := card_le_card hsub
  have hsum := card_sdiff_add_card_inter T Q
  rw [inter_comm T Q] at hsum
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TopExchange.shadow_traces
#print axioms VCShadow.FieldProof.TopExchange.outside
