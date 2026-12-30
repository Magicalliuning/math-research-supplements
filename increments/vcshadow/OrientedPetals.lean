import SlackPetals

/-!
# Private positive coordinates from a sparse system of forbidden pairs
With a bounded number of missing neighbors, negative leaves must be
charged to the few unused indices. This selects an actual sunflower.
-/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {f : Finset α → α} {R Q A B : Finset α} {t s : ℕ} {N : α → Finset α}

/-- Every point used by F is forbidden with some other point of Q.
N j lists the points that can be charged to j. -/
structure Barriers (F : Finset (Finset α)) (Q : Finset α) (N : α → Finset α) (t : ℕ) :
    Prop where
  cap : ∀ j ∈ Q, (N j).card ≤ t
  forbid : ∀ A ∈ F, ∀ i ∈ A, ∃ j ∈ Q, i ∈ N j ∧ ∀ B ∈ F, i ∈ B → j ∉ B

def positives (F : Finset (Finset α)) (R : Finset α) (f : Finset α → α) :=
  (Leaves F R f).filter fun A => f A ∉ R

theorem Assignment.negative (h : Assignment F R Q f) (hn : Barriers F Q N t)
    (ha : A ∈ Leaves F R f) (hi : f A ∈ R) :
    f A ∈ (Unused F R Q f).biUnion N := by
  obtain ⟨j,hjq,hij,hh⟩ := hn.forbid R h.root (f A) hi
  have hj := hh R h.root hi
  refine mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hjq,?_⟩,hij⟩
  intro hm
  obtain ⟨C,hc,he⟩ := mem_image.mp hm
  have hC := (mem_erase.mp hc).2
  have hjc : j ∈ C := by
    by_contra h'
    have howner := h.owns C hc
    rw [he] at howner
    exact (mem_col.mp howner).2 (iff_of_false h' hj)
  have hiC : f A ∉ C := fun h' => hh C hC h' hjc
  have hcA : C ∈ col F R (f A) := mem_col.mpr ⟨hC,fun e => hiC (e.mpr hi)⟩
  have hca := mem_singleton.mp (show C ∈ ({A} : Finset (Finset α)) from
    (mem_filter.mp ha).2 ▸ hcA)
  exact hj ((he.symm.trans (congrArg f hca)) ▸ hi)

theorem Assignment.positives_many (h : Assignment F R Q f) (hn : Barriers F Q N t)
    (hs : Q.card ≤ F.card+s) :
    F.card ≤ (positives F R f).card + (t+1)*(s+1)+1 := by
  let L := Leaves F R f
  let P := positives F R f
  let U := Unused F R Q f
  have him : (F.erase R).image f ⊆ Q := by
    intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact h.index _ ha
  have h1 : U.card + ((F.erase R).image f).card = Q.card :=
    card_sdiff_add_card_eq_card him
  rw [card_image_of_injOn h.inj] at h1
  have h2 := card_erase_add_one h.root
  have h3 : U.card ≤ s+1 := by omega
  have h4 : F.card ≤ L.card + s + 2 := by
    have := h.many_leaves
    unfold L
    omega
  have hsub : L \ P ⊆ F.erase R := sdiff_subset.trans (filter_subset _ _)
  have h5 : (L \ P).card ≤ (U.biUnion N).card := by
    refine card_le_card_of_injOn f ?_ (h.inj.mono (show (↑(L \ P) : Set (Finset α)) ⊆
      (↑(F.erase R) : Set (Finset α)) from fun _ ha => hsub ha))
    intro A ha
    obtain ⟨hal,hap⟩ := mem_sdiff.mp ha
    exact h.negative hn hal (by_contradiction fun hh => hap (mem_filter.mpr ⟨hal,hh⟩))
  have h6 : (U.biUnion N).card ≤ t*(s+1) := by
    have hle : (U.biUnion N).card ≤ ∑ _j ∈ U, t :=
      card_biUnion_le.trans (sum_le_sum fun j hj => hn.cap j (mem_sdiff.mp hj).1)
    rw [sum_const,smul_eq_mul,mul_comm] at hle
    exact hle.trans (Nat.mul_le_mul_left _ h3)
  have h7 : (L \ P).card + P.card = L.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change F.card ≤ P.card + (t+1)*(s+1)+1
  rw [Nat.add_mul,one_mul]
  omega

theorem Assignment.root_bound (h : Assignment F R Q f) (hn : Barriers F Q N t)
    (hs : Q.card ≤ F.card+s) : R.card ≤ (t+2)*(s+1) := by
  have hp : positives F R f ⊆ F.erase R := (filter_subset _ _).trans (filter_subset _ _)
  have hdis : Disjoint R ((positives F R f).image f) := by
    refine disjoint_left.mpr ?_
    intro i hi hh
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hh
    exact (mem_filter.mp ha).2 hi
  have hsub : R ∪ (positives F R f).image f ⊆ Q := by
    refine union_subset (h.supp _ h.root) ?_
    intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact h.index A (hp ha)
  have hcnt := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injOn (h.inj.mono
    (show (↑(positives F R f) : Set (Finset α)) ⊆ (↑(F.erase R) : Set (Finset α)) from
      fun _ ha => hp ha))] at hcnt
  have hh := h.positives_many hn hs
  rw [show t+2 = (t+1)+1 by omega,Nat.add_mul,one_mul]
  omega

theorem Assignment.positive_star (h : Assignment F R Q f)
    {G : Finset (Finset α)} (hG : G.Nonempty) (hs : G ⊆ positives F R f)
    (he : ∀ A ∈ G, ∀ B ∈ G, A ∩ leftover F R Q f = B ∩ leftover F R Q f) :
    ∃ S, IsStar G S := by
  obtain ⟨A,ha⟩ := hG
  have point (B : Finset α) (hb : B ∈ G) : f B ∈ B := by
    obtain ⟨hB,hbr⟩ := mem_filter.mp (hs hb)
    exact by_contradiction fun h' => (mem_col.mp (h.owns B (mem_filter.mp hB).1)).2
      (iff_of_false h' hbr)
  have sub (B : Finset α) (hb : B ∈ G) (C : Finset α) (hc : C ∈ G) :
      B.erase (f B) ⊆ C.erase (f C) := by
    intro i hi
    obtain ⟨hn,hib⟩ := mem_erase.mp hi
    have hb' := (mem_filter.mp (hs hb)).1
    have hc' := (mem_filter.mp (hs hc)).1
    have hiC : i ∈ C := by
      by_contra hni
      have hm := h.near hb' hc' (he _ hb _ hc) (mem_sdiff.mpr ⟨hib,hni⟩)
      have heq := mem_singleton.mp ((mem_insert.mp hm).resolve_left hn)
      exact hni (heq.symm ▸ point C hc)
    refine mem_erase.mpr ⟨?_,hiC⟩
    intro he'
    have hcol : B ∈ col F R (f C) := mem_col.mpr
      ⟨(mem_erase.mp (mem_filter.mp hb').1).2,fun e =>
        (mem_filter.mp (hs hc)).2 (e.mp (he' ▸ hib))⟩
    have hbc := mem_singleton.mp ((mem_filter.mp hc').2 ▸ hcol)
    exact hn (he'.trans (congrArg f hbc.symm))
  refine ⟨A.erase (f A),?_⟩
  intro B hb
  have heq := Subset.antisymm (sub A ha B hb) (sub B hb A ha)
  rw [heq]
  refine ⟨erase_subset _ _,?_⟩
  rw [card_sdiff_of_subset (erase_subset _ _)]
  have := card_erase_add_one (point B hb)
  omega

theorem positive_petals {r : ℕ} (hac : IsAC F) (hv : F.vcDim ≤ 1)
    (hs : ∀ A ∈ F, A ⊆ Q) (hslack : Q.card ≤ F.card+s) (hr : 2 ≤ r)
    (hn : Barriers F Q N t)
    (hbig : (r-1)*(2*s+3)+(t+1)*(s+1)+1 < F.card) :
    ∃ G ⊆ F, G.card = r ∧ ∃ S, IsStar G S := by
  have hF : 2 ≤ F.card := by omega
  obtain ⟨R,hR⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (F.erase R).card by
    have := card_erase_add_one hR;omega)
  obtain ⟨hne,hB⟩ := mem_erase.mp hb
  obtain ⟨x,_⟩ := sdiff_nonempty.mpr (fun h => hne (hac _ hB _ hR h))
  let _inst : Nonempty α := ⟨x⟩
  obtain ⟨f,h⟩ := assign hac hv hR hs
  have h1 := h.many_leaves
  have h2 := h.small_rest
  have h3 : (leftover F R Q f).card+1 ≤ 2*s+3 := by omega
  have h4 := Nat.mul_le_mul_left (r-1) h3
  have h5 := h.positives_many hn hslack
  have hsub : positives F R f ⊆ F := (filter_subset _ _).trans
    ((filter_subset _ _).trans (erase_subset _ _))
  obtain ⟨G,hg,hc,htr⟩ := large_fiber (r := r) (subfamily_vc hv hsub)
    (leftover F R Q f) (by omega)
  exact ⟨G,hg.trans hsub,hc,h.positive_star (card_pos.mp (by omega)) hg htr⟩

end VCShadow.Columns
#print axioms VCShadow.Columns.Assignment.root_bound
#print axioms VCShadow.Columns.positive_petals
