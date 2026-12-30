import FivePetalVariation

/-! Five petals and two missing extensions on ten points. -/
namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {T W Z : Finset α} {x y t z i : α}

structure TenFan (F : Finset (Finset α)) (T Z W : Finset α) : Prop where
  tight : Tight 3 F
  fails : Failure3 F
  core : T ∈ shadow 3 F
  holes : Z ⊆ usedPoints F
  two : Z.card = 2
  disj : Disjoint T Z
  ordinary : W = usedPoints F \ (T ∪ Z)
  five : W.card = 5
  same : ∀ S ⊆ T, S.card = 2 → gaps 3 F S = Z
  petals : ∀ i ∈ W, insert i T ∈ F

theorem TenFan.inside (h : TenFan F T Z W) : T ⊆ usedPoints F := by
  obtain ⟨_,A,ha,hs⟩ := mem_shadow.mp h.core
  exact hs.trans (in_used ha)

theorem TenFan.in_ordinary (h : TenFan F T Z W) :
    i ∈ W ↔ i ∈ usedPoints F ∧ i ∉ T ∧ i ∉ Z := by
  rw [h.ordinary,mem_sdiff,mem_union,not_or]

theorem TenFan.missing_pair (h : TenFan F T Z W) (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) :
    missingLink F x y = Z := by
  rw [← h.same {x,y} (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩) (card_pair hn)]
  ext i
  rw [in_missing,gaps,mem_filter,insert_comm i x,Finset.pair_comm i y]
  simp only [mem_insert,mem_singleton,not_or]
  constructor
  · rintro ⟨hi,hix,hiy,hh⟩
    exact ⟨hi,⟨hix,hiy⟩,(hole_iff hn hix hiy).mp hh⟩
  rintro ⟨hi,⟨hix,hiy⟩,hh⟩
  exact ⟨hi,hix,hiy,(hole_iff hn hix hiy).mpr hh⟩

theorem TenFan.two_hole (h : TenFan F T Z W) (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) :
    TwoHole F x y := ⟨h.fails,h.tight,h.inside hx,h.inside hy,hn,
      by rw [h.missing_pair hx hy hn,h.two]⟩

theorem TenFan.excludes (h : TenFan F T Z W)
    (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) (hz : z ∈ Z) : Hole F x y z :=
  (in_missing.mp (show z ∈ missingLink F x y by rw [h.missing_pair hx hy hn];exact hz)).2.2.2

variable [Fintype α]

theorem TenFan.spokes (h : TenFan F T Z W) (hT : T = {x,y,t})
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    FiveSpokes (twins x y F) t W := by
  have hx : x ∈ T := by simp [hT]
  have hy : y ∈ T := by simp [hT]
  have ht : t ∈ T := by simp [hT]
  have hp := h.two_hole hx hy hxy
  obtain ⟨_,hgap,he,_⟩ := hp.exact_gap
  have hN : nbr t (twins x y F) = W := by
    ext i
    constructor
    · intro hi
      obtain ⟨hit,A,ha,htA,hiA⟩ := mem_nbr.mp hi
      obtain ⟨hxa,hya,hA,_⟩ := twins_lift h.fails.ac ha
      have hix : i ≠ x := fun e => hxa (e ▸ hiA)
      have hiy : i ≠ y := fun e => hya (e ▸ hiA)
      exact h.in_ordinary.mpr ⟨in_used hA (mem_insert_of_mem hiA),
        by simp [hT,hix,hiy,hit],fun hiz => h.excludes hx ht hxt hiz
          ⟨_,hA,mem_insert_self _ _,mem_insert_of_mem htA,mem_insert_of_mem hiA⟩⟩
    intro hi
    obtain ⟨_,hn,_⟩ := h.in_ordinary.mp hi
    simp only [hT,mem_insert,mem_singleton,not_or] at hn
    have ha := h.petals i hi
    rw [pair_iff,he,swap_pair_iff hxy hxt.symm hyt.symm hn.1 hn.2.1 (Ne.symm hn.2.2)]
    exact ⟨fun hh => hh ⟨_,ha,mem_insert_of_mem hx,mem_insert_of_mem ht,mem_insert_self _ _⟩,
      fun hh => hh ⟨_,ha,mem_insert_of_mem hy,mem_insert_of_mem ht,mem_insert_self _ _⟩⟩
  refine ⟨twins_ac h.fails.ac x y,double_vc (project_vc h.fails.vc x) y,
    twins_rank h.fails.ac h.fails.large x y,hgap.le,hN,h.five,?_⟩
  have hW (i : α) (hi : i ∈ thirds F x y) (hit : i ≠ t) : i ∈ W := by
    obtain ⟨hiR,hni⟩ := mem_sdiff.mp hi
    obtain ⟨hiu,hix,hiy⟩ := pair_rest_iff.mp hiR
    rw [h.missing_pair hx hy hxy] at hni
    exact h.in_ordinary.mpr ⟨hiu,by simp [hT,hix,hiy,hit],hni⟩
  intro hcl
  obtain ⟨i,hi,j,hj,hij,hn⟩ := hp.missing_exchange
  apply hn
  rw [← pair_iff]
  by_cases hit : i = t
  · rw [hit,hN]
    exact hW j hj (hit ▸ hij.symm)
  by_cases hjt : j = t
  · rw [hjt,nbr_symm,hN];exact hW i hi hit
  exact hcl i (hW i hi hit) j (hW j hj hjt) hij.symm

omit [Fintype α] in
theorem TenFan.off_support (h : TenFan F T Z W) (hT : T = {x,y,t}) :
    usedPoints ((twins x y F).nonMemberSubfamily t) ⊆ Z ∪ W := by
  intro i hi
  obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
  obtain ⟨hh,ht⟩ := mem_nonMemberSubfamily.mp ha
  obtain ⟨hx,hy,hA,_⟩ := twins_lift h.fails.ac hh
  have hix : i ≠ x := fun e => hx (e ▸ hiA)
  have hiy : i ≠ y := fun e => hy (e ▸ hiA)
  have hit : i ≠ t := fun e => ht (e ▸ hiA)
  by_cases hz : i ∈ Z
  · exact mem_union_left _ hz
  exact mem_union_right _ (h.in_ordinary.mpr ⟨in_used hA (mem_insert_of_mem hiA),
    by simp [hT,hix,hiy,hit],hz⟩)

theorem TenFan.exchange_variation (h : TenFan F T Z W) (hT : T = {x,y,t})
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    3 ≤ (W ∩ varying ((twins x y F).nonMemberSubfamily t)).card := by
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp h.two
  have hs := h.off_support hT
  rw [he,insert_union,singleton_union] at hs
  have hn (i : α) (hi : i ∈ Z) : i ∉ W := fun hh => (h.in_ordinary.mp hh).2.2 hi
  exact (h.spokes hT hxy hxt hyt).off_varies
    (hn a (by rw [he];simp)) (hn b (by rw [he];simp)) hs

theorem ten_fan_obstruction (h : Failure3 F) (hq : (usedPoints F).card ≤ 10) :
    ∃ G ⊆ F, ∃ T Z W, usedPoints G = usedPoints F ∧ TenFan G T Z W := by
  obtain ⟨hn,G,hg,ht,hg',he,T,hT,Z,hZ,h2,hd,hm,hp⟩ := ten_failure_has_tight_five_petals h hq
  have htu : T ⊆ usedPoints G := by
    obtain ⟨_,A,ha,hs⟩ := mem_shadow.mp hT
    exact hs.trans (in_used ha)
  have hzu := hZ.trans he.symm.subset
  have hcnt := hn
  rw [← he] at hcnt
  refine ⟨G,hg,T,Z,usedPoints G \ (T ∪ Z),he,ht,hg',hT,hzu,h2,hd,rfl,?_,hm,?_⟩
  · rw [card_sdiff_of_subset (union_subset htu hzu),card_union_of_disjoint hd,
      (mem_shadow.mp hT).1,h2,hcnt]
  intro i hi
  obtain ⟨hiu,hno⟩ := mem_sdiff.mp hi
  exact hp _ (he.subset hiu) (fun hh => hno (mem_union_left _ hh))
    (fun hh => hno (mem_union_right _ hh))

end VCShadow.Sections
#print axioms VCShadow.Sections.TenFan.spokes
#print axioms VCShadow.Sections.TenFan.exchange_variation
#print axioms VCShadow.Sections.ten_fan_obstruction
