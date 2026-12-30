import Frame

/-!
# A set of private omissions and two adjacent crossing faces
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {L F : Finset (Finset α)}
    {Q P : Finset α} {d : ℕ}

def FrameOn (L : Finset (Finset α)) (Q : Finset α) : Prop :=
  ∀ i ∈ Q, ∃ B ∈ L, i ∉ B ∧ Q.erase i ⊆ B ∧ ∀ C ∈ L, Q.erase i ⊆ C → C = B

theorem make_frame (h : ∀ B ∈ L, ∃ x, CoPoint L B x) :
    ∃ Q : Finset α, Q.card = L.card ∧ FrameOn L Q := by
  classical
  choose f hf using (show ∀ B : L, ∃ x, CoPoint L B.val x from fun B => h _ B.property)
  have hinj : Function.Injective f := by
    intro B C he
    by_contra hn
    have hne : C.val ≠ B.val := fun e => hn (Subtype.ext e.symm)
    exact (hf C).1 (he ▸ (hf B).2 _ C.property hne)
  let Q := univ.image f
  refine ⟨Q,by unfold Q;rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe],?_⟩
  intro i hi
  obtain ⟨B,_,rfl⟩ := mem_image.mp hi
  refine ⟨B.val,B.property,(hf B).1,?_,?_⟩
  · intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    obtain ⟨C,_,rfl⟩ := mem_image.mp hmem
    exact (hf C).2 _ B.property fun e => hne (congrArg f (Subtype.ext e.symm))
  · intro C hc hs
    let D : L := ⟨C,hc⟩
    by_contra hn
    have hne : f D ≠ f B := fun e => hn (congrArg Subtype.val (hinj e))
    exact (hf D).1 (hs (mem_erase.mpr ⟨hne,mem_image_of_mem f (mem_univ D)⟩))

theorem FrameOn.inside (h : FrameOn L Q) {S : Finset α} (hs : S ⊆ Q)
    (hlt : S.card < Q.card) : ∃ B ∈ L, S ⊆ B := by
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ S from
    fun hh => hlt.not_ge (card_le_card hh))
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
  obtain ⟨B,hb,_,he,_⟩ := h x hi
  exact ⟨B,hb,(subset_erase.mpr ⟨hs,hn⟩).trans he⟩

theorem Tight.missed (ht : Tight d F)
    (hl : Large d F) (hk : (larger d F).card = d+3) :
    (shadow d F \ shadow d (bottom d F)).card ≤ d+3 := by
  have hs : bottom d F ⊆ F := filter_subset _ _
  have hlt : bottom d F ⊂ F := by
    refine ⟨hs,?_⟩
    intro hsub
    have he := card_le_card hsub
    have := split_count hl
    omega
  have hstr : (bottom d F).card ≤ (shadow d (bottom d F)).card := by
    rcases (bottom d F).eq_empty_or_nonempty with he | hn
    · rw [he,card_empty]; exact Nat.zero_le _
    · exact (ht.strict _ hlt hn).le
  have hcount := card_sdiff_add_card_eq_card (shadow_mono (d := d) hs)
  have := ht.equal
  have := split_count hl
  omega

/-- The swaps of a d-set in a (d+3)-set give 3d distinct d-sets. -/
theorem swap_hits (hd : 2 ≤ d) (hq : Q.card = d+3) (hp : P ⊆ Q) (hc : P.card = d)
    {M : Finset (Finset α)} (hm : M.card ≤ d+3) :
    ∃ i ∈ P, ∃ j ∈ Q \ P, insert j (P.erase i) ∉ M := by
  classical
  let W := P ×ˢ (Q \ P)
  let g : α × α → Finset α := fun z => insert z.2 (P.erase z.1)
  have hinj : Set.InjOn g W := by
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy he
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hc',he'⟩ := mem_product.mp hy
    change insert b (P.erase a) = insert e (P.erase c) at he
    have hbe : b = e := (mem_insert.mp (show b ∈ insert e (P.erase c) from
      he ▸ mem_insert_self _ _)).resolve_right (fun h => (mem_sdiff.mp hb).2 (mem_erase.mp h).2)
    have hac : a = c := by
      by_contra hn
      have ha' : a ∈ insert e (P.erase c) := mem_insert_of_mem (mem_erase.mpr ⟨hn,ha⟩)
      rw [← he] at ha'
      exact (mem_sdiff.mp hb).2 (((mem_insert.mp ha').resolve_right (notMem_erase _ _)) ▸ ha)
    exact Prod.ext hac hbe
  by_contra! hn
  have hsub : W.image g ⊆ M := by
    intro R hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact hn _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj,show W = P ×ˢ (Q \ P) from rfl,card_product,
    card_sdiff_of_subset hp,hq,hc,show d+3-d = 3 by omega] at hle
  omega

theorem FrameOn.adjacent_crossings (h : FrameOn (larger d F) Q)
    (hd : 2 ≤ d) (hq : Q.card = d+3) (ht : Tight d F)
    (hl : Large d F) (hk : (larger d F).card = d+3) :
    ∃ P R : Finset α, P ⊆ Q ∧ R ⊆ Q ∧ P ∈ shadow d (bottom d F) ∧
      R ∈ shadow d (bottom d F) ∧ P ≠ R ∧ (P ∪ R).card = d+1 := by
  have hm := ht.missed hl hk
  have step (T : Finset α) (hs : T ⊆ Q) (hc : T.card = d) :
      ∃ R ⊆ Q, R ∈ shadow d (bottom d F) ∧ T ≠ R ∧ (T ∪ R).card = d+1 := by
    obtain ⟨i,hi,j,hj,hn⟩ := swap_hits hd hq hs hc hm
    obtain ⟨hjq,hjn⟩ := mem_sdiff.mp hj
    let R := insert j (T.erase i)
    have hr : R ⊆ Q := insert_subset_iff.mpr ⟨hjq,(erase_subset i T).trans hs⟩
    have hrc : R.card = d := by
      unfold R
      rw [card_insert_of_notMem (fun h' => hjn (mem_erase.mp h').2),card_erase_add_one hi,hc]
    obtain ⟨B,hb,hrb⟩ := h.inside hr (by omega)
    have hmem : R ∈ shadow d F := mem_shadow.mpr ⟨hrc,B,(mem_filter.mp hb).1,hrb⟩
    refine ⟨R,hr,by_contradiction (fun h' => hn (mem_sdiff.mpr ⟨hmem,h'⟩)),?_,?_⟩
    · exact fun he => hjn (he.symm ▸ (show j ∈ R from mem_insert_self _ _))
    · have he : T ∪ R = insert j T := by
        ext k
        simp only [R,mem_union,mem_insert,mem_erase]
        tauto
      rw [he,card_insert_of_notMem hjn,hc]
  obtain ⟨T,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset Q) (n := d) (by simp) (by omega)
  obtain ⟨P,hp,hpc,_,_⟩ := step T hs hc
  obtain ⟨R,hr,hrc,hne,hu⟩ := step P hp (mem_shadow.mp hpc).1
  exact ⟨P,R,hp,hr,hpc,hrc,hne,hu⟩

end VCShadow
#print axioms VCShadow.FrameOn.adjacent_crossings
