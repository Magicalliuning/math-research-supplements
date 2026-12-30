import ShieldedPairs

/-!
# A hitting set for differences between ranks

It is enough that a set Z meets all smaller-side differences of size
less than d, provided every row still has d-1 points outside Z.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Z A B : Finset α} {k d : ℕ} {z : α}

theorem PairRelay.one_shared (h : PairRelay k F Z) (ha : A ∈ F) (hb : B ∈ F)
    (hs : k+1 ≤ (A ∩ B).card) (hz : z ∉ Z) (hza : z ∈ A) (hzb : z ∈ B) :
    A.card = B.card := by
  obtain ⟨x,hxa,hx,hxz⟩ := h.second ha z
  obtain ⟨y,hyb,hy,hyz⟩ := h.second hb z
  by_cases hxb : x ∈ B
  · exact h.same ha hb hx hz hxz hxa hza hxb hzb
  by_cases hya : y ∈ A
  · exact h.same ha hb hy hz hyz hya hza hyb hzb
  have hxy : x ≠ y := fun he => hxb (he.symm ▸ hyb)
  have hk := h.two
  have hzm : z ∈ A ∩ B := mem_inter.mpr ⟨hza,hzb⟩
  obtain ⟨T,hzt,ht,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hzm)
    (show ({z} : Finset α).card ≤ k by rw [card_singleton];omega) (by omega)
  obtain ⟨U,htu,hxu,hyu,hX,hY⟩ := h.lifts ha hb hx hy hxy hxa hyb ht hc
    (fun hh => hxb (mem_inter.mp (ht hh)).2) (fun hh => hya (mem_inter.mp (ht hh)).1)
  have hzu := htu (singleton_subset_iff.mp hzt)
  have h1 := h.same ha hX hx hz hxz hxa hza (mem_insert_self _ _) (mem_insert_of_mem hzu)
  have h2 := h.same hb hY hy hz hyz hyb hzb (mem_insert_self _ _) (mem_insert_of_mem hzu)
  rw [h1,h2,card_insert_of_notMem hxu,card_insert_of_notMem hyu]

theorem PairRelay.common_face (h : PairRelay k F Z) (ha : A ∈ F) (hb : B ∈ F)
    (hs : k+1 ≤ (A ∩ B).card) : A.card = B.card := by
  classical
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨x,hxa,hx,_⟩ := h.second ha z
  obtain ⟨y,hyb,hy,hne⟩ := h.second hb x
  by_cases hxb : x ∈ B
  · exact h.one_shared ha hb hs hx hxa hxb
  by_cases hya : y ∈ A
  · exact h.one_shared ha hb hs hy hya hyb
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show k ≤ (A ∩ B).card by omega)
  obtain ⟨U,htu,hxu,hyu,hX,hY⟩ := h.lifts ha hb hx hy hne.symm hxa hyb ht hc
    (fun hh => hxb (mem_inter.mp (ht hh)).2) (fun hh => hya (mem_inter.mp (ht hh)).1)
  have hleft : insert x T ⊆ A ∩ insert x U :=
    subset_inter (insert_subset_iff.mpr ⟨hxa,ht.trans inter_subset_left⟩) (insert_subset_insert _ htu)
  have hright : insert y T ⊆ B ∩ insert y U :=
    subset_inter (insert_subset_iff.mpr ⟨hyb,ht.trans inter_subset_right⟩) (insert_subset_insert _ htu)
  have h1 := h.one_shared ha hX (le_trans (by
    rw [card_insert_of_notMem (fun hh => hxu (htu hh)),hc]) (card_le_card hleft)) hx hxa
      (mem_insert_self _ _)
  have h2 := h.one_shared hb hY (le_trans (by
    rw [card_insert_of_notMem (fun hh => hyu (htu hh)),hc]) (card_le_card hright)) hy hyb
      (mem_insert_self _ _)
  rw [h1,h2,card_insert_of_notMem hxu,card_insert_of_notMem hyu]

theorem PairRelay.uniform (h : PairRelay k F Z) (ht : Tight (k+1) F) :
    ∃ r, ∀ A ∈ F, A.card = r := by
  obtain ⟨B,hB⟩ := ht.nonempty
  let G := F.filter (fun A => A.card = B.card)
  have hg : G ⊆ F := filter_subset _ _
  have hn : G.Nonempty := ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  refine ⟨B.card,?_⟩
  intro A ha
  by_contra he
  have hss : G ⊂ F := ⟨hg,fun hsub => he (mem_filter.mp (hsub ha)).2⟩
  obtain ⟨T,hT,hT'⟩ := ht.crossing hss hn
  obtain ⟨hc,X,hx,htx⟩ := mem_shadow.mp hT
  obtain ⟨_,Y,hy,hty⟩ := mem_shadow.mp hT'
  obtain ⟨hyF,hyG⟩ := mem_sdiff.mp hy
  have hh := h.common_face (hg hx) hyF (hc.ge.trans (card_le_card (subset_inter htx hty)))
  exact hyG (mem_filter.mpr ⟨hyF,hh.symm.trans (mem_filter.mp hx).2⟩)

variable [Fintype α]

theorem Protected.layer (h : Protected d F Z) (hd : 1 ≤ d) (ht : Tight d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) : Layer d F := by
  induction d, hd using Nat.le_induction generalizing F with
  | base =>
    refine (noGap_shadow (by decide) ht.nonempty hac hv hl ?_).2.mp ht.equal
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hk' : k = 1
    · subst k
      exact (dimension_two_shadow ht.nonempty hac hv hl).2.mp ht.equal
    have hr : PairRelay k F Z := by
      refine ⟨by omega,hac,hl,h,?_⟩
      intro x hx y hy hne
      have h1 := cut_identity hac x y
      have h2 := cut_identity (shadow_ac (k+1) F) x y
      have h3 := h.good hv hl hx hy
      unfold GoodProjection at h3
      have h4 := ht.equal
      have hsub := shadow_twins (k := k) hac x y
      have h5 := card_le_card hsub
      have hle : (twins x y (shadow (k+1) F)).card ≤ (twins x y F).card := by omega
      have hnon := card_pos.mp ((card_pos.mpr hne).trans_le hle)
      obtain ⟨D,hD,htD⟩ := exists_tight hk hnon (twins_rank hac hl x y) (h5.trans hle)
      have hac' := twins_ac hac x y
      have hv' := double_vc (project_vc hv x) y
      obtain ⟨s,Q,hs,hq,he⟩ := ih ((h.exchange hac x y).sub hD) htD
        (hac'.subfamily hD) (subfamily_vc hv' hD) ((twins_rank hac hl x y).subfamily hD)
      have hL : Layer k (twins x y F) :=
        ⟨s,Q,hs,hq,eq_of_layer_subset hac' hv' hs hq (he ▸ hD)⟩
      exact ⟨hL,eq_of_subset_of_card_le hsub (hle.trans (layer_eq_card hL).le)⟩
    obtain ⟨_,hu⟩ := hr.uniform ht
    exact (uniform_shadow (by omega) ht.nonempty hac hv hl hu).2.mp ht.equal

theorem protected_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (hout : ∀ A ∈ F, d ≤ (A \ Z).card+1)
    (hhit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
      ∃ i ∈ A \ B, i ∈ Z) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have h : Protected d F Z := ⟨hout,hhit⟩
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hlt)
  obtain ⟨s,Q,hs,hq,hG⟩ := (h.sub hg).layer hd ht (hac.subfamily hg)
    (subfamily_vc hv hg) (hl.subfamily hg)
  have hLayer : Layer d F :=
    ⟨s,Q,hs,hq,eq_of_layer_subset hac hv hs hq (hG ▸ hg)⟩
  exact ⟨(layer_eq_card hLayer).le,fun _ => hLayer,layer_eq_card⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairRelay.common_face
#print axioms VCShadow.FieldProof.Protected.layer
#print axioms VCShadow.FieldProof.protected_shadow
