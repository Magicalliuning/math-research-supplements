import TightCut

/-!
# A two-point extension outside each member

The missing-extension hypothesis can be local to a single member and
the bound holds at every positive threshold, without a VC assumption.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {B : Finset α} {d m : ℕ}

theorem fresh_pair (hd : 1 ≤ d) (ht : Tight d F) (hac : IsAC F)
    (hb : B ∈ F) (hout : 2 ≤ (usedPoints F \ B).card) :
    ∃ S ⊆ B, S.card+1 = d ∧ 2 ≤ (fresh F B S).card := by
  by_contra! hlt
  have hle (S : Finset α) (hs : S ⊆ B) (hc : S.card+1 = d) :
      (fresh F B S).card ≤ 1 := Nat.lt_succ_iff.mp (hlt S hs hc)
  have hn := narrow_near hd ht hb hle
  obtain ⟨z,hz,w,hw,hzw⟩ := one_lt_card.mp hout
  obtain ⟨hzu,hzb⟩ := mem_sdiff.mp hz
  obtain ⟨hwu,hwb⟩ := mem_sdiff.mp hw
  obtain ⟨A,ha,hzA⟩ := Sections.mem_used.mp hzu
  obtain ⟨C,hc,hwC⟩ := Sections.mem_used.mp hwu
  let G := (F.erase B).filter (fun R => z ∈ R)
  have hg : G.Nonempty := ⟨A,mem_filter.mpr
    ⟨mem_erase.mpr ⟨fun e => hzb (e ▸ hzA),ha⟩,hzA⟩⟩
  have hs : G ⊂ F.erase B := by
    refine ⟨filter_subset _ _,?_⟩
    intro hh
    have hzC := (mem_filter.mp (hh (mem_erase.mpr ⟨fun e => hwb (e ▸ hwC),hc⟩))).2
    exact hzw (card_le_one.mp (hn C hc) z (mem_sdiff.mpr ⟨hzC,hzb⟩)
      w (mem_sdiff.mpr ⟨hwC,hwb⟩))
  obtain ⟨T,h1,h2⟩ := ht.erase_crossing hb hs hg
  obtain ⟨hTc,X,hX,hTX⟩ := mem_shadow.mp h1
  obtain ⟨_,Y,hY,hTY⟩ := mem_shadow.mp h2
  obtain ⟨hx,hzx⟩ := mem_filter.mp hX
  obtain ⟨hy,hyG⟩ := mem_sdiff.mp hY
  obtain ⟨hyB,hyF⟩ := mem_erase.mp hy
  have hzy : z ∉ Y := fun hh => hyG (mem_filter.mpr ⟨hy,hh⟩)
  have hTB : T ⊆ B := by
    intro i hi
    by_contra hiB
    have he := card_le_one.mp (hn X (mem_erase.mp hx).2) i
      (mem_sdiff.mpr ⟨hTX hi,hiB⟩) z (mem_sdiff.mpr ⟨hzx,hzb⟩)
    exact hzy (he ▸ hTY hi)
  obtain ⟨v,hv⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ B from fun hh => hyB (hac Y hyF B hb hh))
  obtain ⟨hvY,hvB⟩ := mem_sdiff.mp hv
  obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (show d-1 ≤ T.card by omega)
  have hzS : z ∈ fresh F B S :=
    mem_filter.mpr ⟨hz,X,(mem_erase.mp hx).2,hS.trans hTX,hzx⟩
  have hvS : v ∈ fresh F B S :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨in_used hyF hvY,hvB⟩,Y,hyF,hS.trans hTY,hvY⟩
  exact hzy (card_le_one.mp (hle S (hS.trans hTB) (by omega)) v hvS z hzS ▸ hvY)

theorem local_omission_bound (hd : 1 ≤ d) (ht : Tight d F) (hac : IsAC F)
    (hb : B ∈ F) (hm : 1 ≤ m) (hl : d ≤ B.card)
    (hg : ∀ S ⊆ B, S.card+1 = d → m ≤ (gaps d F S).card)
    (hne : 2 ≤ F.card) :
    B.card + m + 2 ≤ (usedPoints F).card := by
  have he := card_sdiff_add_card_eq_card (in_used hb)
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hl
  have hsh : T ∈ shadow d (F.erase B) := by
    have hSB : T ∈ shadow d F := mem_shadow.mpr ⟨hc,B,hb,hT⟩
    by_contra h
    have hsub : shadow d (F.erase B) ⊆ (shadow d F).erase T :=
      fun _ h' => mem_erase.mpr ⟨fun e => h (e ▸ h'),shadow_mono (erase_subset _ _) h'⟩
    have heq := ht.equal
    have h1 := card_erase_add_one hb
    have h2 := card_erase_add_one hSB
    have h3 := ht.strict _ (erase_ssubset hb) (card_pos.mp (by omega))
    have := card_le_card hsub
    omega
  obtain ⟨_,C,hC,hTC⟩ := mem_shadow.mp hsh
  obtain ⟨hcB,hcF⟩ := mem_erase.mp hC
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ B from fun hs => hcB (hac C hcF B hb hs))
  obtain ⟨hiC,hiB⟩ := mem_sdiff.mp hi
  have hout : 2 ≤ (usedPoints F \ B).card := by
    obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (show d-1 ≤ T.card by omega)
    have hsb := hS.trans hT
    have hsc' : S.card+1 = d := by omega
    have := hg S hsb hsc'
    have := fresh_count hb hsb hsc'
    have := card_pos.mpr (show (fresh F B S).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨in_used hcF hiC,hiB⟩,C,hcF,hS.trans hTC,hiC⟩⟩)
    omega
  obtain ⟨S,hS,hsc,hgain⟩ := fresh_pair hd ht hac hb hout
  have := hg S hS hsc
  have := fresh_count hb hS hsc
  omega

end VCShadow.Lubell
#print axioms VCShadow.Lubell.fresh_pair
#print axioms VCShadow.Lubell.local_omission_bound
