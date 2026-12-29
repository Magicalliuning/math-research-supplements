import SevenGap
import SixClassify
import NoAttach

/-!
# Classification of gap-one VC-two antichains on at most seven points

Every nonempty gap-one VC-two antichain with all member sizes at least 3 using
at most 7 points is either a complete layer or a single-omission layer
`Q.powersetCard r \ {X}` with `3 ≤ r`, `Q.card = r + 2`, and
`X ∈ Q.powersetCard r`.
-/
namespace VCShadow.Sections
open Finset

private theorem compl_ac {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) (hac : IsAC F) : IsAC (F.image (Q \ ·)) := by
  intro X hX Y hY hXY
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
  have hBA : B ⊆ A := fun j hj => by
    by_contra hnj
    have : j ∈ Q \ A := mem_sdiff.mpr ⟨hsub B hB hj, hnj⟩
    exact (mem_sdiff.mp (hXY this)).2 hj
  rw [hac _ hB _ hA hBA]

private theorem compl_vc {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α} {d : ℕ}
    (_hsub : ∀ A ∈ F, A ⊆ Q) (hv : F.vcDim ≤ d) : (F.image (Q \ ·)).vcDim ≤ d := by
  refine vc_iff.mpr fun T hsh => ?_
  obtain ⟨X0, hX0, hTX0⟩ := hsh.exists_superset
  have hTQ : T ⊆ Q := hTX0.trans (by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hX0; exact sdiff_subset)
  refine vc_iff.mp hv T fun P hP => ?_
  obtain ⟨X, hX, hEq⟩ := hsh (sdiff_subset : T \ P ⊆ T)
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  refine ⟨A, hA, ?_⟩
  ext j
  have h1 := Finset.ext_iff.mp hEq j
  simp only [mem_inter, mem_sdiff] at h1 ⊢
  constructor
  · rintro ⟨hjT, hjA⟩
    by_contra hnjP
    exact (h1.mpr ⟨hjT, hnjP⟩).2.2 hjA
  · intro hjP
    refine ⟨hP hjP, ?_⟩
    by_contra hnjA
    have := h1.mp ⟨hP hjP, hTQ (hP hjP), hnjA⟩
    exact this.2 hjP

private theorem compl_invol {α : Type*} [DecidableEq α]
    {Q A : Finset α} (hA : A ⊆ Q) : Q \ (Q \ A) = A := by
  ext j
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hjQ, h⟩; by_contra hnj; exact h ⟨hjQ, hnj⟩
  · intro hj; exact ⟨hA hj, fun h => h.2 hj⟩

private theorem compl_card {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) : (F.image (Q \ ·)).card = F.card :=
  card_image_of_injOn fun A hA B hB he => by
    have := congrArg (Q \ ·) he
    simpa [compl_invol (hsub A hA), compl_invol (hsub B hB)] using this

private theorem card_le_five_of_seven_twenty {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hQ : Q.card = 7) (hused : usedPoints F = Q)
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hF20 : 20 ≤ F.card) :
    ∀ A ∈ F, A.card ≤ 5 := by
  intro A hA
  have hAQ : A ⊆ Q := (in_used hA).trans hused.le
  have hle7 : A.card ≤ 7 := hQ ▸ card_le_card hAQ
  by_contra! h6
  have hcases : A.card = 6 ∨ A.card = 7 := by omega
  rcases hcases with hAc6 | hAc7
  · obtain ⟨v, hv_eq⟩ := card_eq_one.mp (show (Q \ A).card = 1 by
      rw [card_sdiff_of_subset hAQ, hQ, hAc6])
    have hv_in : ∀ B ∈ F.erase A, v ∈ B := fun B hB => by
      by_contra hnv
      obtain ⟨hneB, hBF⟩ := mem_erase.mp hB
      have hBA : B ⊆ A := fun j hj => by
        by_contra hnj
        have : j ∈ Q \ A := mem_sdiff.mpr ⟨(in_used hBF).trans hused.le hj, hnj⟩
        rw [hv_eq, mem_singleton] at this; exact hnv (this ▸ hj)
      exact hneB (hac _ hBF _ hA hBA)
    have hFe_le : (F.erase A).card ≤ (F.memberSubfamily v).card :=
      card_le_card_of_injOn (·.erase v)
        (fun B hB => mem_memberSubfamily.mpr
          ⟨by rw [insert_erase (hv_in B hB)]; exact (mem_erase.mp hB).2, notMem_erase _ _⟩)
        (fun B1 h1 B2 h2 he => by
          have := congrArg (insert v) he
          rwa [insert_erase (hv_in B1 h1), insert_erase (hv_in B2 h2)] at this)
    have hsub_proj : F.memberSubfamily v ⊆ project v F := fun B hB =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hB).2, Or.inr (mem_memberSubfamily.mp hB).1⟩
    have hlk_vc : (F.memberSubfamily v).vcDim ≤ 2 :=
      subfamily_vc (project_vc hv v) hsub_proj
    have hlk_sh : (F.memberSubfamily v).card ≤ (shadow 2 (F.memberSubfamily v)).card :=
      shadow_two_ge_card_of_large_one (link_ac hac v) hlk_vc (link_min hl v)
    have hsh_sub : shadow 2 (F.memberSubfamily v) ⊆ A.powersetCard 2 := fun E hE => by
      obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
      refine mem_powersetCard.mpr ⟨fun j hj => ?_, hEc⟩
      obtain ⟨hmem, hnv⟩ := mem_memberSubfamily.mp hB
      have hjQ : j ∈ Q := (in_used hmem).trans hused.le (mem_insert_of_mem (hEB hj))
      by_contra hnjA
      have : j ∈ Q \ A := mem_sdiff.mpr ⟨hjQ, hnjA⟩
      rw [hv_eq, mem_singleton] at this; exact hnv (this ▸ hEB hj)
    have hsh15 : (shadow 2 (F.memberSubfamily v)).card ≤ 15 :=
      (card_le_card hsh_sub).trans (by rw [card_powersetCard, hAc6]; decide)
    have hadd := card_erase_add_one hA
    omega
  · have htop : A = Q := eq_of_subset_of_card_le hAQ (by omega)
    have h1 : F.card ≤ 1 := card_le_one.mpr fun B hB C hC =>
      (hac _ hB _ hA (((in_used hB).trans hused.le).trans htop.symm.subset)).trans
      (hac _ hC _ hA (((in_used hC).trans hused.le).trans htop.symm.subset)).symm
    omega

private theorem shatter_of_p2_and_p3_seven {α : Type*} [DecidableEq α]
    {G G2 H : Finset (Finset α)} {U T : Finset α} {y e : α}
    (hU5 : U.card = 5) (hnyU : y ∉ U) (heU : e ∈ U)
    (hG2G : G2 ⊆ G) (hHG : H ⊆ G)
    (hye : ({y, e} : Finset α) ∈ G2)
    (hTsub : T ⊆ U.erase e) (hTc : T.card = 3) (hTH : T ∈ H)
    (hH_e : ∀ X ∈ U.powersetCard 3, e ∈ X → X ∈ H) :
    G.Shatters T := by
  have hTU : T ⊆ U := hTsub.trans (erase_subset _ _)
  have hneT : e ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  intro P hP
  have hPc_le : P.card ≤ 3 := hTc ▸ card_le_card hP
  have hPc_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
  rcases hPc_cases with h0 | h1 | h2 | h3
  · have hPe := card_eq_zero.mp h0; subst hPe
    refine ⟨{y, e}, hG2G hye, ?_⟩
    ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
    rintro ⟨hjT, rfl | rfl⟩
    · exact hnyU (hTU hjT)
    · exact hneT hjT
  · have hUTc : (U \ T).card = 2 := by rw [card_sdiff_of_subset hTU, hU5, hTc]
    have hXp : P ∪ (U \ T) ∈ U.powersetCard 3 := mem_powersetCard.mpr
      ⟨union_subset (hP.trans hTU) sdiff_subset, by
        rw [card_union_of_disjoint (disjoint_left.mpr fun j hjP hjU =>
          (mem_sdiff.mp hjU).2 (hP hjP)), h1, hUTc]⟩
    refine ⟨P ∪ (U \ T), hHG (hH_e _ hXp (mem_union_right _ (mem_sdiff.mpr ⟨heU, hneT⟩))), ?_⟩
    ext j; simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hjT, hjP | ⟨_, hnjT⟩⟩
      · exact hjP
      · exact (hnjT hjT).elim
    · intro hjP; exact ⟨hP hjP, Or.inl hjP⟩
  · have hXp : insert e P ∈ U.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨heU, hP.trans hTU⟩,
        by rw [card_insert_of_notMem (fun h => hneT (hP h)), h2]⟩
    refine ⟨insert e P, hHG (hH_e _ hXp (mem_insert_self _ _)), ?_⟩
    ext j; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hjT, rfl | hjP⟩
      · exact (hneT hjT).elim
      · exact hjP
    · intro hjP; exact ⟨hP hjP, Or.inr hjP⟩
  · have hPe := eq_of_subset_of_card_le hP (by omega); rw [hPe]
    exact ⟨T, hHG hTH, inter_self _⟩

private theorem shatter_of_p2_and_p4_seven {α : Type*} [DecidableEq α]
    {G G2 H : Finset (Finset α)} {U T : Finset α} {y e : α}
    (hU6 : U.card = 6) (hnyU : y ∉ U) (heU : e ∈ U)
    (hG2G : G2 ⊆ G) (hHG : H ⊆ G)
    (hye : ({y, e} : Finset α) ∈ G2)
    (hTsub : T ⊆ U.erase e) (hTc : T.card = 3)
    (hH_e : ∀ X ∈ U.powersetCard 4, e ∈ X → X ∈ H) :
    G.Shatters T := by
  have hTU : T ⊆ U := hTsub.trans (erase_subset _ _)
  have hneT : e ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  have hUTc : (U \ T).card = 3 := by rw [card_sdiff_of_subset hTU, hU6, hTc]
  have heUT : e ∈ U \ T := mem_sdiff.mpr ⟨heU, hneT⟩
  intro P hP
  have hPc_le : P.card ≤ 3 := hTc ▸ card_le_card hP
  have hPc_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
  rcases hPc_cases with h0 | h1 | h2 | h3
  · have hPe := card_eq_zero.mp h0; subst hPe
    refine ⟨{y, e}, hG2G hye, ?_⟩
    ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
    rintro ⟨hjT, rfl | rfl⟩
    · exact hnyU (hTU hjT)
    · exact hneT hjT
  · have hXp : P ∪ (U \ T) ∈ U.powersetCard 4 := mem_powersetCard.mpr
      ⟨union_subset (hP.trans hTU) sdiff_subset, by
        rw [card_union_of_disjoint (disjoint_left.mpr fun j hjP hjU =>
          (mem_sdiff.mp hjU).2 (hP hjP)), h1, hUTc]⟩
    refine ⟨P ∪ (U \ T), hHG (hH_e _ hXp (mem_union_right _ heUT)), ?_⟩
    ext j; simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hjT, hjP | ⟨_, hnjT⟩⟩
      · exact hjP
      · exact (hnjT hjT).elim
    · intro hjP; exact ⟨hP hjP, Or.inl hjP⟩
  · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((U \ T).erase e).card by
      have := card_erase_add_one heUT; omega)
    have hwe : w ≠ e := (mem_erase.mp hw).1
    have hwUT : w ∈ U \ T := mem_of_mem_erase hw
    have hwU : w ∈ U := (mem_sdiff.mp hwUT).1
    have hnwT : w ∉ T := (mem_sdiff.mp hwUT).2
    have hXp : insert e (insert w P) ∈ U.powersetCard 4 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨heU, insert_subset_iff.mpr ⟨hwU, hP.trans hTU⟩⟩, by
        rw [card_insert_of_notMem (by
              simp only [mem_insert, not_or]; exact ⟨hwe.symm, fun h => hneT (hP h)⟩),
            card_insert_of_notMem (fun h => hnwT (hP h)), h2]⟩
    refine ⟨insert e (insert w P), hHG (hH_e _ hXp (mem_insert_self _ _)), ?_⟩
    ext j; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hjT, rfl | rfl | hjP⟩
      · exact (hneT hjT).elim
      · exact (hnwT hjT).elim
      · exact hjP
    · intro hjP; exact ⟨hP hjP, Or.inr (Or.inr hjP)⟩
  · have hPe := eq_of_subset_of_card_le hP (by omega); rw [hPe]
    have hXp : insert e T ∈ U.powersetCard 4 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨heU, hTU⟩, by rw [card_insert_of_notMem hneT, hTc]⟩
    refine ⟨insert e T, hHG (hH_e _ hXp (mem_insert_self _ _)), ?_⟩
    ext j; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hjT, _⟩; exact hjT
    · intro hjT; exact ⟨hjT, Or.inr hjT⟩

/-- Every VC-2 antichain of size 20 on 7 points with member sizes ≥ 3 is either
contained in the 5-layer or has all member sizes in `{3, 4}`. -/
private theorem seven_twenty_five_or_interior {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hQ : Q.card = 7) (hused : usedPoints F = Q)
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hF20 : F.card = 20) :
    F ⊆ Q.powersetCard 5 ∨ (∀ A ∈ F, A.card = 3 ∨ A.card = 4) := by
  have hle5 := card_le_five_of_seven_twenty hQ hused hac hv hl (by omega)
  have hsubF : ∀ A ∈ F, A ⊆ Q := fun A hA => (in_used hA).trans hused.le
  let G := F.image (Q \ ·)
  have hG_card : G.card = 20 := (compl_card hsubF).trans hF20
  have hG_ac : IsAC G := compl_ac hsubF hac
  have hG_vc : G.vcDim ≤ 2 := compl_vc hsubF hv
  have hG_234 : ∀ B ∈ G, B ⊆ Q ∧ (B.card = 2 ∨ B.card = 3 ∨ B.card = 4) := fun B hB => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    refine ⟨sdiff_subset, ?_⟩
    have hlo := hl A hA
    have hhi := hle5 A hA
    rw [card_sdiff_of_subset (hsubF A hA), hQ]
    omega
  let G2 := G.filter fun B => B.card = 2
  let H := G.filter fun B => 3 ≤ B.card
  have hpart : G2.card + H.card = 20 := by
    have he : H = G.filter fun B => ¬ B.card = 2 := by
      ext B; simp only [H, mem_filter]
      exact ⟨fun ⟨h, hc⟩ => ⟨h, by omega⟩, fun ⟨h, hn⟩ => ⟨h, by
        rcases (hG_234 B h).2 with h2 | h3 | h4 <;> omega⟩⟩
    rw [he, card_filter_add_card_filter_not (fun B : Finset α => B.card = 2), hG_card]
  by_cases hHe : H = ∅
  · left
    intro A hA
    refine mem_powersetCard.mpr ⟨hsubF A hA, ?_⟩
    have hlo := hl A hA
    have hhi := hle5 A hA
    by_contra hne5
    have hm : Q \ A ∈ H := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
      rw [card_sdiff_of_subset (hsubF A hA), hQ]; omega⟩
    rw [hHe] at hm; exact notMem_empty _ hm
  have hH_ne : H.Nonempty := nonempty_iff_ne_empty.mpr hHe
  have hH_ac : IsAC H := hG_ac.subfamily (filter_subset _ _)
  have hH_vc : H.vcDim ≤ 2 := subfamily_vc hG_vc (filter_subset _ _)
  have hH_l : Large 2 H := fun B hB => (mem_filter.mp hB).2
  have hG2_sub : G2 ⊆ Q.powersetCard 2 := fun B hB =>
    mem_powersetCard.mpr ⟨(hG_234 B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
  have hHsh_sub : shadow 2 H ⊆ Q.powersetCard 2 := fun E hE => by
    obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
    exact mem_powersetCard.mpr ⟨hEB.trans (hG_234 B (mem_filter.mp hB).1).1, hEc⟩
  have hdisj : Disjoint G2 (shadow 2 H) := disjoint_left.mpr fun E h2 h3 => by
    obtain ⟨_, B, hB, hEB⟩ := mem_shadow.mp h3
    have hEq := hG_ac _ (mem_filter.mp h2).1 _ (mem_filter.mp hB).1 hEB
    have h1 := (mem_filter.mp h2).2
    have h2' := (mem_filter.mp hB).2
    rw [hEq] at h1; omega
  have hsum21 : G2.card + (shadow 2 H).card ≤ 21 := by
    have := card_le_card (union_subset hG2_sub hHsh_sub)
    rwa [card_union_of_disjoint hdisj, card_powersetCard, hQ,
      show Nat.choose 7 2 = 21 by decide] at this
  have hH_gap : (shadow 2 H).card ≤ H.card + 1 := by omega
  let U := usedPoints H
  have hUQ : U ⊆ Q := fun j hj => by
    obtain ⟨B, hB, hjB⟩ := mem_used.mp hj
    exact (hG_234 B (mem_filter.mp hB).1).1 hjB
  have hU5 : 5 ≤ U.card := by
    by_contra! hlt
    exact hH_gap.not_gt (four_gap hH_ac hH_l hH_ne (Nat.lt_succ_iff.mp hlt))
  have hU_le7 : U.card ≤ 7 := hQ ▸ card_le_card hUQ
  have hH_comp := seven_complete hH_ac hH_vc hH_l hH_gap hU_le7
  have hH_sh_eq : shadow 2 H = U.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, B, hB, hEB⟩; exact ⟨hEB.trans (in_used hB), hc⟩
    · rintro ⟨hEU, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, B, hB, hxB, hyB⟩ := mem_nbr.mp (hH_comp x (hEU hx) y (hEU hy) hxy.symm)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])
      exact ⟨hEc, B, hB, hE_eq ▸ insert_subset_iff.mpr ⟨hxB, singleton_subset_iff.mpr hyB⟩⟩
  by_cases hU7 : U.card = 7
  · right
    have hUeq : U = Q := eq_of_subset_of_card_le hUQ (by omega)
    have hsh21 : (shadow 2 H).card = 21 := by
      rw [hH_sh_eq, hUeq, card_powersetCard, hQ]; decide
    have hG2_0 : G2.card = 0 := by omega
    intro A hA
    have hlo := hl A hA
    have hhi := hle5 A hA
    by_contra hnot
    have hA5 : A.card = 5 := by omega
    have hm : Q \ A ∈ G2 := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
      rw [card_sdiff_of_subset (hsubF A hA), hQ, hA5]⟩
    have := card_pos.mpr ⟨Q \ A, hm⟩
    omega
  exfalso
  have hU_le6 : U.card ≤ 6 := by omega
  have hclass := six_gap_one_classify hH_ne hH_ac hH_vc hH_l hH_gap hU_le6
  have hpair_form : ∀ E ∈ G2, ¬ E ⊆ U := fun E hE hsU =>
    disjoint_left.mp hdisj hE (hH_sh_eq.symm ▸ mem_powersetCard.mpr ⟨hsU, (mem_filter.mp hE).2⟩)
  by_cases hU5_eq : U.card = 5
  · have hsh10 : (shadow 2 H).card = 10 := by
      rw [hH_sh_eq, card_powersetCard, hU5_eq]; decide
    have hH_ge9 : 9 ≤ H.card := by omega
    have hG2_le11 : G2.card ≤ 11 := by omega
    have hH_subU : H ⊆ U.powersetCard 3 := by
      rcases hclass with ⟨r, V, hr, hvr, hHeq⟩ | ⟨r, X, hr, hvr, _, hHeq⟩
      · have hVU : V = U := by
          have : usedPoints H = V := by
            ext x; simp only [mem_used, hHeq, mem_powersetCard]
            constructor
            · rintro ⟨B, ⟨hBV, _⟩, hxB⟩; exact hBV hxB
            · intro hxV
              obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((V.erase x).powersetCard (r - 1)).card by
                rw [card_powersetCard, show (V.erase x).card = r + 1 by
                  have := card_erase_add_one hxV; omega]
                exact Nat.choose_pos (by omega))
              have hRp := mem_powersetCard.mp hR
              exact ⟨insert x R, ⟨insert_subset_iff.mpr ⟨hxV, hRp.1.trans (erase_subset _ _)⟩, by
                rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
                mem_insert_self _ _⟩
          exact this.symm
        have hr3 : r = 3 := by rw [hVU] at hvr; omega
        rw [hHeq, hVU, hr3]
      · have hr3 : r = 3 := by change U.card = r + 2 at hvr; omega
        rw [hHeq, hr3]; exact sdiff_subset
    have hH_le10 : H.card ≤ 10 := (card_le_card hH_subU).trans
      (by rw [card_powersetCard, hU5_eq]; decide)
    have hG2_ge10 : 10 ≤ G2.card := by omega
    by_cases hH10 : H.card = 10
    · have hH_eq : H = U.powersetCard 3 := eq_of_subset_of_card_le hH_subU
        (by rw [card_powersetCard, hU5_eq, hH10]; decide)
      have hQU2 : (Q \ U).card = 2 := by rw [card_sdiff_of_subset hUQ, hQ, hU5_eq]
      have hcross : (G2 \ {Q \ U}).Nonempty :=
        card_pos.mp (by
          have := card_sdiff_add_card_inter G2 {Q \ U}
          have := card_le_card (inter_subset_right (s₁ := G2) (s₂ := {Q \ U}))
          rw [card_singleton] at this; omega)
      obtain ⟨E, hE⟩ := hcross
      obtain ⟨hEG2, hEne⟩ := mem_sdiff.mp hE
      obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp (hG2_sub hEG2)
      obtain ⟨y, hyE, hnyU⟩ := not_subset.mp (hpair_form E hEG2)
      obtain ⟨e, he⟩ := card_eq_one.mp (show (E.erase y).card = 1 by
        have := card_erase_add_one hyE; omega)
      have hem : e ∈ E.erase y := he ▸ mem_singleton_self e
      have heU : e ∈ U := by
        by_contra hneU
        have hsub : E ⊆ Q \ U := fun j hj => by
          rw [← insert_erase hyE, he] at hj
          rcases mem_insert.mp hj with rfl | hje
          · exact mem_sdiff.mpr ⟨hEQ hyE, hnyU⟩
          · rw [mem_singleton.mp hje]; exact mem_sdiff.mpr ⟨hEQ (mem_of_mem_erase hem), hneU⟩
        exact hEne (mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [hEc, hQU2])))
      have hye_eq : ({y, e} : Finset α) = E := by rw [← insert_erase hyE, he]
      obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (show 3 ≤ (U.erase e).card by
        have := card_erase_add_one heU; omega)
      have hsh := shatter_of_p2_and_p3_seven hU5_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
        (hye_eq.symm ▸ hEG2) hTsub hTc
        (hH_eq.symm ▸ mem_powersetCard.mpr ⟨hTsub.trans (erase_subset _ _), hTc⟩)
        (fun X hXp _ => by change X ∈ H; rw [hH_eq]; exact hXp)
      have := hsh.card_le_vcDim.trans hG_vc; omega
    · have hH9 : H.card = 9 := by omega
      have hG2_11 : G2.card = 11 := by omega
      have hG2_eq : G2 = Q.powersetCard 2 \ U.powersetCard 2 := eq_of_subset_of_card_le
        (fun E hE => mem_sdiff.mpr ⟨hG2_sub hE, fun hEU =>
          hpair_form E hE (mem_powersetCard.mp hEU).1⟩)
        (by
          have := card_sdiff_add_card_eq_card (powersetCard_mono (n := 2) hUQ)
          rw [card_powersetCard, card_powersetCard, hQ, hU5_eq,
            show Nat.choose 7 2 = 21 by decide, show Nat.choose 5 2 = 10 by decide] at this
          omega)
      have hmiss : (U.powersetCard 3 \ H).card = 1 := by
        have := card_sdiff_add_card_eq_card hH_subU
        rw [card_powersetCard, hU5_eq, show Nat.choose 5 3 = 10 by decide] at this; omega
      obtain ⟨X', hX'eq⟩ := card_eq_one.mp hmiss
      have hX'p : X' ∈ U.powersetCard 3 :=
        (mem_sdiff.mp (hX'eq.symm ▸ mem_singleton_self X')).1
      obtain ⟨hX'U, hX'c⟩ := mem_powersetCard.mp hX'p
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (U \ X').card by
        rw [card_sdiff_of_subset hX'U, hU5_eq, hX'c]; decide)
      have heU : e ∈ U := (mem_sdiff.mp he).1
      have hneX' : e ∉ X' := (mem_sdiff.mp he).2
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Q \ U).card by
        rw [card_sdiff_of_subset hUQ, hQ, hU5_eq]; decide)
      have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
      have hnyU : y ∉ U := (mem_sdiff.mp hy).2
      have hye_ne : y ≠ e := fun eq => hnyU (eq ▸ heU)
      have hye_in : ({y, e} : Finset α) ∈ G2 := by
        rw [hG2_eq]
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hyQ, singleton_subset_iff.mpr (hUQ heU)⟩, card_pair hye_ne⟩,
          fun h => hnyU ((mem_powersetCard.mp h).1 (mem_insert_self _ _))⟩
      have hH_e : ∀ X ∈ U.powersetCard 3, e ∈ X → X ∈ H := fun X hXp heX => by
        by_contra hnH
        have : X ∈ U.powersetCard 3 \ H := mem_sdiff.mpr ⟨hXp, hnH⟩
        rw [hX'eq, mem_singleton] at this
        exact hneX' (this ▸ heX)
      obtain ⟨T, hTne⟩ := card_pos.mp (show 0 < ((U.erase e).powersetCard 3 \ {X'}).card by
        have := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr
          (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hX'U, hneX'⟩, hX'c⟩) :
          ({X'} : Finset (Finset α)) ⊆ (U.erase e).powersetCard 3)
        rw [card_singleton, card_powersetCard,
          show (U.erase e).card = 4 by have := card_erase_add_one heU; omega,
          show Nat.choose 4 3 = 4 by decide] at this
        omega)
      obtain ⟨hTp, hTne'⟩ := mem_sdiff.mp hTne
      obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hTp
      have hTH : T ∈ H := by
        by_contra hnH
        have : T ∈ U.powersetCard 3 \ H := mem_sdiff.mpr
          ⟨mem_powersetCard.mpr ⟨hTsub.trans (erase_subset _ _), hTc⟩, hnH⟩
        rw [hX'eq, mem_singleton] at this
        exact hTne' (mem_singleton.mpr this)
      have hsh := shatter_of_p2_and_p3_seven hU5_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
        hye_in hTsub hTc hTH hH_e
      have := hsh.card_le_vcDim.trans hG_vc; omega
  · have hU6_eq : U.card = 6 := by omega
    have hsh15 : (shadow 2 H).card = 15 := by
      rw [hH_sh_eq, card_powersetCard, hU6_eq]; decide
    have hH_ge14 : 14 ≤ H.card := by omega
    have hG2_le6 : G2.card ≤ 6 := by omega
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp (show (Q \ U).card = 1 by
      rw [card_sdiff_of_subset hUQ, hQ, hU6_eq])
    have hyQ : y ∈ Q := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).1
    have hnyU : y ∉ U := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).2
    have hG2_sub_y : G2 ⊆ U.image (fun e => ({y, e} : Finset α)) := fun E hE => by
      obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp (hG2_sub hE)
      obtain ⟨z, hzE, hznU⟩ := not_subset.mp (hpair_form E hE)
      have hzy : z = y := mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hEQ hzE, hznU⟩)
      rw [hzy] at hzE
      obtain ⟨e, he⟩ := card_eq_one.mp (show (E.erase y).card = 1 by
        have := card_erase_add_one hzE; omega)
      have hem : e ∈ E.erase y := he ▸ mem_singleton_self e
      have heU : e ∈ U := by
        by_contra hneU
        have : e ∈ Q \ U := mem_sdiff.mpr ⟨hEQ (mem_of_mem_erase hem), hneU⟩
        rw [hy_eq, mem_singleton] at this; exact (mem_erase.mp hem).1 this
      exact mem_image.mpr ⟨e, heU, by rw [← insert_erase hzE, he]⟩
    have hH_subU : H ⊆ U.powersetCard 4 := by
      rcases hclass with ⟨r, V, hr, hvr, hHeq⟩ | ⟨r, X, hr, hvr, _, hHeq⟩
      · have hVU : V = U := by
          ext x; simp only [U, mem_used, hHeq, mem_powersetCard]
          constructor
          · intro hxV
            obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((V.erase x).powersetCard (r - 1)).card by
              rw [card_powersetCard, show (V.erase x).card = r + 1 by
                have := card_erase_add_one hxV; omega]
              exact Nat.choose_pos (by omega))
            have hRp := mem_powersetCard.mp hR
            exact ⟨insert x R, ⟨insert_subset_iff.mpr ⟨hxV, hRp.1.trans (erase_subset _ _)⟩, by
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
              mem_insert_self _ _⟩
          · rintro ⟨B, ⟨hBV, _⟩, hxB⟩; exact hBV hxB
        have hr4 : r = 4 := by rw [hVU] at hvr; omega
        rw [hHeq, hVU, hr4]
      · have hr4 : r = 4 := by change U.card = r + 2 at hvr; omega
        rw [hHeq, hr4]; exact sdiff_subset
    have hH_le15 : H.card ≤ 15 := (card_le_card hH_subU).trans
      (by rw [card_powersetCard, hU6_eq]; decide)
    have hG2_ge5 : 5 ≤ G2.card := by omega
    by_cases hH15 : H.card = 15
    · have hH_eq : H = U.powersetCard 4 := eq_of_subset_of_card_le hH_subU
        (by rw [card_powersetCard, hU6_eq, hH15]; decide)
      obtain ⟨E, hE⟩ := card_pos.mp (by omega : 0 < G2.card)
      obtain ⟨e, heU, rfl⟩ := mem_image.mp (hG2_sub_y hE)
      obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (show 3 ≤ (U.erase e).card by
        have := card_erase_add_one heU; omega)
      have hsh := shatter_of_p2_and_p4_seven hU6_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
        hE hTsub hTc (fun X hXp _ => by change X ∈ H; rw [hH_eq]; exact hXp)
      have := hsh.card_le_vcDim.trans hG_vc; omega
    · have hH14 : H.card = 14 := by omega
      have hG2_6 : G2.card = 6 := by omega
      have hG2_eq : G2 = U.image (fun e => ({y, e} : Finset α)) := eq_of_subset_of_card_le
        hG2_sub_y (card_image_le.trans (by omega))
      have hmiss : (U.powersetCard 4 \ H).card = 1 := by
        have := card_sdiff_add_card_eq_card hH_subU
        rw [card_powersetCard, hU6_eq, show Nat.choose 6 4 = 15 by decide] at this; omega
      obtain ⟨X', hX'eq⟩ := card_eq_one.mp hmiss
      have hX'p : X' ∈ U.powersetCard 4 :=
        (mem_sdiff.mp (hX'eq.symm ▸ mem_singleton_self X')).1
      obtain ⟨hX'U, hX'c⟩ := mem_powersetCard.mp hX'p
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (U \ X').card by
        rw [card_sdiff_of_subset hX'U, hU6_eq, hX'c]; decide)
      have heU : e ∈ U := (mem_sdiff.mp he).1
      have hneX' : e ∉ X' := (mem_sdiff.mp he).2
      have hH_e : ∀ X ∈ U.powersetCard 4, e ∈ X → X ∈ H := fun X hXp heX => by
        by_contra hnH
        have : X ∈ U.powersetCard 4 \ H := mem_sdiff.mpr ⟨hXp, hnH⟩
        rw [hX'eq, mem_singleton] at this
        exact hneX' (this ▸ heX)
      obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (show 3 ≤ (U.erase e).card by
        have := card_erase_add_one heU; omega)
      have hsh := shatter_of_p2_and_p4_seven hU6_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
        (hG2_eq.symm ▸ mem_image_of_mem _ heU) hTsub hTc hH_e
      have := hsh.card_le_vcDim.trans hG_vc; omega

private theorem vc_card_le_sum {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Z : Finset α} {d : ℕ}
    (hsub : ∀ A ∈ F, A ⊆ Z) (hv : F.vcDim ≤ d) :
    F.card ≤ ∑ k ∈ range (d + 1), Z.card.choose k := by
  have hsh : F.shatterer ⊆ (range (d + 1)).biUnion (Z.powersetCard ·) := fun S hS => by
    have hs := mem_shatterer.mp hS
    obtain ⟨A, hA, hSA⟩ := hs.exists_superset
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (by have := hs.card_le_vcDim.trans hv; omega),
      mem_powersetCard.mpr ⟨hSA.trans (hsub A hA), rfl⟩⟩
  refine (card_le_card_shatterer F).trans ((card_le_card hsh).trans (card_biUnion_le.trans ?_))
  exact sum_le_sum fun k _ => (card_powersetCard k Z).le

private theorem twins_le_four {α : Type*} [DecidableEq α] [Fintype α]
    {T : Finset (Finset α)} {Z : Finset α}
    (hZ : Z.card = 5) (hsub : ∀ S ∈ T, S ⊆ Z ∧ (S.card = 2 ∨ S.card = 3))
    (hac : IsAC T) (hv : T.vcDim ≤ 1) : T.card ≤ 4 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hl : Large 1 T := fun S hS => by rcases (hsub S hS).2 with h2 | h3 <;> omega
  have hsh_sub : shadow 1 T ⊆ Z.powersetCard 1 := fun E hE => by
    obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
    exact mem_powersetCard.mpr ⟨hES.trans (hsub S hS).1, hEc⟩
  have hsh_le : (shadow 1 T).card ≤ 5 :=
    (card_le_card hsh_sub).trans (by rw [card_powersetCard, hZ]; decide)
  obtain ⟨hle, hiff⟩ := noGap_shadow (d := 1) le_rfl hne hac hv hl (fun S μ h => by
    have := card_pos.mpr h.1; have := h.2.1; omega)
  by_contra! h5
  have hEq : T.card = (shadow 1 T).card := by omega
  obtain ⟨r, Q', _, hq, hTeq⟩ := hiff.mp hEq
  have hTc : T.card = r + 1 := by
    rw [hTeq, card_powersetCard, hq, ← Nat.choose_symm (by omega : r ≤ r + 1),
      show r + 1 - r = 1 by omega, Nat.choose_one_right]
  obtain ⟨A, hA⟩ := hne
  have hAr : A.card = r := (mem_powersetCard.mp (hTeq ▸ hA)).2
  rcases (hsub A hA).2 with h2 | h3 <;> omega

private theorem pair_not_vc1_of_four {α : Type*} [DecidableEq α]
    {E : Finset (Finset α)} {x y : α} (hxy : x ≠ y)
    {s0 sx sy sxy : Finset α}
    (h0m : s0 ∈ E) (h0 : s0 ∩ {x, y} = ∅)
    (hxm : sx ∈ E) (hx : sx ∩ {x, y} = {x})
    (hym : sy ∈ E) (hy : sy ∩ {x, y} = {y})
    (hxym : sxy ∈ E) (hxy' : sxy ∩ {x, y} = {x, y})
    (hv : E.vcDim ≤ 1) : False := by
  have hsh : E.Shatters {x, y} := fun S hS => by
    have hle : S.card ≤ 2 := (card_le_card hS).trans (card_pair hxy).le
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [card_eq_zero.mp hc0]; exact ⟨s0, h0m, by rwa [inter_comm]⟩
    · obtain ⟨z, rfl⟩ := card_eq_one.mp hc1
      rcases mem_insert.mp (singleton_subset_iff.mp hS) with rfl | hzy
      · exact ⟨sx, hxm, by rwa [inter_comm]⟩
      · rw [mem_singleton.mp hzy]; exact ⟨sy, hym, by rwa [inter_comm]⟩
    · rw [eq_of_subset_of_card_le hS (by rw [card_pair hxy]; omega)]
      exact ⟨sxy, hxym, by rwa [inter_comm]⟩
  have := hsh.card_le_vcDim.trans hv
  rw [card_pair hxy] at this; omega

private theorem vc1_graph_four_le_three {α : Type*} [DecidableEq α]
    {E : Finset (Finset α)} {Y : Finset α}
    (hY : Y.card = 4) (hE : E ⊆ Y.powersetCard 2) (hv : E.vcDim ≤ 1) :
    E.card ≤ 3 := by
  by_contra! h4
  let M := Y.powersetCard 2 \ E
  have hMc : M.card ≤ 2 := by
    have := card_sdiff_add_card_eq_card hE
    rw [card_powersetCard, hY, show Nat.choose 4 2 = 6 by decide] at this
    change (Y.powersetCard 2 \ E).card ≤ 2; omega
  have hmemE (p q : α) (hp : p ∈ Y) (hq : q ∈ Y) (hpq : p ≠ q)
      (hnot : ({p, q} : Finset α) ∉ M) : ({p, q} : Finset α) ∈ E := by
    by_contra hnE
    exact hnot (mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩, card_pair hpq⟩, hnE⟩)
  have hkill_star (a b c d : α) (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hd : d ∈ Y)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hsub : ∀ e ∈ M, e = {a, b} ∨ e = {a, c}) : False := by
    have hne (p q : α) (h1 : ({p, q} : Finset α) ≠ {a, b}) (h2 : ({p, q} : Finset α) ≠ {a, c}) :
        ({p, q} : Finset α) ∉ M := fun hm => (hsub _ hm).elim h1 h2
    have hm1 := hmemE a d ha hd had (hne a d
      (fun e => had (by
        have hm : d ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact ((mem_insert.mp hm).elim (fun h => (had h.symm).elim)
          (fun h => (hbd (mem_singleton.mp h).symm).elim))))
      (fun e => by
        have hm : d ∈ ({a, c} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact (mem_insert.mp hm).elim (fun h => had h.symm)
          (fun h => hcd (mem_singleton.mp h).symm)))
    have hm2 := hmemE b d hb hd hbd (hne b d
      (fun e => by
        have hm : d ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact (mem_insert.mp hm).elim (fun h => had h.symm)
          (fun h => hbd (mem_singleton.mp h).symm))
      (fun e => by
        have hm : d ∈ ({a, c} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact (mem_insert.mp hm).elim (fun h => had h.symm)
          (fun h => hcd (mem_singleton.mp h).symm)))
    have hm3 := hmemE c d hc hd hcd (hne c d
      (fun e => by
        have hm : d ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact (mem_insert.mp hm).elim (fun h => had h.symm)
          (fun h => hbd (mem_singleton.mp h).symm))
      (fun e => by
        have hm : d ∈ ({a, c} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
        exact (mem_insert.mp hm).elim (fun h => had h.symm)
          (fun h => hcd (mem_singleton.mp h).symm)))
    have hm4 := hmemE b c hb hc hbc (hne b c
      (fun e => by
        have hm : c ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self c)
        exact (mem_insert.mp hm).elim (fun h => hac h.symm)
          (fun h => hbc (mem_singleton.mp h).symm))
      (fun e => by
        have hm : b ∈ ({a, c} : Finset α) := e ▸ mem_insert_self b _
        exact (mem_insert.mp hm).elim (fun h => hab h.symm)
          (fun h => hbc (mem_singleton.mp h))))
    exact pair_not_vc1_of_four hbc hm1
      (by ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all)
      hm2
      (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩)
      hm3
      (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all
          · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩)
      hm4
      (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · intro h; exact ⟨h, h⟩) hv
  have hM_cases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hM_cases with h0 | h1 | h2
  · have hMe := card_eq_zero.mp h0
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Y.card)
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (Y.erase a).card by
      have := card_erase_add_one ha; omega)
    have hba := (mem_erase.mp hb).1; have hbY := mem_of_mem_erase hb
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((Y.erase a).erase b).card by
      have := card_erase_add_one ha; have := card_erase_add_one hb; omega)
    have hcb := (mem_erase.mp hc).1
    have hca := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcY := mem_of_mem_erase (mem_erase.mp hc).2
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (((Y.erase a).erase b).erase c).card by
      have := card_erase_add_one ha; have := card_erase_add_one hb
      have := card_erase_add_one hc; omega)
    have hdc := (mem_erase.mp hd).1
    have hdb := (mem_erase.mp (mem_erase.mp hd).2).1
    have hda := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have hdY := mem_of_mem_erase (mem_erase.mp (mem_erase.mp hd).2).2
    exact hkill_star a b c d ha hbY hcY hdY hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm
      (fun e he => by rw [hMe] at he; exact (notMem_empty _ he).elim)
  · obtain ⟨e1, he1eq⟩ := card_eq_one.mp h1
    have he1p := mem_powersetCard.mp (mem_sdiff.mp (he1eq.symm ▸ mem_singleton_self e1)).1
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [he1p.2]; decide : 1 < e1.card)
    have he1 : e1 = {a, b} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
      (by rw [card_pair hab, he1p.2])).symm
    have haY := he1p.1 ha; have hbY := he1p.1 hb
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((Y.erase a).erase b).card by
      have := card_erase_add_one haY
      have := card_erase_add_one (mem_erase.mpr ⟨hab.symm, hbY⟩); omega)
    have hcb := (mem_erase.mp hc).1
    have hca := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcY := mem_of_mem_erase (mem_erase.mp hc).2
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (((Y.erase a).erase b).erase c).card by
      have := card_erase_add_one haY
      have := card_erase_add_one (mem_erase.mpr ⟨hab.symm, hbY⟩)
      have := card_erase_add_one hc; omega)
    have hdc := (mem_erase.mp hd).1
    have hdb := (mem_erase.mp (mem_erase.mp hd).2).1
    have hda := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have hdY := mem_of_mem_erase (mem_erase.mp (mem_erase.mp hd).2).2
    exact hkill_star a b c d haY hbY hcY hdY hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm
      (fun e he => Or.inl (by rw [he1eq, mem_singleton] at he; exact he.trans he1))
  · obtain ⟨e1, he1, e2, he2, hne12⟩ := one_lt_card.mp (by omega : 1 < M.card)
    have hMeq : M = {e1, e2} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨he1, singleton_subset_iff.mpr he2⟩)
      (by rw [card_pair hne12, h2])).symm
    have h1p := mem_powersetCard.mp (mem_sdiff.mp he1).1
    have h2p := mem_powersetCard.mp (mem_sdiff.mp he2).1
    by_cases hdisj : Disjoint e1 e2
    · obtain ⟨a, ha1, b, hb1, hab⟩ := one_lt_card.mp (by rw [h1p.2]; decide : 1 < e1.card)
      obtain ⟨c, hc2, d, hd2, hcd⟩ := one_lt_card.mp (by rw [h2p.2]; decide : 1 < e2.card)
      have he1_eq : e1 = {a, b} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨ha1, singleton_subset_iff.mpr hb1⟩)
        (by rw [card_pair hab, h1p.2])).symm
      have he2_eq : e2 = {c, d} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hc2, singleton_subset_iff.mpr hd2⟩)
        (by rw [card_pair hcd, h2p.2])).symm
      have hac : a ≠ c := fun e => disjoint_left.mp hdisj ha1 (e ▸ hc2)
      have had : a ≠ d := fun e => disjoint_left.mp hdisj ha1 (e ▸ hd2)
      have hbc : b ≠ c := fun e => disjoint_left.mp hdisj hb1 (e ▸ hc2)
      have hbd : b ≠ d := fun e => disjoint_left.mp hdisj hb1 (e ▸ hd2)
      have hnot (p q : α) (h1 : ({p, q} : Finset α) ≠ {a, b})
          (h2 : ({p, q} : Finset α) ≠ {c, d}) : ({p, q} : Finset α) ∉ M := fun hm => by
        rw [hMeq] at hm
        exact (mem_insert.mp hm).elim (fun e => h1 (e.trans he1_eq))
          (fun e => h2 ((mem_singleton.mp e).trans he2_eq))
      have hm1 := hmemE b d (h1p.1 hb1) (h2p.1 hd2) hbd (hnot b d
        (fun e => by
          have hm : d ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
          exact (mem_insert.mp hm).elim (fun h => had h.symm)
            (fun h => hbd (mem_singleton.mp h).symm))
        (fun e => by
          have hm : b ∈ ({c, d} : Finset α) := e ▸ mem_insert_self b _
          exact (mem_insert.mp hm).elim (fun h => hbc h)
            (fun h => hbd (mem_singleton.mp h))))
      have hm2 := hmemE a d (h1p.1 ha1) (h2p.1 hd2) had (hnot a d
        (fun e => by
          have hm : d ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self d)
          exact (mem_insert.mp hm).elim (fun h => had h.symm)
            (fun h => hbd (mem_singleton.mp h).symm))
        (fun e => by
          have hm : a ∈ ({c, d} : Finset α) := e ▸ mem_insert_self a _
          exact (mem_insert.mp hm).elim (fun h => hac h)
            (fun h => had (mem_singleton.mp h))))
      have hm3 := hmemE b c (h1p.1 hb1) (h2p.1 hc2) hbc (hnot b c
        (fun e => by
          have hm : c ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self c)
          exact (mem_insert.mp hm).elim (fun h => hac h.symm)
            (fun h => hbc (mem_singleton.mp h).symm))
        (fun e => by
          have hm : b ∈ ({c, d} : Finset α) := e ▸ mem_insert_self b _
          exact (mem_insert.mp hm).elim (fun h => hbc h)
            (fun h => hbd (mem_singleton.mp h))))
      have hm4 := hmemE a c (h1p.1 ha1) (h2p.1 hc2) hac (hnot a c
        (fun e => by
          have hm : c ∈ ({a, b} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self c)
          exact (mem_insert.mp hm).elim (fun h => hac h.symm)
            (fun h => hbc (mem_singleton.mp h).symm))
        (fun e => by
          have hm : a ∈ ({c, d} : Finset α) := e ▸ mem_insert_self a _
          exact (mem_insert.mp hm).elim (fun h => hac h)
            (fun h => had (mem_singleton.mp h))))
      exact pair_not_vc1_of_four hac hm1
        (by ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all)
        hm2
        (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩)
        hm3
        (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hj1 | hj1, hj2 | hj2⟩ <;> simp_all
            · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩)
        hm4
        (by ext j; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨h, _⟩; exact h
            · intro h; exact ⟨h, h⟩) hv
    · obtain ⟨a, ha1, ha2⟩ := not_disjoint_iff.mp hdisj
      obtain ⟨b, hb⟩ := card_eq_one.mp (show (e1.erase a).card = 1 by
        have := card_erase_add_one ha1; omega)
      obtain ⟨c, hc⟩ := card_eq_one.mp (show (e2.erase a).card = 1 by
        have := card_erase_add_one ha2; omega)
      have hbm : b ∈ e1.erase a := hb ▸ mem_singleton_self b
      have hcm : c ∈ e2.erase a := hc ▸ mem_singleton_self c
      have hba : b ≠ a := (mem_erase.mp hbm).1
      have hca : c ≠ a := (mem_erase.mp hcm).1
      have he1_eq : e1 = {a, b} := by rw [← insert_erase ha1, hb]
      have he2_eq : e2 = {a, c} := by rw [← insert_erase ha2, hc]
      have hbc : b ≠ c := fun e => hne12 (by rw [he1_eq, he2_eq, e])
      have haY := h1p.1 ha1
      have hbY := h1p.1 (mem_of_mem_erase hbm)
      have hcY := h2p.1 (mem_of_mem_erase hcm)
      obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (((Y.erase a).erase b).erase c).card by
        have := card_erase_add_one haY
        have := card_erase_add_one (mem_erase.mpr ⟨hba, hbY⟩)
        have := card_erase_add_one (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hca, hcY⟩⟩)
        omega)
      have hdc := (mem_erase.mp hd).1
      have hdb := (mem_erase.mp (mem_erase.mp hd).2).1
      have hda := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
      have hdY := mem_of_mem_erase (mem_erase.mp (mem_erase.mp hd).2).2
      exact hkill_star a b c d haY hbY hcY hdY hba.symm hca.symm hda.symm hbc hdb.symm hdc.symm
        (fun e he => by
          rw [hMeq] at he
          exact (mem_insert.mp he).imp (·.trans he1_eq) (fun h => (mem_singleton.mp h).trans he2_eq))

private theorem interior_seven_x_lb {α : Type*} [DecidableEq α] [Fintype α]
    {F0 : Finset (Finset α)} {Z : Finset α}
    (hZc : Z.card = 5)
    (hF0_sub : ∀ S ∈ F0, S ⊆ Z ∧ 1 ≤ S.card ∧ S.card ≤ 4)
    (hF0_vc : F0.vcDim ≤ 2) (hF0_16 : F0.card = 16)
    {x : α} (hxZ : x ∈ Z) :
    2 ≤ ((double x F0).filter fun S => S.card = 1 ∨ S.card = 3).card := by
  let Y := Z.erase x
  have hYc : Y.card = 4 := by
    have := card_erase_add_one hxZ; change (Z.erase x).card = 4; omega
  have hpx_sub : ∀ S ∈ project x F0, S ⊆ Y := fun S hS => by
    obtain ⟨hnx, h1 | h1⟩ := mem_project.mp hS
    · exact subset_erase.mpr ⟨(hF0_sub S h1).1, hnx⟩
    · exact subset_erase.mpr ⟨(subset_insert x S).trans (hF0_sub _ h1).1, hnx⟩
  have hdx_sub : ∀ S ∈ double x F0, S ⊆ Y ∧ 1 ≤ S.card ∧ S.card ≤ 3 := fun S hS => by
    obtain ⟨hnx, h1, h2⟩ := mem_double.mp hS
    have hc2 := (hF0_sub _ h2).2.2
    rw [card_insert_of_notMem hnx] at hc2
    exact ⟨subset_erase.mpr ⟨(hF0_sub S h1).1, hnx⟩, (hF0_sub S h1).2.1, by omega⟩
  have hpx_le11 : (project x F0).card ≤ 11 :=
    (vc_card_le_sum hpx_sub (project_vc hF0_vc x)).trans (by rw [hYc]; decide)
  have hdx_le5 : (double x F0).card ≤ 5 :=
    (vc_card_le_sum (fun S hS => (hdx_sub S hS).1) (double_vc hF0_vc x)).trans
      (by rw [hYc]; decide)
  have hsec := section_count x F0
  have hdx_5 : (double x F0).card = 5 := by omega
  have hdx2_le3 : ((double x F0).filter fun S => S.card = 2).card ≤ 3 :=
    vc1_graph_four_le_three hYc
      (fun S hS => mem_powersetCard.mpr
        ⟨(hdx_sub S (mem_filter.mp hS).1).1, (mem_filter.mp hS).2⟩)
      (subfamily_vc (double_vc hF0_vc x) (filter_subset _ _))
  have hpart := card_filter_add_card_filter_not (s := double x F0)
    (fun S : Finset α => S.card = 2)
  have heq : (double x F0).filter (fun S => ¬ S.card = 2) =
      (double x F0).filter (fun S => S.card = 1 ∨ S.card = 3) := by
    ext S; simp only [mem_filter]
    exact ⟨fun ⟨hS, hn⟩ => ⟨hS, by have := (hdx_sub S hS).2; omega⟩,
      fun ⟨hS, ho⟩ => ⟨hS, by rcases ho with h1 | h3 <;> omega⟩⟩
  rw [heq] at hpart
  omega

private theorem interior_seven_pair_lb {α : Type*} [DecidableEq α] [Fintype α]
    {G : Finset (Finset α)} {Q E : Finset α}
    (hQ : Q.card = 7) (hsub : ∀ A ∈ G, A ⊆ Q ∧ (A.card = 3 ∨ A.card = 4))
    (hac : IsAC G) (hv : G.vcDim ≤ 2) (hG20 : G.card = 20)
    (hEp : E ∈ Q.powersetCard 2) :
    3 ≤ ((G.filter fun A => A.card = 3).filter (E ⊆ ·)).card +
        ((G.filter fun A => A.card = 4).filter (Disjoint E ·)).card := by
  let G3 := G.filter fun A => A.card = 3
  let G4 := G.filter fun A => A.card = 4
  obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp hEp
  obtain ⟨u, huE, v, hvE, huv⟩ := one_lt_card.mp (by rw [hEc]; decide : 1 < E.card)
  have hE_eq : E = {u, v} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨huE, singleton_subset_iff.mpr hvE⟩)
    (by rw [card_pair huv, hEc])).symm
  let Z := Q \ E
  have hZc : Z.card = 5 := by rw [card_sdiff_of_subset hEQ, hQ, hEc]
  let F0 := cut u v G
  let T := twins u v G
  have hT_sub : ∀ S ∈ T, S ⊆ Z ∧ (S.card = 2 ∨ S.card = 3) := fun S hS => by
    obtain ⟨hnu, hnv, h1, _, _⟩ := (twins_iff hac).mp hS
    refine ⟨fun j hj => mem_sdiff.mpr ⟨(hsub _ h1).1 (mem_insert_of_mem hj), ?_⟩, ?_⟩
    · rw [hE_eq]; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
      · exact hnu hj
      · exact hnv hj
    · have hc := (hsub _ h1).2
      rw [card_insert_of_notMem hnu] at hc
      omega
  have hT_le4 : T.card ≤ 4 := twins_le_four hZc hT_sub (twins_ac hac u v)
    (double_vc (project_vc hv u) v)
  have hF0_sub : ∀ S ∈ F0, S ⊆ Z ∧ 1 ≤ S.card ∧ S.card ≤ 4 := fun S hS => by
    have hnv : v ∉ S := (mem_project.mp hS).1
    have hnu : u ∉ S := by
      rcases (mem_project.mp hS).2 with h | h
      · exact (mem_project.mp h).1
      · exact fun hu => (mem_project.mp h).1 (mem_insert_of_mem hu)
    obtain ⟨A, hAG, hSc⟩ : ∃ A ∈ G, S = A \ E := by
      rcases (mem_project.mp hS).2 with h | h
      · rcases (mem_project.mp h).2 with h1 | h1
        · exact ⟨S, h1, by
            rw [hE_eq]; ext j; simp only [mem_sdiff, mem_insert, mem_singleton]
            exact ⟨fun hj => ⟨hj, fun o => o.elim (fun e => hnu (e ▸ hj))
              (fun e => hnv (e ▸ hj))⟩, And.left⟩⟩
        · exact ⟨insert u S, h1, by
            rw [hE_eq]; ext j; simp only [mem_sdiff, mem_insert, mem_singleton]
            exact ⟨fun hj => ⟨Or.inr hj, fun o => o.elim (fun e => hnu (e ▸ hj))
              (fun e => hnv (e ▸ hj))⟩, fun ⟨o, hn⟩ => o.resolve_left (fun e => hn (Or.inl e))⟩⟩
      · rcases (mem_project.mp h).2 with h1 | h1
        · exact ⟨insert v S, h1, by
            rw [hE_eq]; ext j; simp only [mem_sdiff, mem_insert, mem_singleton]
            exact ⟨fun hj => ⟨Or.inr hj, fun o => o.elim (fun e => hnu (e ▸ hj))
              (fun e => hnv (e ▸ hj))⟩, fun ⟨o, hn⟩ => o.resolve_left (fun e => hn (Or.inr e))⟩⟩
        · exact ⟨insert u (insert v S), h1, by
            rw [hE_eq]; ext j; simp only [mem_sdiff, mem_insert, mem_singleton]
            exact ⟨fun hj => ⟨Or.inr (Or.inr hj), fun o => o.elim (fun e => hnu (e ▸ hj))
              (fun e => hnv (e ▸ hj))⟩, fun ⟨o, hn⟩ => by
              rcases o with rfl | rfl | hj
              · exact (hn (Or.inl rfl)).elim
              · exact (hn (Or.inr rfl)).elim
              · exact hj⟩⟩
    have hAc := (hsub A hAG).2
    have hAQ := (hsub A hAG).1
    have hcard_lo : A.card ≤ S.card + 2 := by
      rw [hSc]
      have := card_sdiff_add_card_inter A E
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := E))
      omega
    have hcard_hi : S.card ≤ A.card := by rw [hSc]; exact card_le_card sdiff_subset
    exact ⟨hSc ▸ sdiff_subset_sdiff hAQ Subset.rfl, by omega, by omega⟩
  have hF0_vc : F0.vcDim ≤ 2 := project_vc (project_vc hv u) v
  have hF0_le16 : F0.card ≤ 16 := (vc_card_le_sum (fun S hS => (hF0_sub S hS).1) hF0_vc).trans
    (by rw [hZc]; decide)
  have hcut := cut_identity hac u v
  change F0.card + T.card = G.card at hcut
  have hF0_16 : F0.card = 16 := by omega
  have hx_lb : ∀ x ∈ Z,
      2 ≤ ((double x F0).filter fun S => S.card = 1 ∨ S.card = 3).card :=
    fun x hxZ => interior_seven_x_lb hZc hF0_sub hF0_vc hF0_16 hxZ
  let F1 := F0.filter fun S => S.card = 1
  let F4 := F0.filter fun S => S.card = 4
  have hsum1 : ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 1).card ≤ 4 * F1.card := by
    calc ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 1).card
        ≤ ∑ x ∈ Z, (F1.filter fun S => x ∉ S).card := sum_le_sum fun x _ =>
          card_le_card fun S hS => by
            obtain ⟨hSd, hSc⟩ := mem_filter.mp hS
            obtain ⟨hnx, hSF, _⟩ := mem_double.mp hSd
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSF, hSc⟩, hnx⟩
      _ = ∑ S ∈ F1, (Z.filter fun x => x ∉ S).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := Z) (t := F1) (r := fun x S => x ∉ S)
      _ = ∑ _S ∈ F1, 4 := sum_congr rfl fun S hS => by
          obtain ⟨hSF, hSc⟩ := mem_filter.mp hS
          have hSZ := (hF0_sub S hSF).1
          have heq : Z.filter (fun x => x ∉ S) = Z \ S := by
            ext x; simp only [mem_filter, mem_sdiff]
          rw [heq, card_sdiff_of_subset hSZ, hZc, hSc]
      _ = 4 * F1.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum4 : ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 3).card ≤ 4 * F4.card := by
    calc ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 3).card
        ≤ ∑ x ∈ Z, (F4.filter fun T => x ∈ T).card := sum_le_sum fun x _ =>
          card_le_card_of_injOn (insert x)
            (fun S hS => by
              obtain ⟨hSd, hSc⟩ := mem_filter.mp hS
              obtain ⟨hnx, _, hiF⟩ := mem_double.mp hSd
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨hiF,
                by rw [card_insert_of_notMem hnx, hSc]⟩, mem_insert_self _ _⟩)
            (fun S1 h1 S2 h2 he => by
              have hn1 := (mem_double.mp (mem_filter.mp h1).1).1
              have hn2 := (mem_double.mp (mem_filter.mp h2).1).1
              have := congrArg (·.erase x) he
              simpa [erase_insert hn1, erase_insert hn2] using this)
      _ = ∑ T ∈ F4, (Z.filter fun x => x ∈ T).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := Z) (t := F4) (r := fun x T => x ∈ T)
      _ = ∑ _T ∈ F4, 4 := sum_congr rfl fun T hT => by
          obtain ⟨hTF, hTc⟩ := mem_filter.mp hT
          have hTZ := (hF0_sub T hTF).1
          have heq : Z.filter (fun x => x ∈ T) = T := by
            ext x; simp only [mem_filter]
            exact ⟨And.right, fun hxT => ⟨hTZ hxT, hxT⟩⟩
          rw [heq, hTc]
      _ = 4 * F4.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_lb : 10 ≤ ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 1).card +
      ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 3).card := by
    rw [← sum_add_distrib]
    calc 10 = ∑ _x ∈ Z, 2 := by rw [sum_const, smul_eq_mul, hZc]
      _ ≤ ∑ x ∈ Z, ((double x F0).filter fun S => S.card = 1 ∨ S.card = 3).card :=
          sum_le_sum hx_lb
      _ = ∑ x ∈ Z, (((double x F0).filter fun S => S.card = 1).card +
            ((double x F0).filter fun S => S.card = 3).card) :=
          sum_congr rfl fun x _ => by
            have hu : (double x F0).filter (fun S => S.card = 1 ∨ S.card = 3) =
                (double x F0).filter (fun S => S.card = 1) ∪
                (double x F0).filter (fun S => S.card = 3) := by
              ext S; simp only [mem_union, mem_filter]; tauto
            have hd : Disjoint ((double x F0).filter fun S => S.card = 1)
                ((double x F0).filter fun S => S.card = 3) :=
              disjoint_left.mpr fun S h1 h3 => by
                have := (mem_filter.mp h1).2; have := (mem_filter.mp h3).2; omega
            rw [hu, card_union_of_disjoint hd]
  have hF1_le : F1.card ≤ (G3.filter (E ⊆ ·)).card :=
    card_le_card_of_injOn (fun S => S ∪ E)
      (fun S hS => by
        obtain ⟨hSF, hSc⟩ := mem_filter.mp hS
        have hSZ := (hF0_sub S hSF).1
        have hdisj : Disjoint S E := disjoint_left.mpr fun j hjS hjE =>
          (mem_sdiff.mp (hSZ hjS)).2 hjE
        have hSE_in : S ∪ E ∈ G := by
          have hnv : v ∉ S := fun h => (mem_sdiff.mp (hSZ h)).2 (hE_eq ▸ mem_insert_of_mem (mem_singleton_self v))
          have hnu : u ∉ S := fun h => (mem_sdiff.mp (hSZ h)).2 (hE_eq ▸ mem_insert_self u _)
          have hEq_SE : S ∪ E = insert u (insert v S) := by
            rw [hE_eq]; ext j; simp only [mem_union, mem_insert, mem_singleton]; tauto
          rcases (mem_project.mp hSF).2 with h | h
          · rcases (mem_project.mp h).2 with h1 | h1
            · exfalso; have hc := (hsub S h1).2; omega
            · exfalso; have hc := (hsub _ h1).2; rw [card_insert_of_notMem hnu] at hc; omega
          · rcases (mem_project.mp h).2 with h1 | h1
            · exfalso; have hc := (hsub _ h1).2; rw [card_insert_of_notMem hnv] at hc; omega
            · rwa [hEq_SE]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSE_in, by
          rw [card_union_of_disjoint hdisj, hSc, hEc]⟩, subset_union_right⟩)
      (fun S1 h1 S2 h2 he => by
        have hd1 : Disjoint S1 E := disjoint_left.mpr fun j hjS hjE =>
          (mem_sdiff.mp ((hF0_sub S1 (mem_filter.mp h1).1).1 hjS)).2 hjE
        have hd2 : Disjoint S2 E := disjoint_left.mpr fun j hjS hjE =>
          (mem_sdiff.mp ((hF0_sub S2 (mem_filter.mp h2).1).1 hjS)).2 hjE
        have := congrArg (· \ E) he
        simpa [union_sdiff_cancel_right hd1, union_sdiff_cancel_right hd2] using this)
  have hF4_le : F4.card ≤ (G4.filter (Disjoint E ·)).card :=
    card_le_card fun T hT => by
      obtain ⟨hTF, hTc⟩ := mem_filter.mp hT
      have hTZ := (hF0_sub T hTF).1
      have hdisj : Disjoint E T := disjoint_left.mpr fun j hjE hjT =>
        (mem_sdiff.mp (hTZ hjT)).2 hjE
      have hnv : v ∉ T := fun h => disjoint_left.mp hdisj hvE h
      have hnu : u ∉ T := fun h => disjoint_left.mp hdisj huE h
      have hTG : T ∈ G := by
        rcases (mem_project.mp hTF).2 with h | h
        · rcases (mem_project.mp h).2 with h1 | h1
          · exact h1
          · exfalso; have hc := (hsub _ h1).2; rw [card_insert_of_notMem hnu] at hc; omega
        · rcases (mem_project.mp h).2 with h1 | h1
          · exfalso; have hc := (hsub _ h1).2; rw [card_insert_of_notMem hnv] at hc; omega
          · exfalso; have hc := (hsub _ h1).2
            rw [card_insert_of_notMem (by simp [huv, hnu]), card_insert_of_notMem hnv] at hc
            omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hTG, hTc⟩, hdisj⟩
  change 3 ≤ (G3.filter (E ⊆ ·)).card + (G4.filter (Disjoint E ·)).card
  omega

private theorem interior_seven_ne_20 {α : Type*} [DecidableEq α] [Fintype α]
    {G : Finset (Finset α)} {Q : Finset α}
    (hQ : Q.card = 7) (hsub : ∀ A ∈ G, A ⊆ Q ∧ (A.card = 3 ∨ A.card = 4))
    (hac : IsAC G) (hv : G.vcDim ≤ 2) (hG20 : G.card = 20) :
    False := by
  let G3 := G.filter fun A => A.card = 3
  let G4 := G.filter fun A => A.card = 4
  have hGpart : G3.card + G4.card = G.card := by
    have he : G4 = G.filter fun A => ¬ A.card = 3 := by
      ext A; simp only [G4, mem_filter]
      exact ⟨fun ⟨h, hc⟩ => ⟨h, by omega⟩,
        fun ⟨h, hn⟩ => ⟨h, (hsub A h).2.resolve_left hn⟩⟩
    rw [he, card_filter_add_card_filter_not (fun A : Finset α => A.card = 3)]
  have hpair_lb : ∀ E ∈ Q.powersetCard 2,
      3 ≤ (G3.filter (E ⊆ ·)).card + (G4.filter (Disjoint E ·)).card :=
    fun E hEp => interior_seven_pair_lb hQ hsub hac hv hG20 hEp
  have hsum_lb : 63 ≤ ∑ E ∈ Q.powersetCard 2, (G3.filter (E ⊆ ·)).card +
      ∑ E ∈ Q.powersetCard 2, (G4.filter (Disjoint E ·)).card := by
    rw [← sum_add_distrib]
    calc 63 = ∑ _E ∈ Q.powersetCard 2, 3 := by
          rw [sum_const, smul_eq_mul, card_powersetCard, hQ]; decide
      _ ≤ ∑ E ∈ Q.powersetCard 2,
            ((G3.filter (E ⊆ ·)).card + (G4.filter (Disjoint E ·)).card) :=
          sum_le_sum hpair_lb
  have hsum3 : ∑ E ∈ Q.powersetCard 2, (G3.filter (E ⊆ ·)).card = 3 * G3.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ A ∈ G3, ∑ E ∈ Q.powersetCard 2, (if E ⊆ A then 1 else 0)
        = ∑ A ∈ G3, ((Q.powersetCard 2).filter fun E => E ⊆ A).card :=
          sum_congr rfl fun A _ => (card_filter _ _).symm
      _ = ∑ _A ∈ G3, 3 := sum_congr rfl fun A hA => by
            obtain ⟨hAG, hAc⟩ := mem_filter.mp hA
            have heq : (Q.powersetCard 2).filter (fun E => E ⊆ A) = A.powersetCard 2 := by
              ext E; simp only [mem_filter, mem_powersetCard]
              exact ⟨fun ⟨⟨_, hc⟩, hEA⟩ => ⟨hEA, hc⟩,
                fun ⟨hEA, hc⟩ => ⟨⟨hEA.trans (hsub A hAG).1, hc⟩, hEA⟩⟩
            rw [heq, card_powersetCard, hAc]; decide
      _ = 3 * G3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum4 : ∑ E ∈ Q.powersetCard 2, (G4.filter (Disjoint E ·)).card = 3 * G4.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ A ∈ G4, ∑ E ∈ Q.powersetCard 2, (if Disjoint E A then 1 else 0)
        = ∑ A ∈ G4, ((Q.powersetCard 2).filter fun E => Disjoint E A).card :=
          sum_congr rfl fun A _ => (card_filter _ _).symm
      _ = ∑ _A ∈ G4, 3 := sum_congr rfl fun A hA => by
            obtain ⟨hAG, hAc⟩ := mem_filter.mp hA
            have hAQ := (hsub A hAG).1
            have heq : (Q.powersetCard 2).filter (fun E => Disjoint E A) =
                (Q \ A).powersetCard 2 := by
              ext E; simp only [mem_filter, mem_powersetCard]
              constructor
              · rintro ⟨⟨hEQ, hc⟩, hd⟩
                exact ⟨fun j hj => mem_sdiff.mpr ⟨hEQ hj, disjoint_left.mp hd hj⟩, hc⟩
              · rintro ⟨hE, hc⟩
                exact ⟨⟨hE.trans sdiff_subset, hc⟩,
                  disjoint_left.mpr fun j hjE hjA => (mem_sdiff.mp (hE hjE)).2 hjA⟩
            rw [heq, card_powersetCard, card_sdiff_of_subset hAQ, hQ, hAc]; decide
      _ = 3 * G4.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

theorem seven_gap_one_classify {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 7) :
    Layer 2 F ∨
      ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r + 2 ∧
        X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} := by
  by_cases h6 : (usedPoints F).card ≤ 6
  · exact six_gap_one_classify hne hac hv hl hgap h6
  let Q := usedPoints F
  have hQ7 : Q.card = 7 := by
    have hle : Q.card ≤ 7 := hsize
    have hgt : ¬ Q.card ≤ 6 := h6
    omega
  have hcomp := seven_complete hac hv hl hgap hsize
  have hsh_eq : shadow 2 F = Q.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, A, hA, hEA⟩; exact ⟨hEA.trans (in_used hA), hc⟩
    · rintro ⟨hEQ, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, A, hA, hxA, hyA⟩ := mem_nbr.mp (hcomp x (hEQ hx) y (hEQ hy) hxy.symm)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])
      exact ⟨hEc, A, hA, hE_eq ▸ insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩⟩
  have hsh21 : (shadow 2 F).card = 21 := by
    rw [hsh_eq, card_powersetCard, hQ7]; decide
  have hle := (dimension_two_shadow hne hac hv hl).1
  by_cases heq : F.card = (shadow 2 F).card
  · exact Or.inl ((dimension_two_shadow hne hac hv hl).2.mp heq)
  right
  have hF20 : F.card = 20 := by omega
  rcases seven_twenty_five_or_interior hQ7 rfl hac hv hl hF20 with hF5 | hint
  · have hmiss : (Q.powersetCard 5 \ F).card = 1 := by
      have := card_sdiff_add_card_eq_card hF5
      rw [card_powersetCard, hQ7, show Nat.choose 7 5 = 21 by decide] at this; omega
    obtain ⟨X, hXeq⟩ := card_eq_one.mp hmiss
    have hXp : X ∈ Q.powersetCard 5 := (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).1
    refine ⟨5, X, by decide, by omega, hXp, ?_⟩
    ext A; simp only [mem_sdiff, mem_singleton]
    constructor
    · intro hAF; exact ⟨hF5 hAF, fun e =>
        (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).2 (e ▸ hAF)⟩
    · rintro ⟨hAp, hneX⟩
      by_contra hnF
      have : A ∈ Q.powersetCard 5 \ F := mem_sdiff.mpr ⟨hAp, hnF⟩
      rw [hXeq, mem_singleton] at this; exact hneX this
  · exfalso
    exact interior_seven_ne_20 hQ7 (fun A hA => ⟨in_used hA, hint A hA⟩) hac hv hF20

end VCShadow.Sections
#print axioms VCShadow.Sections.seven_gap_one_classify
