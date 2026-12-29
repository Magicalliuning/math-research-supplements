import UpperClique

/-!
# A crossing with the bottom rank singles out a common core

If there are d+2 larger members, and also a bottom member, tightness
forces the larger members to have a common core and one private point each.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ} {F L : Finset (Finset α)}
  {B C D P S : Finset α}

def IsStar (L : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ B ∈ L, S ⊆ B ∧ (B \ S).card = 1

theorem common_core (hb : B ∈ L) (hk : L.card = d+2) (hp : P ⊆ B) (hc : P.card = d)
    (huniq : ∀ C ∈ L, P ⊆ C → C = B)
    (hedge : ∀ C ∈ L, ∀ D ∈ L, C ≠ D → (C \ D).card = 1) :
    ∃ S, IsStar L S := by
  classical
  let K := L.erase B
  have hex (C : K) : ∃ i ∈ P, B \ C.val = {i} := by
    obtain ⟨hn,hL⟩ := mem_erase.mp C.property
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun h => hn (huniq _ hL h))
    have hiB : i ∈ B \ C.val := mem_sdiff.mpr
      ⟨hp (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    exact ⟨i,(mem_sdiff.mp hi).1,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hiB)
      (by rw [hedge B hb _ hL hn.symm,card_singleton])).symm⟩
  choose f hf he using hex
  have hco : ∃ C D : K, f C = f D ∧ C ≠ D := by
    by_contra! hn
    have hcard : (univ.image f).card ≤ P.card := card_le_card (by
      intro i hi
      obtain ⟨C,_,rfl⟩ := mem_image.mp hi
      exact hf C)
    rw [card_image_of_injective _ (show Function.Injective f from fun _ _ h => hn _ _ h),
      card_univ,Fintype.card_coe] at hcard
    have hcount : K.card + 1 = L.card := card_erase_add_one hb
    omega
  obtain ⟨X,Y,hxy,hne⟩ := hco
  let i := f X
  have hi : i ∈ B := hp (hf X)
  let S := B.erase i
  have hxyS (A : K) (heq : f A = i) : S ⊆ A.val := by
    intro j hj
    obtain ⟨hn,hB⟩ := mem_erase.mp hj
    by_contra h
    have hmem : j ∈ B \ A.val := mem_sdiff.mpr ⟨hB,h⟩
    rw [he A,heq,mem_singleton] at hmem
    exact hn hmem
  have hx := hxyS X rfl
  have hy := hxyS Y hxy.symm
  have hX := (mem_erase.mp X.property).2
  have hY := (mem_erase.mp Y.property).2
  have hcard (C : Finset α) (hC : C ∈ L) : C.card = B.card := by
    by_cases h : C = B
    · rw [h]
    have h1 := card_sdiff_add_card_inter C B
    have h2 := card_sdiff_add_card_inter B C
    rw [hedge _ hC B hb h] at h1
    rw [hedge B hb _ hC (Ne.symm h),inter_comm] at h2
    omega
  have hSc : S.card+1 = B.card := card_erase_add_one hi
  refine ⟨S,?_⟩
  intro C hC
  have hsub : S ⊆ C := by
    by_contra h
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr h
    obtain ⟨hjs,hjn⟩ := mem_sdiff.mp hj
    have help (A : Finset α) (ha : A ∈ L) (hs : S ⊆ A) : A \ {j} ⊆ C := by
      have hna : A ≠ C := fun h' => hjn (h' ▸ hs hjs)
      have ha' : A \ C = {j} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs hjs,hjn⟩))
        (by rw [hedge _ ha _ hC hna,card_singleton])).symm
      intro k hk'
      by_contra hn
      exact (mem_sdiff.mp hk').2 (ha' ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp hk').1,hn⟩)
    have hu := help B hb (erase_subset _ _)
    have hv := help X.val hX hx
    have hw := help Y.val hY hy
    have incl (A : K) (hs : A.val \ {j} ⊆ C) : A.val ⊆ insert j C := by
      intro k hk'
      by_cases heq : k = j
      · exact mem_insert.mpr (Or.inl heq)
      exact mem_insert.mpr (Or.inr (hs (mem_sdiff.mpr ⟨hk',by simp [heq]⟩)))
    have hiC : i ∈ C := hu (mem_sdiff.mpr ⟨hi,by
      have := (mem_erase.mp hjs).1; simp [Ne.symm this]⟩)
    have hix : i ∉ X.val := (mem_sdiff.mp (show i ∈ B \ X.val by rw [he X]; exact mem_singleton_self _)).2
    have hiy : i ∉ Y.val := (mem_sdiff.mp (show i ∈ B \ Y.val by rw [he Y,← hxy]; exact mem_singleton_self _)).2
    have hfix (A : K) (hs : A.val \ {j} ⊆ C) (hin : i ∉ A.val) :
        A.val = (insert j C).erase i := by
      refine eq_of_subset_of_card_le (subset_erase.mpr ⟨incl A hs,hin⟩) ?_
      rw [card_erase_of_mem (mem_insert_of_mem hiC),card_insert_of_notMem hjn,
        hcard C hC,hcard _ (mem_erase.mp A.property).2]
      omega
    exact hne (Subtype.ext ((hfix X hv hix).trans (hfix Y hw hiy).symm))
  refine ⟨hsub,?_⟩
  rw [card_sdiff_of_subset hsub,hcard C hC]
  omega

variable [Fintype α]

theorem Tight.star (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card = d+2)
    (hsmall : (bottom d F).Nonempty) : ∃ S, IsStar (larger d F) S := by
  have hs : larger d F ⊆ F := filter_subset _ _
  have hlt : larger d F ⊂ F := by
    refine ⟨hs,?_⟩
    obtain ⟨A,ha⟩ := hsmall
    obtain ⟨hf,hc⟩ := mem_filter.mp ha
    exact fun h => (mem_filter.mp (h hf)).2.ne hc.symm
  obtain ⟨P,hP,hP'⟩ := ht.crossing hlt (card_pos.mp (by omega))
  obtain ⟨hpc,B,hb,hpb⟩ := mem_shadow.mp hP
  obtain ⟨_,A,ha,hpa⟩ := mem_shadow.mp hP'
  obtain ⟨haf,han⟩ := mem_sdiff.mp ha
  have hA : A.card = d+1 := by
    have := hl _ haf
    by_contra hn
    exact han (mem_filter.mpr ⟨haf,by omega⟩)
  have hBA : B ∩ A = P := by
    have hlt' := card_lt_card (show B ∩ A ⊂ A from
      ⟨inter_subset_right,fun h => han ((hac _ haf _ (hs hb)
        (h.trans inter_subset_left)).symm ▸ hb)⟩)
    exact (eq_of_subset_of_card_le (subset_inter hpb hpa) (by omega)).symm
  refine common_core hb hk hpb hpc ?_ (fun _ h1 _ h2 hn => ht.clique hd hac hv hl hk.le h1 h2 hn)
  intro C hc hpc'
  by_contra hn
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (fun h => hn (hac _ (hs hc) _ (hs hb) h))
  obtain ⟨hzc,hzn⟩ := mem_sdiff.mp hz
  obtain ⟨U,hu,huc,hp⟩ := exists_private hac hb (by omega)
  have hx : insert z P ⊆ C := insert_subset_iff.mpr ⟨hzc,hpc'⟩
  have hxc : (insert z P).card = d+1 := by
    rw [card_insert_of_notMem (fun h => hzn (hpb h)),hpc]
  have hnx : ¬ insert z P ⊆ U := fun h => hzn (hu (h (mem_insert_self _ _)))
  have he : Recorded F U (insert z P) := by
    refine ⟨A,haf,?_⟩
    ext j
    have h1 := Finset.ext_iff.mp hBA j
    have h2 : j ∈ U → j ∈ B := fun hj => hu hj
    have h3 : j = z → j ∉ B := by rintro rfl; exact hzn
    simp only [mem_inter,mem_insert] at h1 ⊢
    tauto
  have := ht.extra_projection hd hac hv hl (hs hb) hu huc hp hc hx hxc hnx he
  omega

end VCShadow
#print axioms VCShadow.Tight.star
