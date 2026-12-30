import LinkExcess

/-! Necessary graph structure one below equality in dimension two. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z w a : α}

def Universal (F : Finset (Finset α)) (z : α) : Prop :=
  ∀ a ∈ usedPoints F, a ≠ z → a ∈ nbr z F

theorem link_ac (hac : IsAC F) (z : α) : IsAC (F.memberSubfamily z) := by
  intro A ha B hb hs
  obtain ⟨hA,hnA⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hB,hnB⟩ := mem_memberSubfamily.mp hb
  have he := hac _ hA _ hB (insert_subset_insert z hs)
  simpa [erase_insert hnA,erase_insert hnB] using congrArg (fun U => U.erase z) he

theorem link_support (F : Finset (Finset α)) (z : α) :
    usedPoints (F.memberSubfamily z) = nbr z F := by
  ext i
  rw [mem_used,mem_nbr]
  constructor
  · rintro ⟨A,ha,hi⟩
    obtain ⟨hA,hn⟩ := mem_memberSubfamily.mp ha
    exact ⟨fun h => hn (h ▸ hi),_,hA,mem_insert_self _ _,mem_insert_of_mem hi⟩
  · rintro ⟨hn,A,ha,hz,hi⟩
    exact ⟨A.erase z,mem_memberSubfamily.mpr ⟨by rwa [insert_erase hz],notMem_erase _ _⟩,
      mem_erase.mpr ⟨hn,hi⟩⟩

theorem link_sum (Q : Finset α) (hs : ∀ A ∈ F, A ⊆ Q) :
    (∑ i ∈ Q, (F.memberSubfamily i).card) = ∑ A ∈ F, A.card := by
  have h1 (i : α) : (F.memberSubfamily i).card = (F.filter fun A => i ∈ A).card := by
    unfold memberSubfamily
    apply card_image_of_injOn
    intro A ha B hb he
    have hA := (mem_filter.mp ha).2
    have hB := (mem_filter.mp hb).2
    change A.erase i = B.erase i at he
    exact (insert_erase hA).symm.trans ((congrArg (insert i) he).trans (insert_erase hB))
  simp_rw [h1,card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A ha
  rw [← card_filter]
  exact congrArg card (show Q.filter (fun i => i ∈ A) = A by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => hs _ ha h)

theorem nbr_sum (Q : Finset α) (hs : ∀ A ∈ F, A ⊆ Q) :
    (∑ i ∈ Q, (nbr i F).card) = (shadow 2 F).card * 2 := by
  have he (i : α) : ((shadow 2 F).memberSubfamily i).card = (nbr i F).card := by
    rw [star_shadow,card_image_of_injective _ (by intro a b h;exact singleton_injective h)]
  simp_rw [← he]
  rw [link_sum Q (by
    intro T ht
    obtain ⟨_,A,ha,hs'⟩ := mem_shadow.mp ht
    exact hs'.trans (hs _ ha))]
  exact (sum_congr rfl (fun T ht => (mem_shadow.mp ht).1)).trans (by simp)

theorem high_degree (hl : Large 2 F) (hgap : (shadow 2 F).card ≤ F.card+1)
    (hz : 3 ≤ (nbr z F).card) :
    ∃ a ∈ usedPoints F, a ≠ z ∧ (nbr a F).card < (F.memberSubfamily a).card := by
  let Q := usedPoints F
  have hs : ∀ A ∈ F, A ⊆ Q := fun _ ha => in_used ha
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr z F).card by omega)
  obtain ⟨_,A,ha,hza,_⟩ := mem_nbr.mp hi
  have hzq := hs A ha hza
  have hn := nbr_sum Q hs
  have hm := link_sum Q hs
  have h3 : F.card * 3 ≤ ∑ A ∈ F, A.card := by
    have hsum : (∑ _A ∈ F, (3 : ℕ)) ≤ ∑ A ∈ F, A.card :=
      sum_le_sum fun B hb => hl B hb
    simpa using hsum
  by_contra! h
  have hle : (∑ i ∈ Q.erase z, (F.memberSubfamily i).card) ≤ ∑ i ∈ Q.erase z, (nbr i F).card :=
    sum_le_sum fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ hzq] at hn hm
  have hu : (F.memberSubfamily z).card ≤ F.card := by
    have := card_memberSubfamily_add_card_nonMemberSubfamily z F
    omega
  omega

variable [Fintype α]

theorem common_short (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hy : y ∈ nbr x F) (hn : ¬ Complete F (common x y F)) :
    (twins x y F).card < (common x y F).card := by
  by_contra! hge
  have hne := card_pos.mp ((card_pos.mpr (common_nonempty hl hy)).trans_le hge)
  have hac' := twins_ac hac x y
  have hvc := double_vc (d := 1) (project_vc hv x) y
  have hl' := twins_large hac hl x y
  have hgap : NoGap 1 (twins x y F) := by
    intro S μ h
    have := card_pos.mpr h.1
    have := h.2.1
    omega
  obtain ⟨hle,hiff⟩ := noGap_shadow (by decide) hne hac' hvc hl' hgap
  have hs := twins_support hac x y
  rw [singletons] at hle
  have heq := eq_of_subset_of_card_le hs (hge.trans hle)
  obtain ⟨s,Q,hs',hq,he⟩ := hiff.mp (by
    rw [singletons]
    exact le_antisymm hle ((card_le_card hs).trans hge))
  have hsub : common x y F ⊆ Q := by
    rw [← heq]
    intro i hi
    obtain ⟨A,ha,hA⟩ := mem_used.mp hi
    rw [he] at ha
    exact (mem_powersetCard.mp ha).1 hA
  apply hn
  intro i hi j hj hne'
  obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset α) ⊆ Q from
      insert_subset_iff.mpr ⟨hsub hi,singleton_subset_iff.mpr (hsub hj)⟩)
    (card_le_two.trans hs') (by omega)
  have ha : A ∈ twins x y F := he.symm ▸ mem_powersetCard.mpr ⟨hAQ,hAc⟩
  exact mem_nbr.mpr ⟨hne',_,(twins_lift hac ha).2.2.1,mem_insert_of_mem (hA (mem_insert_self _ _)),
    mem_insert_of_mem (hA (mem_insert_of_mem (mem_singleton_self _)))⟩

end VCShadow.Sections
