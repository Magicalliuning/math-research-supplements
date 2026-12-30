import SecondExchange

/-!
# A hereditary obstruction with two distinct overlaps inside a projection

Every retained point sees a long trace and its single deletion as well
as a third trace retaining that point and at least m common elements.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m : ℕ} {Q R A B C : Finset α} {x y : α}

def Fork (m : ℕ) (F : Finset (Finset α)) (Q : Finset α) (x : α) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, x ∈ A ∧ x ∈ C ∧ m < (Q ∩ A).card ∧
    (Q ∩ A).erase x = Q ∩ B ∧ Q ∩ A ≠ Q ∩ C ∧ m ≤ ((Q ∩ A) ∩ C).card

def Forks (m : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  Q.Nonempty ∧ ∀ x ∈ Q, Fork m F Q x

theorem double_fork [Fintype α] (hd : d+1 < m) (hac : IsAC F) (hv : F.vcDim ≤ d+1)
    (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q)
    (he : (double x (traces Q (shadow (d+1) F))).card < (double x (traces Q F)).card) :
    Fork m F Q x := by
  obtain ⟨w,hw,_⟩ := priority_weight (∅ : Finset α)
  obtain ⟨X,hX,Y,hY,T,hne,hm,hxT,hyT⟩ := clipped_double_collision hd hac hv hl hx he hw
  obtain ⟨hxn,hb,ha⟩ := mem_double.mp hX
  obtain ⟨hyn,_,hc⟩ := mem_double.mp hY
  obtain ⟨A,hA,h1⟩ := mem_image.mp ha
  obtain ⟨B,hB,h2⟩ := mem_image.mp hb
  obtain ⟨C,hC,h3⟩ := mem_image.mp hc
  have hxa := (mem_inter.mp (h1.symm.subset (mem_insert_self _ _))).2
  have hxc := (mem_inter.mp (h3.symm.subset (mem_insert_self _ _))).2
  have hsub' : insert x T ⊆ A ∩ C := subset_inter
    (((insert_subset_insert x hxT.1).trans h1.symm.subset).trans inter_subset_right)
    (((insert_subset_insert x hyT.1).trans h3.symm.subset).trans inter_subset_right)
  have hi : x ∉ T := fun hh => hxn (hxT.1 hh)
  have hsize : (insert x T).card = m := by
    rw [card_insert_of_notMem hi,hxT.2.1]
    omega
  have hq : insert x T ⊆ Q :=
    ((insert_subset_insert _ hxT.1).trans h1.symm.subset).trans inter_subset_left
  refine ⟨A,hA,B,hB,C,hC,hxa,hxc,by rw [h1,card_insert_of_notMem hxn];omega,
    by rw [h1,h2,erase_insert hxn],?_,hsize.ge.trans (card_le_card
      (subset_inter (subset_inter hq (hsub'.trans inter_subset_left)) (hsub'.trans inter_subset_right)))⟩
  rw [h1,h3]
  intro hh
  exact hne (by simpa only [erase_insert hxn,erase_insert hyn] using congrArg (fun D : Finset α => D.erase x) hh)

theorem excess_forks [Fintype α] (hd : d+1 < m) (hac : IsAC F)
    (hv : F.vcDim ≤ d+1) (hl : ∀ A ∈ F, m ≤ A.card) (he : Excess (d+1) F R) :
    ∃ Q ⊆ R, Forks m F Q := by
  obtain ⟨Q,hq,hc,_,hh⟩ := excess_core hd.le hv hl he
  exact ⟨Q,hq,hc.1,fun _ hx => double_fork hd hac hv hl hx (hh _ hx)⟩

theorem Fork.branch (h : Fork m F Q x) (hx : x ∈ Q) :
    ∃ A ∈ F, m < (Q ∩ A).card ∧ Branch m F A x := by
  obtain ⟨A,ha,B,hb,C,hc,hxa,hxc,hl,he,hn,hs⟩ := h
  have hxb : x ∉ B := fun hh =>
    notMem_erase _ _ (he.symm.subset (mem_inter.mpr ⟨hx,hh⟩))
  have hsa : (Q ∩ A).erase x ⊆ A ∩ B :=
    subset_inter ((erase_subset _ _).trans inter_subset_right) (he.subset.trans inter_subset_right)
  have hle := card_le_card hsa
  rw [card_erase_of_mem (mem_inter.mpr ⟨hx,hxa⟩)] at hle
  exact ⟨A,ha,hl,B,hb,C,hc,fun hh => hxb (hh ▸ hxa),fun hh => hn (hh ▸ rfl),
    by omega,hs.trans (card_le_card (inter_subset_inter inter_subset_right Subset.rfl)),hxa,hxb,hxc⟩

theorem Forks.core (h : Forks m F Q) : TallCore m F Q := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨A,ha,B,hb,_,_,hia,_,hl,he,_,_⟩ := h.2 i hi
  have hiA := mem_inter.mpr ⟨hi,hia⟩
  exact ⟨(Q ∩ A).erase i,mem_double.mpr ⟨notMem_erase _ _,mem_image.mpr ⟨B,hb,he.symm⟩,
    mem_image.mpr ⟨A,ha,(insert_erase hiA).symm⟩⟩,by rw [card_erase_of_mem hiA];omega⟩

theorem Forks.raise (h : Forks m (twins x y F) Q) (hac : IsAC F) :
    Forks (m+1) F (insert y Q) ∧ x ∉ insert y Q := by
  have hxq : x ∉ Q := by
    intro hh
    obtain ⟨A,ha,hi⟩ := mem_used.mp (h.core.used hh)
    exact (twins_lift hac ha).1 hi
  have hyq : y ∉ Q := by
    intro hh
    obtain ⟨A,ha,hi⟩ := mem_used.mp (h.core.used hh)
    exact (twins_lift hac ha).2.1 hi
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨A,ha,B,hb,_,_,hia,_,hl,he,_,_⟩ := h.2 i hi
  obtain ⟨_,hya,hAx,hAy,hxy⟩ := (twins_iff hac).mp ha
  have hij : i ≠ y := fun hh => hyq (hh ▸ hi)
  have hno (T : Finset α) : y ∉ Q ∩ T := fun hh => hyq (mem_inter.mp hh).1
  refine ⟨⟨insert_nonempty _ _,?_⟩,by simp [hxq,hxy]⟩
  intro z hz
  rcases mem_insert.mp hz with hzy' | hz
  · subst z
    have hBy := (twins_lift hac hb).2.2.2
    have hle : Q ∩ B ⊆ Q ∩ A := he.symm.subset.trans (erase_subset _ _)
    have hiA := mem_inter.mpr ⟨hi,hia⟩
    have hcard := card_erase_of_mem hiA
    rw [he] at hcard
    refine ⟨_,hAy,_,hAx,_,hBy,mem_insert_self _ _,mem_insert_self _ _,?_,?_,?_,?_⟩
    · rw [← insert_inter_distrib,card_insert_of_notMem (hno A)];omega
    · rw [← insert_inter_distrib,erase_insert (hno A),
        insert_inter_of_notMem (show y ∉ insert x A by simp [hxy.symm,hya]),
        inter_insert_of_notMem hxq]
    · rw [← insert_inter_distrib,← insert_inter_distrib]
      intro hh
      have hm := (mem_insert.mp (hh.subset (mem_insert_of_mem hiA))).resolve_left hij
      exact notMem_erase _ _ (he.symm.subset hm)
    · rw [← insert_inter_distrib,← insert_inter_distrib]
      have hh : insert y (Q ∩ B) ⊆ insert y (Q ∩ A ∩ B) :=
        insert_subset_insert _ (subset_inter hle inter_subset_right)
      exact le_trans (by rw [card_insert_of_notMem (hno B)];omega :
        m+1 ≤ (insert y (Q ∩ B)).card) (card_le_card hh)
  obtain ⟨U,hU,V,hV,W,hW,hzu,hzw,hc,h1,h2,h3⟩ := h.2 z hz
  have lift (T : Finset α) (ht : T ∈ twins x y F) := (twins_lift hac ht).2.2.2
  have hzy : z ≠ y := fun hh => hyq (hh ▸ hz)
  refine ⟨_,lift U hU,_,lift V hV,_,lift W hW,mem_insert_of_mem hzu,mem_insert_of_mem hzw,
    ?_,?_,?_,?_⟩
  · rw [← insert_inter_distrib,card_insert_of_notMem (hno U)];omega
  · rw [← insert_inter_distrib,← insert_inter_distrib,erase_insert_of_ne hzy.symm,h1]
  · rw [← insert_inter_distrib,← insert_inter_distrib]
    intro hh
    exact h2 (by simpa only [erase_insert (hno U),erase_insert (hno W)] using congrArg (fun D : Finset α => D.erase y) hh)
  · rw [← insert_inter_distrib,← insert_inter_distrib,card_insert_of_notMem
      (show y ∉ Q ∩ U ∩ W from fun hi => hno U (mem_inter.mp hi).1)]
    omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.excess_forks
#print axioms VCShadow.FieldProof.Forks.raise
