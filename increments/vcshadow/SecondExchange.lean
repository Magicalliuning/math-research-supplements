import ClipDouble

/-!
# Two different large overlaps in a single original member

The double traces in the ordered collision yield three distinct
members above the threshold. The chosen coordinate belongs to the
first difference but not the second.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m : ℕ} {Q R A B C : Finset α} {x : α}

def Branch (m : ℕ) (F : Finset (Finset α)) (A : Finset α) (x : α) : Prop :=
  ∃ B ∈ F, ∃ C ∈ F, A ≠ B ∧ A ≠ C ∧ m ≤ (A ∩ B).card ∧ m ≤ (A ∩ C).card ∧
    x ∈ A ∧ x ∉ B ∧ x ∈ C

def FixedDrop (m : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C →
    m ≤ (A ∩ B).card → m ≤ (A ∩ C).card → A \ B = A \ C

theorem FixedDrop.forbid (h : FixedDrop m F) (ha : A ∈ F) (hb : Branch m F A x) :
    False := by
  obtain ⟨B,hb,C,hc,h1,h2,h3,h4,hx,hn,hy⟩ := hb
  have he := h A ha B hb C hc h1 h2 h3 h4
  exact (mem_sdiff.mp (he.subset (mem_sdiff.mpr ⟨hx,hn⟩))).2 hy

theorem double_branch [Fintype α] (hd : d+1 < m) (hac : IsAC F) (hv : F.vcDim ≤ d+1)
    (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q)
    (he : (double x (traces Q (shadow (d+1) F))).card < (double x (traces Q F)).card) :
    ∃ A ∈ F, m < (Q ∩ A).card ∧ Branch m F A x := by
  obtain ⟨w,hw,_⟩ := priority_weight (∅ : Finset α)
  obtain ⟨X,hX,Y,hY,T,hne,hm,hxT,hyT⟩ := clipped_double_collision hd hac hv hl hx he hw
  obtain ⟨hxn,hb,ha⟩ := mem_double.mp hX
  obtain ⟨hyn,_,hc⟩ := mem_double.mp hY
  obtain ⟨A,hA,h1⟩ := mem_image.mp ha
  obtain ⟨B,hB,h2⟩ := mem_image.mp hb
  obtain ⟨C,hC,h3⟩ := mem_image.mp hc
  have hxa := (mem_inter.mp (h1.symm.subset (mem_insert_self _ _))).2
  have hxc := (mem_inter.mp (h3.symm.subset (mem_insert_self _ _))).2
  have hxb : x ∉ B := fun hh => hxn (h2.subset (mem_inter.mpr ⟨hx,hh⟩))
  have hsub : X ⊆ A ∩ B := subset_inter
    (((subset_insert x X).trans h1.symm.subset).trans inter_subset_right)
    (h2.symm.subset.trans inter_subset_right)
  have hsub' : insert x T ⊆ A ∩ C := subset_inter
    (((insert_subset_insert x hxT.1).trans h1.symm.subset).trans inter_subset_right)
    (((insert_subset_insert x hyT.1).trans h3.symm.subset).trans inter_subset_right)
  have hi : x ∉ T := fun hh => hxn (hxT.1 hh)
  have hsize : (insert x T).card = m := by
    rw [card_insert_of_notMem hi,hxT.2.1]
    omega
  have hac' : A ≠ C := by
    intro heq
    have hh := h1.symm.trans ((congrArg (Q ∩ ·) heq).trans h3)
    exact hne (by simpa only [erase_insert hxn,erase_insert hyn] using congrArg (fun D : Finset α => D.erase x) hh)
  exact ⟨A,hA,by rw [h1,card_insert_of_notMem hxn];omega,
    B,hB,C,hC,fun hh => hxb (hh ▸ hxa),hac',hm.trans (card_le_card hsub),
    hsize.ge.trans (card_le_card hsub'),hxa,hxb,hxc⟩

theorem excess_branches [Fintype α] (hd : d+1 < m) (hac : IsAC F) (hv : F.vcDim ≤ d+1)
    (hl : ∀ A ∈ F, m ≤ A.card) (he : Excess (d+1) F R) :
    ∃ Q ⊆ R, TallCore m F Q ∧ Excess (d+1) F Q ∧
      ∀ x ∈ Q, ∃ A ∈ F, m < (Q ∩ A).card ∧ Branch m F A x := by
  obtain ⟨Q,hq,hc,hbad,hh⟩ := excess_core hd.le hv hl he
  exact ⟨Q,hq,hc,hbad,fun _ hx => double_branch hd hac hv hl hx (hh _ hx)⟩

theorem FixedDrop.lower (h : FixedDrop m F) (hac : IsAC F) (x y : α) :
    FixedDrop (m-1) (twins x y F) := by
  intro A ha B hb C hc hab hac' h1 h2
  obtain ⟨hxa,_,ha',_⟩ := twins_lift hac ha
  obtain ⟨hxb,_,hb',_⟩ := twins_lift hac hb
  obtain ⟨hxc,_,hc',_⟩ := twins_lift hac hc
  have aux (D : Finset α) (hd : x ∉ D) (hne : A ≠ D) (hs : m-1 ≤ (A ∩ D).card) :
      insert x A ≠ insert x D ∧ m ≤ (insert x A ∩ insert x D).card ∧
      insert x A \ insert x D = A \ D := by
    refine ⟨fun he => hne (by simpa only [erase_insert hxa,erase_insert hd] using congrArg (fun T : Finset α => T.erase x) he),?_,?_⟩
    · rw [← insert_inter_distrib,card_insert_of_notMem (by simp [hxa])]
      omega
    ext i
    by_cases heq : i = x
    · simp [heq,hxa]
    simp [heq]
  obtain ⟨hn1,hs1,he1⟩ := aux _ hxb hab h1
  obtain ⟨hn2,hs2,he2⟩ := aux _ hxc hac' h2
  exact he1.symm.trans ((h _ ha' _ hb' _ hc' hn1 hn2 hs1 hs2).trans he2)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.excess_branches
#print axioms VCShadow.FieldProof.FixedDrop.lower
