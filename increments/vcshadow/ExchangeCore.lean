import MovingFaces

/-!
# A restricted exchange graph test for adjacent ranks

Place an edge between the exchanged points of two upper members.
For every upper member except those containing one specified point,
it suffices that at least one of its vertices has no neighbor outside it.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m : ℕ} {Q R : Finset α} {x y : α}

def UpperEdge (m : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  ∃ T, T.card = m ∧ x ∉ T ∧ y ∉ T ∧ insert x T ∈ F ∧ insert y T ∈ F ∧ x ≠ y

theorem Changes.edge (h : Changes m F R x)
    (hmax : ∀ A ∈ F, A.card ≤ m+1) : ∃ y ∉ R, UpperEdge m F x y := by
  obtain ⟨A,ha,B,hb,hma,hmb,hc,hxa,hxb,hrest⟩ := h
  let T := A ∩ B
  have hA := hmax A ha
  have hB := hmax B hb
  have hxT : x ∉ T := fun hh => hxb (mem_inter.mp hh).2
  have hxa' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxa,inter_subset_left⟩
  change m ≤ T.card at hc
  have hi := card_le_card hxa'
  rw [card_insert_of_notMem hxT] at hi
  have htc : T.card = m := by omega
  have heA := eq_of_subset_of_card_le hxa' (by rw [card_insert_of_notMem hxT];omega)
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ T from fun hs => by
    have := card_le_card hs;omega)
  obtain ⟨hyb,hyt⟩ := mem_sdiff.mp hy
  have hxy : x ≠ y := fun he => hxb (he.symm ▸ hyb)
  have hyr : y ∉ R := fun hh => hyt (mem_inter.mpr ⟨(hrest y hh hxy.symm).mpr hyb,hyb⟩)
  have heB := eq_of_subset_of_card_le
    (show insert y T ⊆ B from insert_subset_iff.mpr ⟨hyb,inter_subset_right⟩)
    (by rw [card_insert_of_notMem hyt];omega)
  exact ⟨y,hyr,T,htc,hxT,hyt,heA.symm ▸ ha,heB.symm ▸ hb,hxy⟩

theorem MobileFace.is_upper (h : MobileFace m F R)
    (hmax : ∀ A ∈ F, A.card ≤ m+1) : R ∈ F ∧ R.card = m+1 := by
  obtain ⟨hc,A,ha,hra⟩ := mem_shadow.mp h.1
  have he := eq_of_subset_of_card_le hra ((hmax A ha).trans hc.ge)
  exact ⟨he.symm ▸ ha,hc⟩

theorem MobileFace.iff_escape (hmax : ∀ A ∈ F, A.card ≤ m+1) :
    MobileFace m F R ↔ R ∈ F ∧ R.card = m+1 ∧
    ∀ z ∈ R, ∃ w ∉ R, UpperEdge m F z w := by
  constructor
  · intro h
    exact ⟨(h.is_upper hmax).1,(h.is_upper hmax).2,fun z hz => (h.2 z hz).edge hmax⟩
  rintro ⟨hr,hc,hh⟩
  refine ⟨mem_shadow.mpr ⟨hc,R,hr,Subset.rfl⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,T,ht,hzT,hwT,h1,h2,hne⟩ := hh _ hz
  refine ⟨_,h1,_,h2,by rw [card_insert_of_notMem hzT,ht];omega,
    by rw [card_insert_of_notMem hwT,ht];omega,
    ht.ge.trans (card_le_card (subset_inter (subset_insert _ _) (subset_insert _ _))),
    mem_insert_self _ _,by simp [hne,hzT],?_⟩
  intro i hi hiz
  have hiw : i ≠ w := fun he => hw (he ▸ hi)
  simp [hiz,hiw]

theorem closed_vertex_shadow [Fintype α] (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hh : ∀ A ∈ F, A.card = m+1 → x ∉ A → ∃ z ∈ A, ∀ w, UpperEdge m F z w → w ∈ A) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine mobile_face_shadow hd hdm hne hac hv (fun A ha => by have := hr A ha;omega)
    (x := x) ?_
  intro R hR
  obtain ⟨hr',hc,hesc⟩ := (MobileFace.iff_escape (fun A ha => by have := hr A ha;omega)).mp hR
  by_contra hx
  obtain ⟨z,hz,hh'⟩ := hh R hr' hc hx
  obtain ⟨w,hw,he⟩ := hesc z hz
  exact hw (hh' w he)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.MobileFace.iff_escape
#print axioms VCShadow.FieldProof.closed_vertex_shadow
