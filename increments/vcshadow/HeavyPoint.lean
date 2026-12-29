import QuadraticSupport

/-!
# A larger column yields a shorter bound than extracting the whole sunflower

In a VC-one antichain with at least two points in every row, if every
column has size at most L and the number of rows exceeds 2L, every row
has a private point. The remaining coordinates must cover every row.
-/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A Q : Finset α} {L s : ℕ} {x y : α}

def occurs (F : Finset (Finset α)) (x : α) := F.filter fun A => x ∈ A

theorem occurs_ordered (hv : F.vcDim ≤ 1) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hm : ∀ i, (occurs F i).card ≤ L) (hn : 2*L < F.card) :
    occurs F x ⊆ occurs F y ∨ occurs F y ⊆ occurs F x := by
  have hlt := (card_union_le (occurs F x) (occurs F y)).trans
    (Nat.add_le_add (hm x) (hm y))
  obtain ⟨R,hr⟩ := sdiff_nonempty.mpr
    (show ¬ F ⊆ occurs F x ∪ occurs F y from fun h => by
      have := (card_le_card h).trans hlt;omega)
  obtain ⟨hrF,hrn⟩ := mem_sdiff.mp hr
  have hxR : x ∉ R := fun h => hrn (mem_union_left _ (mem_filter.mpr ⟨hrF,h⟩))
  have hyR : y ∉ R := fun h => hrn (mem_union_right _ (mem_filter.mpr ⟨hrF,h⟩))
  have he (i : α) (hi : i ∉ R) : occurs F i = col F R i := by
    ext B
    simp [occurs,mem_col,hi]
  rw [he x hxR,he y hyR]
  exact comparable hv hrF (mem_col.mpr ⟨ha,fun h => hxR (h.mp hx)⟩)
    (mem_col.mpr ⟨ha,fun h => hyR (h.mp hy)⟩)

theorem private_point (hac : IsAC F) (hv : F.vcDim ≤ 1) (ha : A ∈ F)
    (ha' : A.Nonempty) (hm : ∀ i, (occurs F i).card ≤ L) (hn : 2*L < F.card) :
    ∃ i ∈ A, ∀ B ∈ F, i ∈ B → B = A := by
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image (fun j => (occurs F j).card) ha'
  refine ⟨i,hi,?_⟩
  intro B hb hib
  refine (hac _ ha _ hb ?_).symm
  intro j hj
  have hsub : occurs F i ⊆ occurs F j := by
    rcases occurs_ordered hv ha hi hj hm hn with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin j hj)).symm.subset
  exact (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,hib⟩))).2

theorem heavy_point (hac : IsAC F) (hv : F.vcDim ≤ 1) (hl : Large 1 F)
    (hs : ∀ A ∈ F, A ⊆ Q) (hslack : Q.card ≤ F.card+s)
    (hn : 2*L < F.card) (hbig : s*L < F.card) :
    ∃ i, L < (occurs F i).card := by
  classical
  by_contra! hm
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < A.card by have := hl A ha;omega)
  let _inst : Nonempty α := ⟨x⟩
  have hex (B : Finset α) (hb : B ∈ F) : ∃ i ∈ B, ∀ C ∈ F, i ∈ C → C = B :=
    private_point hac hv hb (card_pos.mp (by have := hl B hb;omega)) hm hn
  choose! f hf ho using hex
  let R := F.image f
  have hi : Set.InjOn f F := by
    intro B hb C hc he
    exact ho C hc B hb (he ▸ hf B hb)
  have hR : R ⊆ Q := by
    intro i hi'
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hi'
    exact hs B hb (hf _ hb)
  have hrest : (Q \ R).card ≤ s := by
    have hsize : R.card = F.card := card_image_of_injOn hi
    have := card_sdiff_add_card_eq_card hR
    omega
  have hcover : F ⊆ (Q \ R).biUnion (occurs F) := by
    intro B hb
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (B.erase (f B)).card by
      have := hl B hb
      have := card_erase_add_one (hf B hb)
      omega)
    obtain ⟨hne,hjb⟩ := mem_erase.mp hj
    have hjr : j ∉ R := by
      intro he
      obtain ⟨C,hc,hfc⟩ := mem_image.mp he
      have hbc := ho C hc B hb (hfc.symm ▸ hjb)
      exact hne (hfc.symm.trans (congrArg f hbc.symm))
    exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hs B hb hjb,hjr⟩,mem_filter.mpr ⟨hb,hjb⟩⟩
  have hle : F.card ≤ ∑ _i ∈ Q \ R, L :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun i _ => hm i))
  rw [sum_const,smul_eq_mul] at hle
  exact hbig.not_ge (hle.trans (Nat.mul_le_mul_right _ hrest))

end VCShadow.Columns
#print axioms VCShadow.Columns.heavy_point
