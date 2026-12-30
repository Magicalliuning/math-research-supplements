import ClipTransfer

/-!
# A collision after a second deletion

Each long double row may be shortened to any set of size m-1.
The negative lift of such a row must have a point outside Q by
incomparability. This supplies the extra point for the shadow.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m d : ℕ} {Q X Y : Finset α} {x : α}

theorem clipped_double_lift (hdm : d+1 ≤ m) (hac : IsAC F)
    (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q)
    (hX : X ∈ double x (traces Q F)) (hyX : Y ⊆ X)
    (hcY : Y.card = min (m-1) X.card) :
    Fits d (m-1) Q Y (double x (traces Q (shadow (d+1) F))) := by
  obtain ⟨hxn,hlo,hup⟩ := mem_double.mp hX
  obtain ⟨A,ha,hA⟩ := mem_image.mp hup
  obtain ⟨B,hb,hB⟩ := mem_image.mp hlo
  have hxa : x ∈ A := (mem_inter.mp (show x ∈ Q ∩ A by rw [hA];simp)).2
  have hlx : Q ∩ A.erase x = X := by
    have he : Q ∩ A.erase x = (Q ∩ A).erase x := by
      ext i
      simp only [mem_erase,mem_inter]
      tauto
    rw [he,hA,erase_insert hxn]
  by_cases hxsize : m ≤ X.card
  · have hBnot : ¬ B ⊆ Q := by
      intro hbq
      have heb : B = X := (inter_eq_right.mpr hbq).symm.trans hB
      have hba := heb.subset.trans ((subset_insert x X).trans (hA.symm.subset.trans inter_subset_right))
      exact hxn (heb.subset ((hac B hb A ha hba).symm ▸ hxa))
    have heY : Y.card = m-1 := hcY.trans (min_eq_left (by omega))
    have hxq : X ⊆ Q := hB.symm.subset.trans inter_subset_left
    refine ⟨Y,heY,inter_eq_right.mpr (hyX.trans hxq),?_⟩
    intro T ht htc
    have hT := ht.trans hyX
    have hxt : x ∉ T := fun hh => hxn (hT hh)
    refine mem_double.mpr ⟨fun hh => hxt (mem_inter.mp hh).2,?_,?_⟩
    · have hsub : Q ∩ T ⊆ Q ∩ B := inter_subset_right.trans (hT.trans hB.symm.subset)
      have hp := card_pos.mpr (sdiff_nonempty.mpr hBnot)
      have heT : Q ∩ T = T := inter_eq_right.mpr (hT.trans hxq)
      exact complete_trace hsub (by rw [heT,htc];omega) (by rw [heT,htc];omega) hb
    have hf : insert x T ∈ shadow (d+1) F := mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hxt,htc],A,ha,
        (insert_subset_insert _ hT).trans (hA.symm.subset.trans inter_subset_right)⟩
    exact mem_image.mpr ⟨_,hf,inter_insert_of_mem hx⟩
  have heY := eq_of_subset_of_card_le hyX (by omega)
  subst Y
  obtain ⟨L,hla,hc,he⟩ := fit_inside (Q := Q) (A := A.erase x)
    (show (Q ∩ A.erase x).card ≤ m-1 by rw [hlx];omega)
    (by rw [card_erase_of_mem hxa];have := hl A ha;omega)
  rw [hlx] at he
  refine ⟨L,hc,he,?_⟩
  intro T ht htc
  have hxt : x ∉ T := fun hh => notMem_erase _ _ (hla (ht hh))
  refine mem_double.mpr ⟨fun hh => hxt (mem_inter.mp hh).2,?_,?_⟩
  · have hsub : Q ∩ T ⊆ Q ∩ B := by
      rw [hB,← he]
      exact inter_subset_inter Subset.rfl ht
    apply complete_trace hsub ((card_le_card inter_subset_right).trans (by omega)) _ hb
    have hsplit (S : Finset α) : (S \ Q).card + (Q ∩ S).card = S.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter S Q
    have hlq := hsplit L
    have hbq := hsplit B
    have htq := hsplit T
    rw [he] at hlq
    rw [hB] at hbq
    have := hl B hb
    have := card_le_card (sdiff_subset_sdiff_left Q ht)
    omega
  have hf : insert x T ∈ shadow (d+1) F :=
    mem_shadow.mpr ⟨by rw [card_insert_of_notMem hxt,htc],A,ha,
      insert_subset_iff.mpr ⟨hxa,ht.trans (hla.trans (erase_subset _ _))⟩⟩
  exact mem_image.mpr ⟨_,hf,inter_insert_of_mem hx⟩

theorem clipped_double_collision [Fintype α] (hdm : d+1 < m) (hac : IsAC F)
    (hv : F.vcDim ≤ d+1) (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q)
    (he : (double x (traces Q (shadow (d+1) F))).card < (double x (traces Q F)).card)
    {w : α → ℕ} (hw : Function.Injective w) :
    ∃ X ∈ double x (traces Q F), ∃ Y ∈ double x (traces Q F), ∃ T,
      X ≠ Y ∧ m ≤ X.card ∧ TopRow w (m-1) X T ∧ TopRow w (m-1) Y T := by
  have hfit := fun X (hX : X ∈ double x (traces Q F)) Y (hh : Y ⊆ X)
      (hc : Y.card = min (m-1) X.card) => clipped_double_lift hdm.le hac hl hx hX hh hc
  obtain ⟨A,ha,B,hb,T,hn,hbig,hta,htb⟩ := clip_collision
    (show d ≤ m-1 by omega) (double_vc (traces_vc hv Q) x) (by omega) hfit he hw
  exact ⟨A,ha,B,hb,T,hn,by omega,hta,htb⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.clipped_double_lift
#print axioms VCShadow.FieldProof.clipped_double_collision
