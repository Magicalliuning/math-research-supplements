import FrameCounting

/-! Two adjacent crossing faces yield two extra rows on a frame. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}
  {P R Q : Finset α} {x : α}

/-- A bottom member witnessing a crossing d-set leaves the frame. -/
theorem FrameOn.cross_trace (h : FrameOn (larger d F) Q) (hq : Q.card = d+3)
    (hac : IsAC F) (hp : P ⊆ Q) (hc : P ∈ shadow d (bottom d F)) :
    Recorded F (Q.erase x) (insert x P) := by
  obtain ⟨hpc,A,ha,hpa⟩ := mem_shadow.mp hc
  obtain ⟨haf,hacard⟩ := mem_filter.mp ha
  have hna : ¬ A ⊆ Q := by
    intro haQ
    obtain ⟨B,hb,hab⟩ := h.inside haQ (by omega)
    rw [hac _ haf _ (mem_filter.mp hb).1 hab] at hacard
    exact (mem_filter.mp hb).2.ne hacard.symm
  have hlt := card_lt_card (show Q ∩ A ⊂ A from
    ⟨inter_subset_right,fun hh => hna (hh.trans inter_subset_left)⟩)
  have he := eq_of_subset_of_card_le (subset_inter hp hpa) (by omega)
  refine ⟨A,haf,?_⟩
  ext i
  have h1 := Finset.ext_iff.mp he i
  simp only [mem_inter,mem_erase,mem_insert] at h1 ⊢
  tauto

theorem FrameOn.mutual (h : FrameOn (larger d F) Q)
    (hp : P ⊆ Q) (hc : P.card = d) (hc' : R.card = d)
    (hu : (P ∪ R).card = d+1) (hx : x ∉ P ∪ R) (hxq : x ∈ Q) :
    Recorded F (insert x P) (insert x R) := by
  have hpc : (P \ R).card = 1 := by
    have h1 := card_sdiff_add_card_inter P R
    have h2 := card_union_add_card_inter P R
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hpc
  obtain ⟨hzp,hzn⟩ := mem_sdiff.mp (show z ∈ P \ R by rw [hz];simp)
  obtain ⟨B,hb,hzb,hsub,_⟩ := h z (hp hzp)
  refine ⟨B,(mem_filter.mp hb).1,?_⟩
  have hxz : x ≠ z := fun e => hx (mem_union_left _ (e.symm ▸ hzp))
  ext i
  rw [mem_inter,mem_inter]
  refine and_congr_right fun hi => ?_
  rcases mem_insert.mp hi with he | hi'
  · subst i
    exact iff_of_true (hsub (mem_erase.mpr ⟨hxz,hxq⟩)) (mem_insert_self _ _)
  by_cases he : i = z
  · subst i
    simp [hzb,hzn,Ne.symm hxz]
  · have hir : i ∈ R := by
      by_contra hn
      exact he (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hi',hn⟩))
    exact iff_of_true (hsub (mem_erase.mpr ⟨he,hp hi'⟩)) (mem_insert_of_mem hir)

theorem Tight.no_frame [Fintype α] (ht : Tight d F) (hd : 2 ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card = d+3)
    (hq : Q.card = d+3) (h : FrameOn (larger d F) Q) : False := by
  obtain ⟨P,R,hp,hr,hpc,hrc,hne,hu⟩ := h.adjacent_crossings hd hq ht hl hk
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ P ∪ R from fun hs => by
    have := card_le_card hs;omega)
  obtain ⟨hxq,hxn⟩ := mem_sdiff.mp hx
  obtain ⟨B,hb,_,hsub,huniq⟩ := h x hxq
  have huc : (Q.erase x).card = d+2 := by rw [card_erase_of_mem hxq];omega
  have hpv (A : Finset α) (ha : A ∈ F) (hs : Q.erase x ⊆ A) : A = B := by
    have := card_le_card hs
    exact huniq A (mem_filter.mpr ⟨ha,by omega⟩) hs
  have hxp : x ∉ P := fun hi => hxn (mem_union_left _ hi)
  have hxr : x ∉ R := fun hi => hxn (mem_union_right _ hi)
  have hxc : (insert x P).card = d+1 := by
    rw [card_insert_of_notMem hxp,(mem_shadow.mp hpc).1]
  have hyc : (insert x R).card = d+1 := by
    rw [card_insert_of_notMem hxr,(mem_shadow.mp hrc).1]
  obtain ⟨C,hc,hc'⟩ := h.inside (insert_subset_iff.mpr ⟨hxq,hp⟩) (by omega)
  obtain ⟨D,hD,hD'⟩ := h.inside (insert_subset_iff.mpr ⟨hxq,hr⟩) (by omega)
  have he : insert x P ≠ insert x R := by
    intro hh
    have hh' := congrArg (fun A : Finset α => A.erase x) hh
    exact hne (by simpa [erase_insert hxp,erase_insert hxr] using hh')
  have := ht.two_extra (by omega) hac hv hl (mem_filter.mp hb).1 hsub huc hpv
    hc hc' hxc (fun hs => notMem_erase _ _ (hs (mem_insert_self _ _)))
    (h.cross_trace hq hac hp hpc)
    hD hD' hyc (fun hs => notMem_erase _ _ (hs (mem_insert_self _ _)))
    (h.cross_trace hq hac hr hrc) he
    (h.mutual hp (mem_shadow.mp hpc).1 (mem_shadow.mp hrc).1 hu hxn hxq)
  omega

end VCShadow
#print axioms VCShadow.Tight.no_frame
