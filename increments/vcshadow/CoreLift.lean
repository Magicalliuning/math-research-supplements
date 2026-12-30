import TraceCoreObstruction

/-!
# Obstructions in an exchange family lift in two ways

One can put either endpoint back into the coordinate set. The new
coordinate gets its double trace from the other endpoint, and the
other coordinates retain their witnesses with one extra point.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {m : ℕ} {x y : α} {Q : Finset α}

theorem TallCore.raise (h : TallCore m G Q)
    (hrows : ∀ A ∈ G, x ∉ A ∧ insert x A ∈ F ∧
      ∃ B ∈ F, x ∉ B ∧ Q ∩ B = Q ∩ A) :
    TallCore (m+1) F (insert x Q) := by
  have hpos (T : Finset α) (ht : T ∈ traces Q G) :
      x ∉ T ∧ T ∈ traces (insert x Q) F ∧ insert x T ∈ traces (insert x Q) F := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,h1,B,hB,hxb,he⟩ := hrows _ ha
    exact ⟨fun hi => hx (mem_inter.mp hi).2,
      mem_image.mpr ⟨B,hB,(insert_inter_of_notMem hxb).trans he⟩,
      mem_image.mpr ⟨_,h1,(insert_inter_distrib _ _ _).symm⟩⟩
  refine ⟨insert_nonempty _ _,?_⟩
  intro z hz
  by_cases he : z = x
  · subst z
    obtain ⟨A,ha,hc⟩ := h.high
    exact ⟨Q ∩ A,mem_double.mpr (hpos _ (mem_image_of_mem _ ha)),hc⟩
  obtain ⟨T,hT,hc⟩ := h.2 z ((mem_insert.mp hz).resolve_left he)
  obtain ⟨hzT,ht,hi⟩ := mem_double.mp hT
  obtain ⟨hx,_,hp⟩ := hpos _ ht
  have hh := (hpos _ hi).2.2
  rw [insert_comm] at hh
  exact ⟨insert x T,mem_double.mpr ⟨by simp [he,hzT],hp,hh⟩,
    by rw [card_insert_of_notMem hx];omega⟩

theorem TallCore.exchange_left (h : TallCore m (twins x y F) Q) (hac : IsAC F) :
    TallCore (m+1) F (insert x Q) := by
  have hy : y ∉ Q := by
    intro hh
    obtain ⟨A,ha,hi⟩ := mem_used.mp (h.used hh)
    exact (twins_lift hac ha).2.1 hi
  apply h.raise
  intro A ha
  obtain ⟨hx,_,h1,h2,hne⟩ := (twins_iff hac).mp ha
  exact ⟨hx,h1,_,h2,by simp [hx,hne],inter_insert_of_notMem hy⟩

theorem TallCore.exchange_right (h : TallCore m (twins x y F) Q) (hac : IsAC F) :
    TallCore (m+1) F (insert y Q) ∧ x ∉ insert y Q := by
  have hx : x ∉ Q := by
    intro hh
    obtain ⟨A,ha,hi⟩ := mem_used.mp (h.used hh)
    exact (twins_lift hac ha).1 hi
  obtain ⟨w,hw⟩ := h.1
  obtain ⟨B,hb,_⟩ := mem_used.mp (h.used hw)
  have hn := ((twins_iff hac).mp hb).2.2.2.2
  refine ⟨h.raise ?_,by simp [hx,hn]⟩
  intro A ha
  obtain ⟨_,hy,h1,h2,_⟩ := (twins_iff hac).mp ha
  exact ⟨hy,h2,_,h1,by simp [hy,hn.symm],inter_insert_of_notMem hx⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TallCore.exchange_left
#print axioms VCShadow.FieldProof.TallCore.exchange_right
