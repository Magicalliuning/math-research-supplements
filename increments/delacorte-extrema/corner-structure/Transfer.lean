import ThreeCorners
namespace DelacorteRadialBound.Nine
open Finset

/-- Retain the actual isometry so that a geometric fact about a
    representative can also be read on the original board. -/
theorem normal_isometry (q : Layout) (t : 298864 ≤ siteScore q) :
    ∃ h : Equiv.Perm (Cell 9), GridR1.PreservesDistance h ∧ normal (q.trans h) := by
  let r := q.trans (place (q 59))
  have eq : siteScore r = siteScore q := kept _ (iso _) _
  have c : r 59 = (0,0) := choose _ (location9 q t).1
  have b := (location9 r (by omega)).2.1
  have a := (location9 r (by omega)).2.2
  have u : r 71 ≠ (0,0) := c ▸ r.injective.ne (by decide : (71 : Label 9) ≠ 59)
  have v : r 79 ≠ (0,0) := c ▸ r.injective.ne (by decide : (79 : Label 9) ≠ 59)
  have w := r.injective.ne (by decide : (79 : Label 9) ≠ 71)
  have cases' : ∀ y : Cell 9, corner y → y ≠ (0,0) →
      y = (0,8) ∨ y = (8,0) ∨ y = (8,8) := by unfold corner; decide +kernel
  have aux1 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (0,8) → y ∈ near := by
    unfold rim corner; decide +kernel
  have aux2 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (8,0) → swap y ∈ near := by
    unfold rim corner; decide +kernel
  have aux3 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (8,8) → y ∈ far ∨ swap y ∈ far := by
    unfold rim corner; decide +kernel
  have c' : (r.trans swap) 59 = (0,0) := by rw [Equiv.trans_apply,c];rfl
  have symmetry : GridR1.PreservesDistance ((place (q 59)).trans swap) :=
    fun i j => (swap_isometry _ _).trans (iso (q 59) i j)
  rcases cases' _ b u with h|h|h
  · rw [h] at w
    exact ⟨place (q 59),iso _,c,.inl ⟨h,aux1 _ a v w⟩⟩
  · rw [h] at w
    exact ⟨(place (q 59)).trans swap,symmetry,c',.inl ⟨by change swap (r 71) = _; rw [h]; rfl,aux2 _ a v w⟩⟩
  · rw [h] at w
    rcases aux3 _ a v w with l|l
    · exact ⟨place (q 59),iso _,c,.inr ⟨h,l⟩⟩
    · exact ⟨(place (q 59)).trans swap,symmetry,c',.inr ⟨by change swap (r 71) = _; rw [h]; rfl,l⟩⟩

theorem diameter (s : Cell 9) :
    corner s ↔ ∃ t : Cell 9, GridR1.distSq s t = 128 := by
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨(s.1.rev,s.2.rev),?_⟩
    have f : ∀ a : Fin 9, (a=0 ∨ a=8) →
        ((a.val:ℤ) - a.rev.val)^2 = 64 := by decide +kernel
    unfold GridR1.distSq GridR1.X GridR1.Y
    rw [f _ hx,f _ hy]; rfl
  rintro ⟨t,e⟩
  have f : ∀ a b : Fin 9, ((a.val:ℤ) - b.val)^2 ≤ 64 ∧
      (((a.val:ℤ) - b.val)^2 = 64 → a=0 ∨ a=8) := by decide +kernel
  obtain ⟨u,v⟩ := f s.1 t.1
  obtain ⟨w,z⟩ := f s.2 t.2
  unfold GridR1.distSq GridR1.X GridR1.Y at e
  exact ⟨v (by omega),z (by omega)⟩

theorem corner_back {h : Equiv.Perm (Cell 9)} (iso : GridR1.PreservesDistance h)
    (s : Cell 9) (hs : corner (h s)) : corner s := by
  obtain ⟨t,ht⟩ := (diameter _).mp hs
  obtain ⟨t,rfl⟩ := h.surjective t
  exact (diameter s).mpr ⟨t,(iso s t).symm.trans ht⟩

theorem normalized_high (q : Layout) (nf : normal q) (high : 298864 < siteScore q) :
    allCorner q := by
  obtain ⟨a,⟨b,c⟩|h⟩ := filter_frame q nf high.le
  · simp only [shortNear,mem_insert,mem_singleton] at c
    rcases c with t|t|t|t|t
    · exact False.elim (high.not_ge (near_bound q a b (.inl t)))
    · have := east_edge q a b (.inl t); omega
    · exact False.elim (high.not_ge (near_bound q a b (.inr t)))
    · have := east_edge q a b (.inr t); omega
    exact ⟨a,.inl ⟨b,t⟩⟩
  exact ⟨a,.inr h⟩

theorem corner_representative (q : Layout) (high : 298864 < siteScore q) :
    ∃ h : Equiv.Perm (Cell 9), GridR1.PreservesDistance h ∧
      siteScore (q.trans h) = siteScore q ∧ allCorner (q.trans h) := by
  obtain ⟨h,ih,nf⟩ := normal_isometry q high.le
  have eq := kept h ih q
  exact ⟨h,ih,eq,normalized_high _ nf (by omega)⟩

theorem forced_corners (q : Layout) (high : 298864 < siteScore q) :
    corner (q 59) ∧ corner (q 71) ∧ corner (q 79) := by
  obtain ⟨h,ih,_,_,cases⟩ := corner_representative q high
  have init := location9 q high.le
  refine ⟨init.1,init.2.1,corner_back ih _ ?_⟩
  change corner ((q.trans h) 79)
  rcases cases with ⟨_,e|e⟩|⟨_,e⟩ <;> rw [e] <;> unfold corner <;> decide
end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.forced_corners
#print axioms DelacorteRadialBound.Nine.corner_representative
#print axioms DelacorteRadialBound.Nine.forced_corners
