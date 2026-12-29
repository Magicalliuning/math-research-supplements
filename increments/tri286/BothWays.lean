import Pairing
import Short

namespace Tri286.Pairing
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

/-- Every earlier ray can obstruct at most three rows on a given ray.
Small colors cost at most v further rows. -/
theorem first_deadline {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (x : ℕ) :
    r x ≤ x/2+x%2+3*x+v := by
  let h := x/2+x%2
  let f (t : ℕ) := a (t*t+x)
  let low := (range (r x)).filter (fun t => h ≤ t ∧ f t < v)
  have count : low.card ≤ v := by
    have inj : Set.InjOn f ↑low := by
      intro i hi j hj e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      exact actual_left_injective (by dsimp [h] at *;omega : x≤2*i)
        (by dsimp [h] at *;omega : x≤2*j) e
    have sub : low.image f ⊆ range v := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp ht).2.2
    have := card_le_card sub
    rwa [card_image_of_injOn inj,card_range] at this
  let g (i : ℕ) := r i+(x-i)
  let b (i : ℕ) := r i+(x-i)/2
  have sub : range (r x) ⊆ (range h ∪ low) ∪
      ((range x).image r ∪ ((range x).image g ∪ (range x).image b)) := by
    intro t ht
    by_cases h₁ : t<h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr h₁))
    by_cases h₂ : f t < v
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,by omega,h₂⟩))
    obtain ⟨i,hi,e⟩ := earlier_Y r hr t x (by dsimp [h] at h₁;omega)
      (mem_range.mp ht) (le_of_not_gt h₂)
    have hin : i ∈ range x := mem_range.mpr (by omega)
    apply mem_union_right
    rcases e with e|e|e
    · exact mem_union_left _ (mem_image.mpr ⟨i,hin,e⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,hin,by dsimp [g];omega⟩))
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,hin,by dsimp [b];omega⟩))
  have a₁ := (card_union_le (range h) low).trans (Nat.add_le_add le_rfl count)
  have a₂ := (card_union_le ((range x).image g) ((range x).image b)).trans
    (Nat.add_le_add card_image_le card_image_le)
  have e := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a₁
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le a₂))))
  simp only [card_range,h] at e
  omega

/-- Outside any fixed band, each parity supplies marks on both sides with
a uniform linear bound on the actual rows. The sign is retained. -/
theorem marks_outside (v C a : ℕ) (ha : a<2) :
    (∃ n : ℕ, ∃ c : ℤ, |c| ≤ n ∧ V n c=v ∧ c < -(C:ℤ) ∧
      ((n:ℤ)+c).toNat%2=a ∧ n ≤ 14*C+11+v) ∧
    (∃ n : ℕ, ∃ c : ℤ, |c| ≤ n ∧ V n c=v ∧ (C:ℤ) < c ∧
      ((n:ℤ)+c).toNat%2=a ∧ n < 1024*(12*C+10+v)) := by
  choose r hr using fun i => actual_left_rays i v
  have cellAt (i : ℕ) :
      |(i:ℤ)-r i| ≤ r i ∧ V (r i) ((i:ℤ)-r i)=v := by
    have hi := (hr i).1
    refine ⟨by rw [abs_le];omega,?_⟩
    have e : (r i:ℤ)^2+r i+((i:ℤ)-r i) = ((r i*r i+i:ℕ):ℤ) := by push_cast;ring
    unfold V
    rw [e,Int.toNat_natCast]
    exact (hr i).2
  obtain ⟨⟨x,_,hx,px,l⟩,⟨y,_,hy,py,g⟩⟩ := both_sides hr 0 C a ha
  have de := first_deadline hr x
  have opp := Short.row_deadline r hr y
  exact ⟨⟨r x,_,(cellAt x).1,(cellAt x).2,by omega,by omega,by omega⟩,
    ⟨r y,_,(cellAt y).1,(cellAt y).2,by omega,by omega,by omega⟩⟩

end Tri286.Pairing
