import Window

/-! No two nonpositive columns can both omit 2. This uses the count bound
in the parent reduction and a forced loss in the translated search. -/
namespace Tri286.Search
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma small_inputs (j : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ x, x ∈ E ↔ entry j x 0 < 2 := by
  obtain ⟨B,hb⟩ := tail_cells_Y j 0 2
  let E := (range B).filter (fun x => entry j x 0 < 2)
  have he (x : ℕ) : x ∈ E ↔ entry j x 0 < 2 := by
    rw [show E = _ from rfl,mem_filter,mem_range]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    by_contra! hn
    have : 2 ≤ entry j x 0 := by simpa [entry] using (hb x hn).2
    omega
  let f (x : ℕ) := entry j x 0
  have hin : Function.Injective f := by
    intro x y h
    by_contra hn
    simp only [f,entry,add_zero] at h
    apply distinct_on_conflict (by omega : x ≤ 2*(x+j)) (by omega : y ≤ 2*(y+j))
      (by omega) _ h
    right
    left
    dsimp
    omega
  have sub : E.image f ⊆ range 2 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((he x).mp hx)
  have := card_le_card sub
  rw [card_image_of_injective _ hin,card_range] at this
  exact ⟨E,this,he⟩

lemma first_lower (j : ℕ) : ∃ z, entry j z 0 < 2 ∧ ∀ i < z, 2 ≤ entry j i 0 := by
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨u,_,hu⟩ := nonpositive_Q r hr
  have h : ∃ z, entry j z 0 < 2 := by
    refine ⟨u j,?_⟩
    have he := (at_entry (v:=0) hr (u j) j 0).mpr (by simpa using hu j)
    omega
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => le_of_not_gt (Nat.find_min h hi)⟩

lemma perfect_if_two {r : ℕ → ℕ} (hr : rays 2 r) (j d : ℕ) (hd : 0 < d)
    (miss : ∀ i, r i ≠ i+j)
    (other : ∀ i, r i ≠ i+j+d) (x : ℕ) : ExactAt r j x := by
  obtain ⟨E,hE,mem⟩ := small_inputs j
  have lower (t : ℕ) (ht : t ∉ E) : 2*0 ≤ t ∧ 2 ≤ a ((t+j-0)*(t+j-0)+t) := by
    have h := le_of_not_gt (mt (mem t).mpr ht)
    exact ⟨by omega,by simpa [entry] using h⟩
  have hm (i : ℕ) : r i+0 ≠ i+j := by simpa using miss i
  have bound := cover_Y r hr j 0 hm E lower
  unfold ExactAt
  simp only [← mem x]
  have hx := bound x
  simp only [add_zero] at hx
  unfold RowAt FarAt
  refine le_antisymm hx ?_
  by_contra! he
  have hc : ({d} : Finset ℕ).card+({x} : Finset ℕ).card < E.card := by
    apply (resources_Y r hr j 0 hm {d} E {x} (by simp; omega) ?_ ?_).1
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      simpa using other
    intro t
    have := bound t
    simp only [mem_singleton,add_zero] at this ⊢
    by_cases h : t=x
    · subst t
      rw [if_pos rfl]
      omega
    rw [if_neg h,add_zero]
    exact this
  rw [card_singleton,card_singleton] at hc
  omega

theorem hit_pair (j d : ℕ) (hd : 0 < d) :
    (∃ n : ℕ, |-(j:ℤ)| ≤ n ∧ V n (-(j:ℤ))=2) ∨
    (∃ n : ℕ, |-((j:ℤ)+d)| ≤ n ∧ V n (-((j:ℤ)+d))=2) := by
  choose r hr using fun i => actual_left_rays i 2
  by_contra h
  have miss (i : ℕ) : r i ≠ i+j := by
    intro he
    exact h (Or.inl (occurs_at_Y r hr _ i (by omega)))
  have other (i : ℕ) : r i ≠ i+j+d := by
    intro he
    exact h (Or.inr (occurs_at_Y r hr _ i (by omega)))
  obtain ⟨z,start,first⟩ := first_lower j
  obtain ⟨x,_,_,bad⟩ := window_loss hr start first (fun i _ => miss i)
  exact bad (perfect_if_two hr j d hd miss other x)

theorem two_nonpositive (c e : ℤ) (hce : c < e) (he : e ≤ 0) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=2) ∨ (∃ n : ℕ, |e| ≤ n ∧ V n e=2) := by
  have h := hit_pair (-e).toNat (e-c).toNat (by omega)
  rw [show -(((-e).toNat:ℤ)+(e-c).toNat)=c by omega,
      show -((-e).toNat:ℤ)=e by omega] at h
  exact h.symm

end Tri286.Search
