import Pairing

namespace Tri286.Pairing
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

lemma mixed_progressions {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : d=1 ∨ d=2) (b : ℕ) :
    (∃ k, b+k*d+J < r (b+k*d)+C) ∧
    (∃ k, r (b+k*d)+C < b+k*d+J) := by
  have prog (x : ℕ) (lo : b ≤ x) (p : x%2=b%2) : ∃ k, b+k*d=x := by
    rcases hd with e|e
    · exact ⟨x-b,by rw [e];omega⟩
    exact ⟨(x-b)/2,by rw [e];omega⟩
  obtain ⟨⟨x,hx,_,px,lt⟩,⟨y,hy,_,py,gt⟩⟩ :=
    both_sides hr b (J+C) (b%2) (by omega)
  obtain ⟨k,hk⟩ := prog x (by omega) px
  obtain ⟨l,hl⟩ := prog y (by omega) py
  exact ⟨⟨k,by rw [hk];omega⟩,⟨l,by rw [hl];omega⟩⟩

/-- The indicator of left marks at x+d is eventually the complement
of the opposite output indicator at x. No density assumption is needed. -/
theorem short_pair {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : d=1 ∨ d=2)
    (miss : ∀ x, r x+C ≠ x+J)
    (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H : ℕ, ∀ x ≥ H,
      (if x+d+J < r (x+d)+C then (1:ℕ) else 0) +
        (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) = 1 := by
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let L (x : ℕ) := if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0
  let Y (x : ℕ) := if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then (1:ℕ) else 0
  obtain ⟨H,h⟩ := exact_tail_Y r hr J C miss
  obtain ⟨B,b⟩ := shifted_tail_Y r hr J C d other
  refine ⟨H+B,fun x hx => ?_⟩
  have eq := difference_Y U L Y (H+B) d (fun i hi => h i (by omega))
    (fun i hi => b i (by omega)) x
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := mixed_progressions hr J C d hd (x+d)
  have a₁ := eq k hx
  have a₂ := eq l hx
  have h₁ : U (x+d+k*d)=1 := if_pos hk
  have h₂ : U (x+d+l*d)=0 := if_neg (by omega)
  have h₃ : Y (x+l*d) ≤ 1 := by unfold Y;split <;> omega
  change U (x+d)+Y x=1
  omega

/-- In particular, the two gaps cannot coexist if there are arbitrarily
late right pairs at that spacing. -/
theorem paired_cover {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (d : ℕ) (hd : d=1 ∨ d=2)
    (pairs : ∀ H : ℕ, ∃ x ≥ H, c < (x:ℤ)-r x ∧ c < (x:ℤ)+d-r (x+d)) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨
    (∃ n : ℕ, |c+d| ≤ n ∧ V n (c+d)=v) := by
  by_contra no
  let J := (-c).toNat
  let C := c.toNat
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro he
    exact no (Or.inl (occurs_at_Y r hr c x (by dsimp [J,C] at he;omega)))
  have other (x : ℕ) : r x+(C+d) ≠ x+J := by
    intro he
    exact no (Or.inr (occurs_at_Y r hr (c+d) x (by dsimp [J,C] at he;omega)))
  obtain ⟨H,h⟩ := short_pair hr J C d hd miss other
  obtain ⟨B,b⟩ := exact_tail_Y r hr J C miss
  obtain ⟨x,hx,h₁,h₂⟩ := pairs (H+B)
  have h' := h x (by omega)
  have b' := b x (by omega)
  have n₁ : ¬ x+J < r x+C := by dsimp [J,C];omega
  have n₂ : ¬ x+d+J < r (x+d)+C := by dsimp [J,C];omega
  rw [if_neg n₁] at b'
  rw [if_neg n₂] at h'
  omega

end Tri286.Pairing
