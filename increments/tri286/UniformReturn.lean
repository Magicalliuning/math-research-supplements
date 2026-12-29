import FiveGaps
import FourGaps

namespace Tri286.Pairing
open Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical
variable {v : ℕ} {r : ℕ → ℕ}

/-- The positive pair determines all later signs on its progression,
even when the distance between omitted columns is large. -/
theorem persistent_pair (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d)
    (miss : ∀ i, r i+C ≠ i+J) (other : ∀ i, r i+(C+d) ≠ i+J) :
    ∃ H : ℕ, ∀ x ≥ H, r x < x → r (x+d) < x+d →
      ∀ k : ℕ, r (x+k*d) ≤ x+k*d := by
  obtain ⟨A,per,exactness,_⟩ := balanced_period hr J C d hd miss other
  obtain ⟨B,agree⟩ := align hr J C
  refine ⟨A+B,fun x hx h₁ h₂ k => ?_⟩
  have u : src r J C x=0 := (agree x (by omega)).1.trans (if_neg (by omega))
  have w : src r J C (x+d)=0 :=
    (agree (x+d) (by omega)).1.trans (if_neg (by omega))
  have eq := exactness x (by omega)
  have hp : pair r J C d x=0 := by unfold pair;omega
  have out : src r J C (x+k*d)=0 := by
    cases k with
    | zero => simpa using u
    | succ k =>
      have h := (per x (by omega) k).trans hp
      unfold pair at h
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  rw [(agree (x+k*d) (by omega)).1] at out
  unfold src at out
  split at out <;> omega

theorem no_short_pair (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d ∧ d≤5)
    (miss : ∀ i, r i+C ≠ i+J) (other : ∀ i, r i+(C+d) ≠ i+J) :
    ∃ H : ℕ, ∀ x ≥ H, r x < x → x+d ≤ r (x+d) := by
  have tail : ∃ H, ∀ x ≥ H, pair r J C d x=1 := by
    by_cases e : d=5
    · subst d
      exact five_pair hr J C miss other
    exact four_pair hr J C d (by omega) miss other
  obtain ⟨H,h⟩ := tail
  obtain ⟨A,agree⟩ := align hr J C
  obtain ⟨B,b⟩ := exact_tail_Y r hr J C miss
  refine ⟨H+A+B,fun x hx h₀ => ?_⟩
  have u : src r J C x=0 := (agree x (by omega)).1.trans (if_neg (by omega))
  have e : src r J C x=mid r J C x+far r J C x := b x (by omega)
  have eq := h x (by omega)
  unfold pair at eq
  rw [(agree (x+d) (by omega)).1] at eq
  have : src r 0 0 (x+d)=1 := by omega
  unfold src at this
  split at this <;> omega

/-- A single criterion for any spacing, formulated on the fixed sign word.
The third sign is not needed at distances through five. -/
theorem sign_test (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (d : ℕ) (hd : 0<d)
    (recurs : ∀ H : ℕ, ∃ x ≥ H, r x < x ∧ r (x+d) < x+d ∧
      (d≤5 ∨ ∃ k : ℕ, x+k*d < r (x+k*d))) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨ (∃ n : ℕ, |c+d| ≤ n ∧ V n (c+d)=v) := by
  by_contra no
  let J := (-c).toNat
  let C := c.toNat
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro he
    exact no (Or.inl (occurs_at_Y r hr c x (by dsimp [J,C] at he;omega)))
  have other (x : ℕ) : r x+(C+d) ≠ x+J := by
    intro he
    exact no (Or.inr (occurs_at_Y r hr (c+d) x (by dsimp [J,C] at he;omega)))
  by_cases hs : d≤5
  · obtain ⟨H,h⟩ := no_short_pair hr J C d ⟨hd,hs⟩ miss other
    obtain ⟨x,hx,h₁,h₂,_⟩ := recurs H
    exact (h x hx h₁).not_gt h₂
  obtain ⟨H,h⟩ := persistent_pair hr J C d hd miss other
  obtain ⟨x,hx,h₁,h₂,hl⟩ := recurs H
  obtain ⟨k,hk⟩ := hl.resolve_left hs
  exact (h x hx h₁ h₂ k).not_gt hk

end Tri286.Pairing
