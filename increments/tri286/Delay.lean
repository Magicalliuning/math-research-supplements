import Gate

namespace Tri286.Gate
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag Tri286.Parity
open scoped Classical

/-- For either sign, at most B+1 absolute distances can receive v
within B rows of the start of the corresponding column. -/
theorem early_count (v B : ℕ) (side : Bool) (D : Finset ℕ)
    (h : ∀ d ∈ D, hitBy v (if side then (d:ℤ) else -(d:ℤ)) (d+B)) :
    D.card ≤ B+1 := by
  let c (d : ℕ) := if side then (d:ℤ) else -(d:ℤ)
  have aux (d : ℕ) : ∃ t : ℕ, d ∈ D → |c d| ≤ (t:ℤ) ∧ t≤d+B ∧ V t (c d)=v := by
    by_cases hd : d ∈ D
    · obtain ⟨t,ht⟩ := h d hd
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun e => (hd e).elim⟩
  choose t ht using aux
  have bound (d : ℕ) (hd : d ∈ D) : d ≤ t d ∧ t d-d ≤ B := by
    have hh := ht d hd
    simp [c,abs_le] at hh
    split_ifs at hh <;> omega
  let w (d : ℕ) := t d-d
  have sub : D.image w ⊆ range (B+1) := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (bound d hd).2)
  have inj : Set.InjOn w ↑D := by
    intro d hd e he eq
    have bd := (bound d hd).1
    have be := (bound e he).1
    dsimp [w] at eq
    obtain ⟨h₁,_,v₁⟩ := ht d hd
    obtain ⟨h₂,_,v₂⟩ := ht e he
    obtain ⟨hx,ex,ax⟩ := label_eq (c d) _ h₁
    obtain ⟨hy,ey,ay⟩ := label_eq (c e) _ h₂
    by_contra hn
    apply distinct_on_conflict hx hy (by omega) _ (ax.symm.trans ((v₁.trans v₂.symm).trans ay))
    dsimp [Conflict,c] at *
    split_ifs at * <;> omega
  have b := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at b

theorem no_constant_wait (v B : ℕ) (side : Bool) :
    ∃ d ≤ B+1, ¬ hitBy v (if side then (d:ℤ) else -(d:ℤ)) (d+B) := by
  by_contra! h
  have b := early_count v B side (range (B+2)) (fun i hi => h i (by have := mem_range.mp hi;omega))
  rw [card_range] at b
  omega

/-- The rank hypothesis gives a linear deadline, including the center.
No bound is assumed on the rank constants across different values. -/
theorem linear_deadline {v K : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (h : ranks r K) (c : ℤ) :
    hitBy v c (3*c.natAbs+12*K+3) := by
  obtain ⟨x,hx⟩ := ray_label hr c (cover_ranked hr h c)
  have valid : |c| ≤ (r x:ℤ) := by rw [abs_le];have := (hr x).1;omega
  have val := (label_eq c (r x) valid).2.2
  rw [show ((r x:ℤ)+c).toNat=x by omega] at val
  refine ⟨r x,valid,?_,val.trans (hr x).2⟩
  have hsum := total_count r x
  rcases le_or_gt x (r x) with hl|hp
  · have hh := h.2 x hl
    have drop := bounded_drop (row_inj_Y r hr) h.1 0 x (Nat.zero_le _)
    have h₀ : (rights r 0).card=0 := by simp [rights]
    omega
  have hc : 7*(lefts r x).card ≤ 5*x+15*K+5 := by
    have hh := count_bound hr h x
    have h₁ := mul_le_mul_of_nonneg_right sqrt_bounds_Q.1.le
      (Nat.cast_nonneg (α:=ℝ) (lefts r x).card)
    exact_mod_cast (show 7*((lefts r x).card:ℝ) ≤ 5*x+15*(K:ℝ)+5 by linarith)
  have := h.1 x hp
  omega

end Tri286.Gate
