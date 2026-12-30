import Mathlib.Tactic

/- Local certificates for the ten-clique lift. The incidence geometry and
the reduction to these hypotheses are in the accompanying note. -/
namespace TenLift
open Finset

theorem local_cap (p r : ℕ) (edges : 3*p+r = 45) (parity : 5 ≤ r) :
    p ≤ 13 ∧ (p = 13 → r = 6) := by omega

theorem local_full (f d x y : ℕ) (pack : f+x = 13)
    (leave : d+y = 6) (cut : 2*x+y = 25) :
    1 ≤ d ∧ 1 ≤ f ∧ f ≤ 3 ∧ 2*f+d = 7 ∧ (d = 1 ↔ f = 3) := by
  omega

/-- The fixed projection intersection has size c. Each local count d
includes its distinguished edge when this edge contributes to c. -/
theorem projected (m c leak whole : ℕ) (d f : Fin m → ℕ)
    (cut : ∀ i, 2*f i + d i = 7)
    (lower : ∀ i, 1 ≤ f i ∧ 1 ≤ d i)
    (ld : (∑ i, d i) = leak+c)
    (lf : (∑ i, f i) = whole) :
    m ≤ leak+c ∧ m ≤ whole ∧ whole ≤ 3*m ∧
    (leak+c=m ↔ whole=3*m) := by
  have h := sum_congr (s₁ := univ) rfl (fun (i : Fin m) _ => cut i)
  rw [sum_add_distrib, ← mul_sum, ld, lf] at h
  have hd := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => (lower i).2)
  have hf := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => (lower i).1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h hd hf
  omega

theorem projection_penalty (m k c leak : ℕ) (hk : 3*k ≤ m)
    (joint : m ≤ leak+c) (bound : c ≤ 2*k) : m-3*k+k ≤ leak := by omega

theorem simultaneous_extrema (m k c leak f core : ℕ)
    (hk : 3*k ≤ m) (hc : c ≤ 3*k) (hf : core ≤ k)
    (all : c = 3*k ↔ core = k)
    (lower : m ≤ leak+c) (upper : f ≤ 3*m)
    (opt : leak+c = m ↔ f = 3*m) :
    m-3*k ≤ leak ∧ f+core ≤ 3*m+k ∧
      (leak=m-3*k ↔ f+core=3*m+k) := by omega

/-- A triangle in the base must already contain an edge of the
projected maximum packing. Recoloring other edges blue cannot create
a new one-blue base triangle. -/
theorem old_one_blue {ι : Type*} (first final : Finset ι)
    (h : first ⊆ final) (hit : first.Nonempty) (one : final.card = 1) :
    first.card = 1 := by
  have h₁ := card_le_card h
  have h₂ := card_pos.mpr hit
  omega

/-- Numerical lexicographic upper bound in the four successive slices. -/
theorem upper_lex (b k a t x y z w : ℕ)
    (first : x ≤ 13*b+k)
    (second : x=13*b+k → y ≤ b+a)
    (third : 2*y+z+3*x ≤ 45*b)
    (fourth : x=13*b+k → y=b+a → w ≤ 12*b+t) :
    x < 13*b+k ∨
    (x=13*b+k ∧ y < b+a) ∨
    (x=13*b+k ∧ y=b+a ∧ z < 4*b-3*k-2*a) ∨
    (x=13*b+k ∧ y=b+a ∧ z=4*b-3*k-2*a ∧ w ≤ 12*b+t) := by omega

theorem red_saturation (b k a t z : ℕ)
    (h : 3*(13*b+k)+2*(b+a)+z = 45*b) :
    z=4*b-3*k-2*a ∧ 13*b+k-((b+a)+(12*b+t))=k-(a+t) := by omega

theorem linear_gap (b v k : ℕ) (hb : 3*k ≤ b) (recurrence : v=13*b+k) :
    120*(45*b-3*v) ≥ 13*(45*b)+v := by omega

theorem transfer_two (old ask : ℕ) (total : old+ask ≤ 2)
    (one : 1 ≤ old) : ask+1 ≤ 2 := by omega

theorem support_price (m k : ℕ) (h : 3*k ≤ m) :
    20*(3*k)+21*(m-3*k) = 20*m+(m-3*k) ∧
    20*m+(m-3*k) ≤ 2*(13*m+k) := by omega
end TenLift

#print axioms TenLift.local_cap
#print axioms TenLift.local_full
#print axioms TenLift.projected
#print axioms TenLift.projection_penalty
#print axioms TenLift.simultaneous_extrema
#print axioms TenLift.old_one_blue
#print axioms TenLift.upper_lex
#print axioms TenLift.red_saturation
#print axioms TenLift.linear_gap
#print axioms TenLift.transfer_two
#print axioms TenLift.support_price
