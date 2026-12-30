import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Lucas

namespace ThreeRows

theorem blockSum {K : Type*} [CommRing K] (x z a b c : K) :
    -b + 2*z*(b-c) + (a-x^2*a-2*x*z*(b-c)+x^2*b) =
      (1-x)*((1+x)*(a-b)+2*z*(b-c)) := by ring

theorem eliminate {K : Type*} [CommRing K] (m A B C u v : K)
    (h0 : A + u + v = 0) (h1 : B + u + (m+1)*v = 0)
    (h2 : C + v = 0) : A-B+m*C = 0 := by
  calc
    A-B+m*C = (A+u+v)-(B+u+(m+1)*v)+m*(C+v) := by ring
    _ = 0 := by rw [h0,h1,h2]; ring

theorem carry {p k j i t : ℕ} [hp : Fact p.Prime] (hk : p ∣ k) (ht : p ∣ t)
    (hij : i < j) (hj : j < p) : p ∣ (k+i).choose (t+j) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=k+i) (k:=t+j) (p:=p)
  have hki : (k+i)%p = i := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (hij.trans hj)]
  have htj : (t+j)%p = j := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ht,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hj]
  rw [hki,htj,Nat.choose_eq_zero_of_lt hij,zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

theorem sameDirection (B δ : ℚ) (hB : 3 ≤ B) (hd : 0 < δ) :
    δ < B*(δ/(B-1)) ∧ B*(δ/(B-1)) < 2*δ := by
  have hp : 0 < B-1 := by linarith
  rw [← mul_div_assoc]
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith
  · apply (div_lt_iff₀ hp).mpr
    nlinarith

theorem lowerLevel (b B δ : ℚ) (hB : 3 ≤ B)
    (h : 3*b ≤ B) (hd : 0 < δ) : b*(δ/(B-1)) < δ := by
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (show 0 < B-1 by linarith)).mpr
  rw [mul_comm δ]
  exact mul_lt_mul_of_pos_right (by linarith) hd

theorem distinctCost (u v δ : ℚ) (hu : δ < u) (hu2 : u < 2*δ)
    (hv : v = δ ∨ 2*δ ≤ v) : u ≠ v ∧ min u v < 3*δ := by
  constructor
  · rcases hv with h|h <;> linarith
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem affineDifference {K : Type*} [Field K] (h H Y Z a b : K)
    (h1 : Z = h*(Y-1) + a)
    (h2 : Z-1 = H*(Y-1) + b) :
    1 = (h-H)*(Y-1) + (a-b) := by
  calc
    1 = Z-(Z-1) := by ring
    _ = (h-H)*(Y-1) + (a-b) := by rw [h2,h1];ring

theorem smallerGap (B δ : ℚ) (hB : 3 ≤ B) (hd : 0 < δ) :
    δ/B < δ := by
  apply (div_lt_iff₀ (by linarith : 0 < B)).mpr
  nlinarith

end ThreeRows
#print axioms ThreeRows.blockSum
#print axioms ThreeRows.eliminate
#print axioms ThreeRows.carry
#print axioms ThreeRows.sameDirection
#print axioms ThreeRows.lowerLevel
#print axioms ThreeRows.distinctCost
#print axioms ThreeRows.affineDifference
#print axioms ThreeRows.smallerGap
