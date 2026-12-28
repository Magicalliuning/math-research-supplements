import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
open Matrix Polynomial

namespace TopGap
open Finset

theorem tailUnique {n : ℕ} (p q : Equiv.Perm (Fin n)) (m : ℕ)
    (hp : ∀ i j, m ≤ i.val → i ≤ j → p i ≤ p j)
    (hq : ∀ i j, m ≤ i.val → i ≤ j → q i ≤ q j)
    (h : ∀ i, i.val < m → p i = q i) : p = q := by
  apply Equiv.Perm.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i.val < m
    · exact h i hi
    have h1 : i ≤ q.symm (p i) := by
      by_contra! hh
      have he := ih _ hh
      rw [Equiv.apply_symm_apply] at he
      exact hh.ne (p.injective he)
    have h2 : i ≤ p.symm (q i) := by
      by_contra! hh
      have he := ih _ hh
      rw [Equiv.apply_symm_apply] at he
      exact hh.ne (q.injective he.symm)
    apply le_antisymm
    · simpa using hp i _ (le_of_not_gt hi) h2
    · simpa using hq i _ (le_of_not_gt hi) h1

theorem rememberDeletion {n : ℕ} (p q : Equiv.Perm (Fin n)) (m : ℕ)
    (hp : ∀ i j, m ≤ i.val → i ≤ j → p i ≤ p j)
    (hq : ∀ i j, m ≤ i.val → i ≤ j → q i ≤ q j)
    (h : ∀ i, i.val < m → p i = q i)
    (S T : Finset (Fin n)) (he : S.image p = T.image q) : p = q ∧ S = T := by
  have h1 := tailUnique p q m hp hq h
  subst q
  exact ⟨rfl, Finset.image_injective p.injective he⟩

theorem chooseLower (n k : ℕ) (h : k ≤ n) :
    n^k ≤ n.choose k * k^k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hk : k ≤ n := by omega
      have hb : (n+1)^k ≤ n.choose k * (k+1)^k := by
        by_cases hz : k = 0
        · simp [hz]
        apply le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hz) k)
        calc
          _ = ((n+1)*k)^k := (mul_pow _ _ _).symm
          _ ≤ (n*(k+1))^k := Nat.pow_le_pow_left (by nlinarith) k
          _ = n^k * (k+1)^k := mul_pow _ _ _
          _ ≤ n.choose k * k^k * (k+1)^k := Nat.mul_le_mul_right _ (ih n hk)
          _ = _ := by ring
      calc
        _ = (n+1)*(n+1)^k := pow_succ' _ _
        _ ≤ (n+1)*(n.choose k * (k+1)^k) := Nat.mul_le_mul_left _ hb
        _ = (n+1).choose (k+1) * (k+1)^(k+1) := by
          rw [← mul_assoc, Nat.add_one_mul_choose_eq, pow_succ' (k+1), mul_assoc]

theorem projection {I J : Type*} (U : Finset I) (V : Finset J)
    (m n l : ℕ) (count : U.card * (m.choose l) ≤ V.card * (n.choose l))
    (g : ℕ) (h : l ≤ m) (hh : g ≤ m) :
    U.card * g^l ≤ V.card * (n.choose l) * l^l := by
  calc
    _ ≤ U.card * (m.choose l * l^l) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hh _).trans (chooseLower m l h))
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ count

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem signedBranch (d d' a t : R) (hd : 0 < d) (ht : t ≠ 0)
    (e : d - a * d' * t⁻¹ = 0) : t = a * d' / d := by
  rw [eq_div_iff hd.ne']
  have hw := congrArg (fun u => t*u) e
  simp only [mul_sub,mul_zero,← mul_assoc] at hw
  rw [mul_assoc t a d',mul_comm t (a*d'),mul_assoc, mul_inv_cancel₀ ht,mul_one] at hw
  exact sub_eq_zero.mp hw

theorem loss (z y : R) :
    z - max (z-y) 0 = min z y := by
  rcases le_total z y with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

theorem oneException {ι : Type*} (V : Finset ι) (w f g : ι → R)
    (s r : R) (hr : s < r)
    (hw : ∀ i ∈ V, 0 ≤ w i) (hn : ∑ i ∈ V, w i = 1)
    (hf : ∀ i ∈ V, r ≤ f i) (hg : ∀ i ∈ V, r ≤ g i)
    (h : ∑ i ∈ V, w i * min (f i) (g i) ≤ s) : False := by
  have hb : ∑ i ∈ V, w i * r ≤ s :=
    le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (le_min (hf i hi) (hg i hi)) (hw i hi)) h
  rw [← Finset.sum_mul, hn,one_mul] at hb
  exact (not_le.mpr hr) hb

theorem controlled (d D a l g K : R) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (h : d - D ≤ a) (h1 : g * a ≤ l * d + K) (hl : 2*l ≤ g) :
    g*d ≤ 2*g*D + 2*K := by
  linarith [mul_le_mul_of_nonneg_right hl hd, mul_le_mul_of_nonneg_left h hg]

theorem finalGap (x a L b D S P : R) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x*P ≤ L + b*a) (hc : x*a ≤ 2*D*x+2*S*L) :
    x^2*P ≤ (2*b*D+L)*x+2*b*S*L := by
  linarith [mul_le_mul_of_nonneg_left h hx, mul_le_mul_of_nonneg_left hc hb]

theorem medianOverlap (x y z t : R) (h : x ≤ y) (h' : y ≤ z) :
    min (max ((x-y)*t) 0) (max ((z-y)*t) 0) = 0 := by
  rcases le_total 0 t with ht|ht
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht),
      min_eq_left (le_max_right _ _)]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') ht),
      min_eq_right (le_max_right _ _)]

end TopGap
#print axioms TopGap.tailUnique
#print axioms TopGap.rememberDeletion
#print axioms TopGap.chooseLower
#print axioms TopGap.projection
#print axioms TopGap.signedBranch
#print axioms TopGap.loss
#print axioms TopGap.oneException
#print axioms TopGap.controlled
#print axioms TopGap.finalGap
#print axioms TopGap.medianOverlap
