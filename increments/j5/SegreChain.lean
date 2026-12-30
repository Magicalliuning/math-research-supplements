import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
/-! An explicit prime chain for the affine Segre cone. Coordinates are
products of left and right variables. We discard rows until the last
one, then discard columns. -/
noncomputable section
open MvPolynomial
namespace Qutrit.Segre

abbrev Slots (m n : ℕ) := Fin m × Fin n
abbrev Vars (m n : ℕ) := Fin m ⊕ Fin n
abbrev ambient (K : Type) [Field K] (m n : ℕ) := MvPolynomial (Vars m n) K
abbrev entries (K : Type) [Field K] (m n : ℕ) := MvPolynomial (Slots m n) K

variable {K : Type} [Field K] {m n : ℕ}

def param (K : Type) [Field K] (m n : ℕ) :
    entries K m n →ₐ[K] ambient K m n :=
  aeval (fun p => X (Sum.inl p.1) * X (Sum.inr p.2))

abbrev CoordRing (K : Type) [Field K] (m n : ℕ) := (param K m n).range

def coord (i : Fin m) (j : Fin n) : CoordRing K m n :=
  (param K m n).rangeRestrict (X (i,j))

theorem coord_eq (i : Fin m) (j : Fin n) :
    (coord (K:=K) i j : ambient K m n) = X (Sum.inl i) * X (Sum.inr j) := by
  change param K m n (X (i,j)) = _
  simp [param]

def time (a : Vars m n) : ℕ :=
  match a with
  | .inl i => if i.val + 1 < m then i.val else m+n
  | .inr j => m-1 + j.val

def mask (K : Type) [Field K] (m n k : ℕ) : ambient K m n →ₐ[K] ambient K m n :=
  aeval (fun i => if k ≤ time i then X i else 0)

def shadow (K : Type) [Field K] (m n k : ℕ) :
    CoordRing K m n →ₐ[K] ambient K m n :=
  (mask K m n k).comp (param K m n).range.val

def primeAt (K : Type) [Field K] (m n k : ℕ) : Ideal (CoordRing K m n) :=
  RingHom.ker (shadow K m n k)

instance primeAt_prime (K : Type) [Field K] (m n k : ℕ) :
    (primeAt K m n k).IsPrime := RingHom.ker_isPrime (shadow K m n k)

theorem mask_comp (k : ℕ) :
    (mask K m n (k+1)).comp (mask K m n k) = mask K m n (k+1) := by
  ext a
  by_cases h : k ≤ time a
  · simp [mask,h]
  · have h' : ¬ k < time a := by omega
    simp [mask,h,h']

theorem prime_mono (k : ℕ) : primeAt K m n k ≤ primeAt K m n (k+1) := by
  intro a ha
  change mask K m n k a.val = 0 at ha
  change mask K m n (k+1) a.val = 0
  have he := congrArg (fun f : ambient K m n →ₐ[K] ambient K m n => f a.val)
    (mask_comp k)
  rw [← he,AlgHom.comp_apply,ha,map_zero]

theorem in_prime_iff (i : Fin m) (j : Fin n) (k : ℕ) :
    coord i j ∈ primeAt K m n k ↔
      time (m:=m) (n:=n) (.inl i) < k ∨ time (m:=m) (n:=n) (.inr j) < k := by
  change mask K m n k (coord i j).val = 0 ↔ _
  rw [coord_eq,mask,map_mul,aeval_X,aeval_X,mul_eq_zero]
  simp [ite_eq_right_iff,MvPolynomial.X_ne_zero,not_le]

theorem step_slot (hm : 0 < m) (hn : 0 < n) {k : ℕ} (hk : k < m+n-1) :
    ∃ i : Fin m, ∃ j : Fin n,
      k ≤ time (m:=m) (n:=n) (.inl i) ∧ k ≤ time (m:=m) (n:=n) (.inr j) ∧
        (time (m:=m) (n:=n) (.inl i) < k+1 ∨ time (m:=m) (n:=n) (.inr j) < k+1) := by
  by_cases h : k+1 < m
  · exact ⟨⟨k,by omega⟩,⟨0,hn⟩,by simp [time,h]; omega⟩
  · exact ⟨⟨m-1,by omega⟩,⟨k-(m-1),by omega⟩,by simp [time]; split_ifs <;> omega⟩

theorem prime_height (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k ≤ m+n-1) :
    (k : ℕ∞) ≤ (primeAt K m n k).height := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i,j,h1,h2,h3⟩ := step_slot hm hn (k:=k) hk
    have hlt : primeAt K m n k < primeAt K m n (k+1) := by
      refine ⟨prime_mono k,?_⟩
      intro h
      have hh := (in_prime_iff (K:=K) i j k).mp (h ((in_prime_iff i j (k+1)).mpr h3))
      exact hh.elim (not_lt.mpr h1) (not_lt.mpr h2)
    rw [Nat.cast_succ]
    exact le_trans (add_le_add_left (ih (by omega)) _) (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

#print axioms prime_height
end Qutrit.Segre
