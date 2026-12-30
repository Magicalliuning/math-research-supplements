import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
# Natural-number columns for finite incidence checks

Each bit position is one assignment. Only kernel reduction is needed
for a closed equality of columns. The interpretation lemmas below use
the ordinary natural-number bit operations from Lean.
-/
namespace VCShadow.Column
open Nat
variable {n i : ℕ}

def ones (n : ℕ) : ℕ := (1 <<< (2^n)) - 1

theorem ones_test (n i : ℕ) : (ones n).testBit i = decide (i < 2^n) := by
  simp only [ones,shiftLeft_eq,one_mul,testBit_two_pow_sub_one]

def variableCol : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,0 => (ones m) <<< (2^m)
  | m+1,j+1 =>
    let x := variableCol m j
    (x &&& ones m) ||| (x <<< (2^m))

theorem assignment (n : ℕ) (b : ℕ → Bool) :
    ∃ i < 2^n, ∀ j < n, (variableCol n j).testBit i = b j := by
  induction n generalizing b with
  | zero => exact ⟨0,by decide,by intro j h;omega⟩
  | succ m ih =>
    obtain ⟨i,hi,hs⟩ := ih (fun j => b (j+1))
    cases hb : b 0 with
    | false =>
      refine ⟨i,by rw [pow_succ];omega,?_⟩
      intro j hj
      cases j with
      | zero => simp [variableCol,hb,Nat.not_le_of_lt hi]
      | succ j => simp [variableCol,ones_test,hi,Nat.not_le_of_lt hi,hs j (by omega)]
    | true =>
      refine ⟨i + 2^m,by rw [pow_succ];omega,?_⟩
      have hge : i + 2^m ≥ 2^m := by omega
      intro j hj
      cases j with
      | zero => simp [variableCol,ones_test,hb,hi,hge]
      | succ j => simp [variableCol,ones_test,hge,not_lt.mpr hge,hs j (by omega)]

def neg (n x : ℕ) : ℕ := x ^^^ ones n

theorem neg_test (hi : i < 2^n) (x : ℕ) :
    (neg n x).testBit i = !(x.testBit i) := by
  simp [neg,ones_test,hi]

def threshold (n : ℕ) : List ℕ → ℕ → ℕ
  | _,0 => ones n
  | [],_+1 => 0
  | x::xs,k+1 => (x &&& threshold n xs k) ||| threshold n xs (k+1)

def count (i : ℕ) (xs : List ℕ) := (xs.filter fun x => x.testBit i).length

theorem threshold_test (hi : i < 2^n) (xs : List ℕ) (k : ℕ) :
    (threshold n xs k).testBit i = true ↔ k ≤ count i xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [threshold,ones_test,hi,count]
  | cons x xs ih =>
    cases k with
    | zero => simp [threshold,ones_test,hi]
    | succ k =>
      rw [threshold,testBit_or,testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
      cases hx : x.testBit i <;> simp [count,hx]
      omega

def allCols (n : ℕ) (xs : List ℕ) : ℕ := xs.foldr (· &&& ·) (ones n)
def anyCol (xs : List ℕ) : ℕ := xs.foldr (· ||| ·) 0

theorem allCols_test (hi : i < 2^n) (xs : List ℕ) :
    (allCols n xs).testBit i = true ↔ ∀ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [allCols,ones_test,hi]
  | cons x xs ih =>
    change (x &&& allCols n xs).testBit i = true ↔ _
    rw [testBit_and,Bool.and_eq_true,ih]
    simp

theorem anyCol_test (i : ℕ) (xs : List ℕ) :
    (anyCol xs).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [anyCol]
  | cons x xs ih =>
    change (x ||| anyCol xs).testBit i = true ↔ _
    rw [testBit_or,Bool.or_eq_true,ih]
    simp

end VCShadow.Column
#print axioms VCShadow.Column.assignment
#print axioms VCShadow.Column.threshold_test
