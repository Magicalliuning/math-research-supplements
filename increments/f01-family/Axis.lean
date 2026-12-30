import Algebra
import OMAReductions.R_oeis_a284024_R1
import OMAStatements.S_oeis_a284025
import OMAStatements.S_oeis_a284026
import OMAStatements.S_oeis_a284027

/-! The unconditional band and the dark interior are imported from the
A284024 R1 reduction (@NOELOO6, using @qu1r0ra and @thehalvo). -/

namespace F01
open Finset
open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782

def Clock : Prop := ∀ n, 22 ≤ n → cell 782 n 1 0 = phase n

/-- Little-endian masks in order of increasing distance from the tip. -/
def front : ℕ → ℕ
  | 0 => 211 | 1 => 503 | 2 => 1727 | 3 => 2155 | 4 => 4243
  | 5 => 8311 | 6 => 255 | 7 => 235 | _ => 0

def digit (n x : ℕ) : Bool :=
  if x = 0 then true else if x = 1 then phase n else
  if n-x < 16 then (front (n%8)).testBit (n-x) else false

def Shape : Prop := ∀ n, 22 ≤ n → ∀ x : ℕ, x ≤ n → cell 782 n x 0 = digit n x

lemma edge (n x : ℕ) (hn : 22 ≤ n) (d : ℕ)
    (hd : d < 16) (h : x + d = n) :
    cell 782 n x 0 = (front (n%8)).testBit d := by
  have a := (good safeAxis n hn).1 x 0 0 (d+3) (by simp) (by omega) (by omega)
  refine a.trans ?_
  have lt : n%8 < 8 := Nat.mod_lt _ (by decide)
  generalize n%8 = r at lt ⊢
  interval_cases r <;> interval_cases d <;> decide +kernel

lemma dark (n x : ℕ) (hn : 22 ≤ n) (hx : 2 ≤ x) (h : x+16 ≤ n) :
    cell 782 n x 0 = false := by
  by_cases h2 : x = 2
  · subst x
    exact (safeAxis n hn).2
  exact (good safeAxis n hn).2 x (by omega) (by omega)

theorem shape_iff : Shape ↔ Clock := by
  constructor
  · intro h n hn
    exact h n hn 1 (by omega)
  intro h n hn x hx
  unfold digit
  split
  · subst x
    exact (safeAxis n hn).1
  split
  · subst x
    exact h n hn
  split
  · exact edge n x hn _ (by omega) (by omega)
  exact dark n x hn (by omega) (by omega)

def value (u v : ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ range (n+1), if cell 782 n x 0 then u^(n-x)*v^x else 0

def border (u v : ℤ) (r : ℕ) : ℤ :=
  ∑ k ∈ range 16, if (front r).testBit (15-k) then u^(15-k)*v^k else 0

lemma decompose (u v : ℤ) (n : ℕ) (hn : 22 ≤ n) :
    value u v n =
      u^(n-1) * (u + if cell 782 n 1 0 then v else 0) +
      v^(n-15) * border u v (n%8) := by
  let f (x : ℕ) : ℤ := if cell 782 n x 0 then u^(n-x)*v^x else 0
  have l : ∑ x ∈ range 2, f x = u^(n-1) * (u + if cell 782 n 1 0 then v else 0) := by
    have pow : u^n = u^(n-1)*u := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp [sum_range_succ, f, (safeAxis n hn).1, pow, mul_add, mul_ite]
  have m : ∑ k ∈ range (n-17), f (2+k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp only [f, dark n (2+k) hn (by omega) (by omega), Bool.false_eq_true, if_false]
  have r : ∑ k ∈ range 16, f (2+(n-17)+k) = v^(n-15) * border u v (n%8) := by
    unfold border
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    dsimp only [f]
    rw [edge _ _ hn (15-k) (by omega) (by omega),
      show n-(2+(n-17)+k)=15-k by omega, show 2+(n-17)+k=n-15+k by omega, pow_add]
    split <;> ring
  change ∑ x ∈ range (n+1), f x = _
  rw [show n+1 = 2+(n-17)+16 by omega, sum_range_add, sum_range_add, l, m, r, add_zero]

theorem visible (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) (hn : 22 ≤ n) :
    value u v n = model u v (border u v) n ↔ cell 782 n 1 0 = phase n := by
  rw [decompose u v n hn]
  exact observe u v hu hv n _ _

lemma left (b : ℤ) (n : ℕ) :
    (∑ k ∈ range (n+1), if cell 782 n ((k:ℤ)-n) 0 then b^(n-k) else 0) =
    value 1 b n := by
  rw [reflectAxis]
  simp only [value, one_pow, one_mul]
  rfl

lemma same5 (code n : ℕ) (x y : ℤ) :
    OMA.S_oeis_a284025.cell code n x y = cell code n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [OMA.S_oeis_a284025.cell, cell, ih]

lemma same6 (code n : ℕ) (x y : ℤ) :
    OMA.S_oeis_a284026.cell code n x y = cell code n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [OMA.S_oeis_a284026.cell, cell, ih]

lemma same7 (code n : ℕ) (x y : ℤ) :
    OMA.S_oeis_a284027.cell code n x y = cell code n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [OMA.S_oeis_a284027.cell, cell, ih]

lemma read24 : OMA.S_oeis_a284024.a = value 1 10 := by
  funext n
  exact left 10 n
lemma read25 : OMA.S_oeis_a284025.a = value 10 1 := by
  funext n
  simp only [OMA.S_oeis_a284025.a, same5, value, one_pow, mul_one]
lemma read26 : OMA.S_oeis_a284026.a = value 1 2 := by
  funext n
  simp only [OMA.S_oeis_a284026.a, same6]
  exact left 2 n
lemma read27 : OMA.S_oeis_a284027.a = value 2 1 := by
  funext n
  simp only [OMA.S_oeis_a284027.a, same7, value, one_pow, mul_one]

end F01
#print axioms F01.shape_iff
#print axioms F01.visible
#print axioms F01.read24
#print axioms F01.read25
#print axioms F01.read26
#print axioms F01.read27
