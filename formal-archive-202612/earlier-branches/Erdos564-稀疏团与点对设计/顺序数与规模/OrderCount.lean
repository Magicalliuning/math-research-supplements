import Mathlib.Tactic

namespace OrderCount

/-- Consecutive XORs from the bit just before the field. -/
def differences (previous : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (previous ^^ b) :: differences b bs

def integrate (previous : Bool) : List Bool → List Bool
  | [] => []
  | a :: as => (previous ^^ a) :: integrate (previous ^^ a) as

theorem inverse (p : Bool) (bs : List Bool) :
    integrate p (differences p bs) = bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have hx : (p ^^ (p ^^ b)) = b := by cases p <;> cases b <;> decide
    simp only [differences, integrate, hx, ih]

theorem field_length (p : Bool) (bs : List Bool) :
    (differences p bs).length = bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [differences, List.length_cons, ih]

def parity (p : Bool) : List Bool → Bool
  | [] => p
  | b :: bs => parity (p ^^ b) bs

theorem telescope (p stop : Bool) (bs : List Bool) :
    parity p (differences p (bs ++ [stop])) = stop := by
  induction bs generalizing p with
  | nil => cases stop <;> cases p <;> rfl
  | cons b bs ih =>
    have hx : (p ^^ (p ^^ b)) = b := by cases p <;> cases b <;> decide
    simp only [List.cons_append, differences, parity, hx, ih]

theorem even_field (bs : List Bool) :
    parity false (differences false (bs ++ [false])) = false :=
  telescope false false bs

/-- At the first position where ordinary digits differ, common parity p
    corrects both possible decisions. -/
theorem first_difference (p : Bool) :
    (p ^^ false) ≠ (p ^^ true) ∧
    (p ^^ (p ^^ false)) = false ∧ (p ^^ (p ^^ true)) = true := by
  cases p <;> decide

/-- Grade 0 before all of F, grade 1 on F, grade 2 after all of F. -/
def grade (b : Bool) := if b then (2 : ℕ) else 0

theorem last_vertex (b : Bool) : (decide (1 < grade b)) = b := by
  cases b <;> decide

theorem gap_recovery (i j : ℕ) (h : i < j) :
    ¬ i+1 ≤ i ∧ i+1 ≤ j := by omega

/-- Margins for splitting a matching and using the available orders. -/
theorem slots (d m b : ℕ) (hm : 0 < m) (hle : m ≤ d) (hb : b = d/m) :
    m*b ≤ d ∧ d < 2*(m*b) := by
  subst b
  have h := Nat.mod_add_div d m
  have h1 := Nat.mod_lt d hm
  have h2 : 1 ≤ d/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have h3 := Nat.mul_le_mul_left m h2
  omega

theorem cost_step (a k j x : ℕ)
    (h : x ≤ k-1+j*(a*(k-2))) :
    x + a*(k-2) ≤ k-1+(j+1)*(a*(k-2)) := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem triple_index (k j : ℕ) (hk : 2 ≤ k) (hj : 1 ≤ j) :
    k + (j-1)*((3-2)*(k-2)) = j*(k-2)+2 := by
  have he : j = j-1+1 := by omega
  calc
    _ = (j-1+1)*(k-2)+2 := by
      simp only [show 3-2=1 from rfl, Nat.add_mul, Nat.one_mul]
      omega
    _ = _ := by rw [← he]

theorem all_indices (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) :
    j*((2+(n-2)/j)-2)+2 ≤ n ∧
    n < j*((2+(n-2)/j)-2)+2+j := by
  have h := Nat.mod_add_div (n-2) j
  have hr := Nat.mod_lt (n-2) hj
  rw [Nat.add_sub_cancel_left]
  omega

#print axioms inverse
#print axioms field_length
#print axioms telescope
#print axioms even_field
#print axioms first_difference
#print axioms last_vertex
#print axioms gap_recovery
#print axioms slots
#print axioms cost_step
#print axioms triple_index
#print axioms all_indices
end OrderCount
