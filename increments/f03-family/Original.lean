import Reach
import OMAStatements.S_oeis_a261301
import OMAStatements.S_oeis_a261302
import OMAStatements.S_oeis_a261303
import OMAStatements.S_oeis_a261304
import OMAStatements.S_oeis_a261305
import OMAStatements.S_oeis_a261306
import OMAStatements.S_oeis_a261308
import OMAStatements.S_oeis_a261309
import OMAStatements.S_oeis_a261310
import OMAStatements.S_oeis_a186253
import OMAStatements.S_oeis_a186254
import OMAStatements.S_oeis_a186255

namespace F03

/-- This predicate uses the input sequence itself. -/
def Clear (m : ℕ) (a : ℕ → ℕ) : Prop := ∀ z, 3 ≤ z → ¬ Obstruction m a z

section
open OMA.S_oeis_a261301 (a)

theorem orbit1 : Orbit 1 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rw [show clock 1 (n+1) = n+1 by simp [clock]]
    rfl

theorem a261301 : (type_of% @OMA.S_oeis_a261301.main) ↔ Clear 1 a := by
  have h := reduce (by decide) orbit1 (l := 1) (by decide) (by decide) (by intro; decide)
  simpa [clock, Clear] using h

#print axioms a261301
end

section
open OMA.S_oeis_a261302 (a)

theorem orbit2 : Orbit 2 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261302 : (type_of% @OMA.S_oeis_a261302.main) ↔ Clear 2 a := by
  have h := reduce (by decide) orbit2 (l := 1) (by decide) (by decide) (by intro; decide)
  exact h

#print axioms a261302
end

section
open OMA.S_oeis_a261303 (a)

theorem orbit3 : Orbit 3 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261303 : (type_of% @OMA.S_oeis_a261303.main) ↔ Clear 3 a := by
  have h := reduce (by decide) orbit3 (l := 3) (by decide) (by decide) (by omega)
  exact h

#print axioms a261303
end

section
open OMA.S_oeis_a261304 (a)

theorem orbit4 : Orbit 4 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261304 : (type_of% @OMA.S_oeis_a261304.main) ↔ Clear 4 a := by
  have h := reduce (by decide) orbit4 (l := 1) (by decide) (by decide) (by intro; decide)
  exact h

#print axioms a261304
end

section
open OMA.S_oeis_a261305 (a)

theorem orbit5 : Orbit 5 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261305 : (type_of% @OMA.S_oeis_a261305.main) ↔ Clear 5 a := by
  have h := reduce (by decide) orbit5 (l := 3) (by decide) (by decide) (by omega)
  exact h

#print axioms a261305
end

section
open OMA.S_oeis_a261306 (a)

theorem orbit6 : Orbit 6 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261306 : (type_of% @OMA.S_oeis_a261306.main) ↔ Clear 6 a := by
  have h := reduce (by decide) orbit6 (l := 1) (by decide) (by decide) (by intro; decide)
  exact h

#print axioms a261306
end

section
open OMA.S_oeis_a261308 (a)

theorem orbit8 : Orbit 8 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261308 : (type_of% @OMA.S_oeis_a261308.main) ↔ Clear 8 a := by
  have h := reduce (by decide) orbit8 (l := 1) (by decide) (by decide) (by intro; decide)
  exact h

#print axioms a261308
end

section
open OMA.S_oeis_a261309 (a)

theorem orbit9 : Orbit 9 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261309 : (type_of% @OMA.S_oeis_a261309.main) ↔ Clear 9 a := by
  have h := reduce (by decide) orbit9 (l := 3) (by decide) (by decide) (by omega)
  exact h

#print axioms a261309
end

section
open OMA.S_oeis_a261310 (a)

theorem orbit10 : Orbit 10 a := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) hn
  · omega
  · rfl

theorem a261310 : (type_of% @OMA.S_oeis_a261310.main) ↔ Clear 10 a := by
  have h := reduce (by decide) orbit10 (l := 1) (by decide) (by decide) (by intro; decide)
  exact h

#print axioms a261310
end


section
open OMA.S_oeis_a261301 (a)
open OMA.S_oeis_a186253 (v)

theorem shifted (k : ℕ) : v k = a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [v,ih]
    rfl

theorem alias1 : (type_of% @OMA.S_oeis_a186253.main) ↔
    (type_of% @OMA.S_oeis_a261301.main) := by
  constructor
  · intro h n hn hv
    cases n with
    | zero => omega
    | succ k => exact h k ((shifted k).trans hv)
  · intro h k hv
    exact h (k+1) (by omega) ((shifted k).symm.trans hv)
#print axioms alias1
end

section
open OMA.S_oeis_a261302 (a)
open OMA.S_oeis_a186254 (u)

theorem same2 (k : ℕ) : u 2 (k+1) = a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [u, ih, show 2*(k+2)-1 = 2*(k+1)+1 by omega]
    rfl

/-- Keep the first conjunct of A186254 separate. -/
theorem alias2 : (type_of% @OMA.S_oeis_a186254.main) ↔
    (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m*n+m-1).Prime) ∧
    (type_of% @OMA.S_oeis_a261302.main) := by
  apply and_congr_right
  intro _
  apply forall_congr'
  rintro (_|k)
  · simp
  · rw [same2]
#print axioms alias2
end

section
open OMA.S_oeis_a261303 (a)
open OMA.S_oeis_a186255 (u)

theorem same3 (k : ℕ) : u (k+1) = a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [u, ih, show 3*(k+2)-1 = 3*(k+1)+2 by omega]
    rfl

theorem alias3 : (type_of% @OMA.S_oeis_a186255.main) ↔
    (type_of% @OMA.S_oeis_a261303.main) := by
  apply forall_congr'
  rintro (_|k)
  · simp
  · rw [same3]
#print axioms alias3
end
end F03
