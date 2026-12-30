import Mathlib.Tactic

namespace ColumnMask
open Finset

abbrev Bit := ZMod 2
abbrev Plane (ι : Type*) := (ι → Bit) × (ι → Bit)

theorem bitTwice : ∀ x : Bit, x + x = 0 := by decide

/-- For i → j, two vertices of i require different outgoing bits.
A doubled pair of j would force those same bits to coincide. -/
theorem noTwoDoubles (x y b c : Bit) (h : x ≠ y)
    (hx : x = b+c) (hy : y = b+c) : False :=
  h (hx.trans hy.symm)

/-- A triple in i rules out any singleton in an out-neighbour. -/
theorem noTriple : ∀ x y z : Bit, x ≠ y → y ≠ z → x ≠ z → False := by decide

variable {ι : Type*} [Fintype ι]

def Q (z : Plane ι) : Bit := ∑ i, z.1 i * z.2 i

def polar (v z : Plane ι) : Bit :=
  ∑ i, (v.1 i * z.2 i + v.2 i * z.1 i)

def D (v z : Plane ι) : Bit := Q (z+v) + Q z

theorem derivative (v z : Plane ι) : D v z = polar v z + Q v := by
  unfold D polar Q
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have one : ∀ a b c d : Bit, (a+c)*(b+d)+a*b = c*b+d*a+c*d := by decide
  exact one _ _ _ _

theorem translation (v z w : Plane ι) :
    D v (z+w) = D v z + polar v w := by
  rw [derivative, derivative]
  have h : polar v (z+w) = polar v z + polar v w := by
    unfold polar
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  rw [h]
  abel

theorem nondegenerate (v : Plane ι) (h : v ≠ 0) :
    ∃ w : Plane ι, polar v w = 1 := by
  classical
  have hbit : ∀ b : Bit, b ≠ 1 → b = 0 := by decide
  by_cases hx : ∃ i, v.1 i = 1
  · obtain ⟨i, hi⟩ := hx
    refine ⟨(0, fun j => if j = i then 1 else 0), ?_⟩
    simp [polar, hi]
  have hy : ∃ i, v.2 i = 1 := by
    by_contra hh
    push Not at hx hh
    exact h (Prod.ext (funext fun i => hbit _ (hx i)) (funext fun i => hbit _ (hh i)))
  obtain ⟨i, hi⟩ := hy
  refine ⟨(fun j => if j = i then 1 else 0, 0), ?_⟩
  simp [polar, hi]

theorem balanced [DecidableEq ι] (v : Plane ι) (hv : v ≠ 0) :
    (univ.filter (fun z : Plane ι => D v z = 0)).card =
    (univ.filter (fun z : Plane ι => D v z = 1)).card := by
  classical
  obtain ⟨w, hw⟩ := nondegenerate v hv
  have hww : w+w = 0 := by
    apply Prod.ext <;> funext i <;> simp [bitTwice]
  refine card_bij' (fun z _ => z+w) (fun z _ => z+w) ?_ ?_ ?_ ?_
  · intro z hz
    simp [translation, hw, (mem_filter.mp hz).2]
  · intro z hz
    simp [translation, hw, (mem_filter.mp hz).2, bitTwice]
  · intro z _
    rw [add_assoc, hww, add_zero]
  · intro z _
    rw [add_assoc, hww, add_zero]

/-- The extra bit is Q, and the raw coordinates are shifted by this bit.
Complementary labels would imply the same raw input. -/
theorem noAntipodes (x y : Plane ι) (last : Q x ≠ Q y)
    (left : ∀ i, x.1 i + Q x ≠ y.1 i + Q y)
    (right : ∀ i, x.2 i + Q x ≠ y.2 i + Q y) : False := by
  have one : ∀ a b c d : Bit, c ≠ d → a+c ≠ b+d → a = b := by decide
  have h : x = y :=
    Prod.ext (funext fun i => one _ _ _ _ last (left i))
      (funext fun i => one _ _ _ _ last (right i))
  exact last (congrArg Q h)

/-- If a matching-colour clique of q+1 vertices uses at most one
repeated cell and its multiplicity is at least three, the outgoing
neighbours are absent. -/
theorem manyInOne (q used mult out : ℕ) (sz : mult + used = q + 1)
    (miss : used + out + 1 ≤ q) (deg : q ≤ 2*out+2) :
    q/2 + 1 ≤ mult := by omega

/-- A successful pair forces one of its two individual extensions
to lie outside the simple family. -/
theorem charge {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (A B C : Ω → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (hw : ∀ x ∈ s, 0 ≤ w x) (bad : ∀ x ∈ s, C x → A x ∨ B x) :
    (∑ x ∈ s, if C x then w x else 0) ≤
    (∑ x ∈ s, if A x then w x else 0) + ∑ x ∈ s, if B x then w x else 0 := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hn := hw x hx
  have hab := bad x hx
  split_ifs <;> first | linarith | tauto

#print axioms bitTwice
#print axioms noTwoDoubles
#print axioms noTriple
#print axioms derivative
#print axioms translation
#print axioms nondegenerate
#print axioms balanced
#print axioms noAntipodes
#print axioms manyInOne
#print axioms charge
end ColumnMask
