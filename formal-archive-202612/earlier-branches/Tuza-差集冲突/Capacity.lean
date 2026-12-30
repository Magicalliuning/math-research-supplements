import Mathlib.Tactic

/- Finite counting lemmas for the join and terminal-set estimates.
The hypotheses encode the disjointness and parity counts from the note. -/
namespace TerminalCapacity
open Finset

/-- Sum the row inequalities on a component after the internal triangles
have been removed. h counts selected pages. -/
theorem component {V : Type} (C : Finset V) (n d a : V → ℕ) (h : ℕ)
    (rows : ∀ v ∈ C, 2 * a v + d v ≤ n v)
    (inc : ∑ v ∈ C, d v = 2 * h) :
    (∑ v ∈ C, a v) + h ≤
      (∑ v ∈ C, n v / 2) + (∑ v ∈ C, n v % 2) / 2 := by
  have s := sum_le_sum rows
  rw [sum_add_distrib, ← mul_sum, inc] at s
  have e : (∑ v ∈ C, n v) =
      2 * (∑ v ∈ C, n v / 2) + ∑ v ∈ C, n v % 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun v _ => by omega)
  omega

/-- Two forbidden edges at one terminal preserve the odd count. -/
theorem reserve (n : ℕ) (hn : 2 ≤ n) :
    (n-2)/2 + 1 = n/2 ∧ (n-2)%2 = n%2 := by omega

/-- Tight row fill for the alternating choices on a forest.
x,y are the numbers of the two labels seen at this vertex. -/
theorem row_fill (m x y : ℕ) (cap : x+y ≤ 2*m+1)
    (xy : x ≤ y+1) (yx : y ≤ x+1) :
    m-min x y = (2*m+1-(x+y))/2 := by omega

/-- On a star with a triangular inside, the individual page counts
at its vertices determine all three capacity losses. -/
theorem triangle (m a b c x y z : ℕ)
    (da : 2*a + x + z ≤ 2*m + 1) (db : 2*b + x + y ≤ 2*m + 1)
    (dc : 2*c + y + z ≤ 2*m + 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    a+b+c+x+y+z ≤ 3*m+1 ∧
    (x+y+z = 2 → a+b+c ≤ 3*m-1) ∧
    (x+y+z = 3 → a+b+c ≤ 3*m-3) ∧
    (a+b+c+x+y+z = 3*m+1 → 2*m ≤ 2*a + x + z) := by omega

/-- If there is an unpaid spoke on each side of a matched cell,
the lower bound exceeds the whole allowance. This is the integer
form with q clearing the cost-sharing denominator. -/
theorem cell (q b Q i j : ℤ) (hq : 3 ≤ q) (hQ : q ≤ Q)
    (hb : q*(Q+5) ≤ b)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ui : i ≤ b) (uj : j ≤ b) :
    q*Q < q*(b-i-j) + i*j := by
  have base : q*Q < b-q := by nlinarith
  by_cases y : q ≤ j
  · nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ b-j by omega),
                mul_nonneg (show 0 ≤ i-1 by omega) (show 0 ≤ j-q by omega)]
  by_cases x : q ≤ i
  · nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ b-i by omega),
                mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ i-q by omega)]
  have t : Q < b-i-j := by nlinarith
  nlinarith [mul_pos (show 0 < q by omega) (show 0 < b-i-j-Q by omega)]

/-- A row in a group chooses a whole side, since labels along the
three cyclic matched cells cannot descend. -/
theorem orient (a b c : Bool) (ab : a → b) (bc : b → c) (ca : c → a) :
    a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Opposite row labels at every group give a bipartition if the
groups with positive label form independent sets for both rows. -/
theorem two_rows {V : Type} (adj : V → V → Prop) (s t : V → Bool)
    (opp : ∀ v, s v ≠ t v)
    (si : ∀ u v, adj u v → s u → ¬s v)
    (ti : ∀ u v, adj u v → t u → ¬t v) :
    ∀ u v, adj u v → s u ≠ s v := by
  intro u v h
  have p := opp u
  have r := opp v
  have l := si u v h
  have k := ti u v h
  cases hu : s u <;> cases hv : s v <;> cases tu : t u <;>
    cases tv : t v <;> simp_all

#print axioms component
#print axioms reserve
#print axioms row_fill
#print axioms triangle
#print axioms cell
#print axioms orient
#print axioms two_rows
end TerminalCapacity
