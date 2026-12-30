import Mathlib.Tactic
open Finset
namespace Erdos564TripleMove

/-- On a triple a, b, c the earlier endpoint of the last pair can
be chosen so that any prescribed word has a stable insertion. -/
def supplies (i ab ac : Bool) : Prop := ab = ac ∨ ab = i

theorem either_order (i ab ac : Bool) :
    supplies i ab ac ∨ supplies i ac ab := by
  unfold supplies
  cases i <;> cases ab <;> cases ac <;> simp

theorem between {V : Type*} [LinearOrder V] (F : V → V → V → Bool)
    (G : V → V → Bool)
    (can : ∀ x y z, x < y → y < z → F x y z = G x y)
    {a b c w : V} (ab : a < b) (bc : b < c)
    (u v t : Bool)
    (h : (a < w ∧ w < b ∧ G a w = u ∧ G w b = t ∧ u = v) ∨
         (b < w ∧ w < c ∧ G a b = u ∧ G a w = v ∧ G b w = t)) :
    (if w < b then F a w b else F a b w) = u ∧ F a w c = v ∧
    (if w < b then F w b c else F b w c) = t := by
  rcases h with ⟨aw,wb,hu,ht,hv⟩|⟨bw,wc,hu,hv,ht⟩
  · rw [if_pos wb, if_pos wb, can a w b aw wb, can a w c aw (wb.trans bc),
        can w b c wb bc]
    exact ⟨hu, hu.trans hv, ht⟩
  · rw [if_neg (not_lt.mpr bw.le), if_neg (not_lt.mpr bw.le), can a b w ab bw,
        can a w c (ab.trans bw) wc, can b w c bw wc]
    exact ⟨hu,hv,ht⟩

/-- Bound a bad fraction by charging the first threshold crossed. -/
theorem charge {I : Type*} (S : Finset I) (t z : I → ℝ)
    (pos : ∀ i ∈ S, 0 < t i) (nonneg : ∀ i ∈ S, 0 ≤ z i)
    (b u : ℝ) (bu : b ≤ 1) (hu : 0 ≤ u)
    (active : u ≤ b → ∃ i ∈ S, t i ≤ 2 * z i) :
    b ≤ u + ∑ i ∈ S, 2 * z i / t i := by
  have nn : ∀ i ∈ S, 0 ≤ 2 * z i / t i := fun i hi =>
    div_nonneg (by linarith [nonneg i hi]) (pos i hi).le
  by_cases h : u ≤ b
  · obtain ⟨i,hi,large⟩ := active h
    have l : 1 ≤ 2 * z i / t i := (one_le_div (pos i hi)).2 large
    exact (bu.trans (l.trans (single_le_sum nn hi))).trans (le_add_of_nonneg_left hu)
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (sum_nonneg nn))

theorem scale (C K delta t : ℝ) (ht : 0 < t)
    (sq : t^2 = delta) : 2*(K*C*delta)/t = 2*K*C*t := by
  rw [← sq]
  field_simp

theorem child_slots (i j k r : ℕ) (rpos : 1 ≤ r)
    (ij : i + 2^r ≤ j) (jk : j + 2^r ≤ k) :
    i + 2^(r-1) ≤ j - 2^(r-1) ∧
    (j - 2^(r-1)) + 2^(r-1) ≤ j ∧
    j + 2^(r-1) + 2^(r-1) ≤ k := by
  have e : 2^r = 2^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel rpos]
  omega

#print axioms either_order
#print axioms between
#print axioms charge
#print axioms scale
#print axioms child_slots
end Erdos564TripleMove
