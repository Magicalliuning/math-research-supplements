import AnchorReduction
namespace AnchorFormula
open Finset
def adjusted (q : Layout) (i j : I) :=
  column q i + row q i + column q j + row q j + 8 * weight i j +
    |(column q i - row q i) - (column q j - row q j)|

theorem endpoints (q : Layout) (i j : I) :
    adjusted q i j = 2 * max (bonus q i j) (bonus q j i) := by
  have w : weight j i = weight i j := by unfold weight; rw [Nat.gcd_comm]
  unfold adjusted bonus
  rw [w]
  rcases le_total (column q i - row q i) (column q j - row q j) with lo|lo
  · rw [abs_of_nonpos (by omega),max_eq_right (by omega)]
    omega
  rw [abs_of_nonneg (by omega),max_eq_left (by omega)]
  omega

def envelope (q : Layout) :=
  max (adjusted q 59 71) (max (adjusted q 59 79) (adjusted q 71 79))

theorem one_bound (q : Layout) (T : ℕ) :
    six q T ↔ common q + 16 * envelope q ≤ 2 * (T:ℤ) := by
  unfold envelope
  rw [endpoints,endpoints,endpoints]
  constructor
  · intro h
    have h1 := h 59 71 79 (by unfold ordering marks; decide)
    have h2 := h 71 59 79 (by unfold ordering marks; decide)
    have h3 := h 59 79 71 (by unfold ordering marks; decide)
    have h4 := h 79 59 71 (by unfold ordering marks; decide)
    have h5 := h 71 79 59 (by unfold ordering marks; decide)
    have h6 := h 79 71 59 (by unfold ordering marks; decide)
    omega
  intro h i j k a
  have hi : i ∈ marks := by rw [← a.2.2.2];simp
  have hj : j ∈ marks := by rw [← a.2.2.2];simp
  have ne := a.1
  simp only [marks,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact False.elim (ne rfl) | omega

theorem one_reference :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q, reference q → common q + 16 * envelope q ≤ 597728 := by
  rw [six_iff]
  exact forall_congr' fun q => forall_congr' fun _ => one_bound q 298864
end AnchorFormula
#check AnchorFormula.one_reference
#print axioms AnchorFormula.endpoints
#print axioms AnchorFormula.one_reference
