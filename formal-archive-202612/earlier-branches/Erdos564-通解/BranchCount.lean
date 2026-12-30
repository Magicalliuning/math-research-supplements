import Mathlib.Tactic

/-! Near-path certificates for the deletion proof. -/
namespace BranchCount
open Finset
variable {V : Type*} [DecidableEq V]

/-- Orient each incompatible pair from its later to its earlier point.
Among s last points, one has few incompatible predecessors. -/
theorem near_path (S T : Finset V) (bad : V → Finset V) (b s : ℕ)
    (hT : T ⊆ S) (n : T.card = s) (pos : 0 < s)
    (bound : ∑ x ∈ S, (bad x).card ≤ 2*b) :
    ∃ y ∈ T, ∃ C ⊆ S, (∀ z ∈ C, z ∉ bad y ∧ (z ∉ T ∨ z = y)) ∧
      (S \ C).card ≤ (s-1) + 2*b/s := by
  classical
  have u := sum_le_sum_of_subset_of_nonneg (f := fun x => (bad x).card) hT
    (fun _ _ _ => Nat.zero_le _)
  have small : ∃ y ∈ T, (bad y).card ≤ 2*b/s := by
    by_contra! h
    have h' : ∑ _y ∈ T, (2*b/s+1) ≤ ∑ y ∈ T, (bad y).card :=
      sum_le_sum (fun i hi => h i hi)
    rw [sum_const,smul_eq_mul,n] at h'
    have le := h'.trans (u.trans bound)
    rw [mul_comm] at le
    have := (Nat.le_div_iff_mul_le pos).mpr le
    omega
  obtain ⟨y,hy,deg⟩ := small
  let Z := T.erase y ∪ bad y
  refine ⟨y,hy,S \ Z,sdiff_subset,?_,?_⟩
  · intro z hz
    have out := (mem_sdiff.mp hz).2
    have hn : z ∉ bad y := fun e => out (mem_union.mpr (Or.inr e))
    refine ⟨hn,?_⟩
    by_cases eq : z = y
    · exact Or.inr eq
    · exact Or.inl (fun ht => out (mem_union.mpr (Or.inl (mem_erase.mpr ⟨eq,ht⟩))))
  · have sub : (S \ (S \ Z)) ⊆ Z := by
      intro z hz
      by_contra hn
      exact (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_erase_of_mem hy,n]
    exact Nat.add_le_add_left deg _

/-- The ceiling square root choice s costs at most 9b in squared defects. -/
theorem defects (b d s : ℕ) (lo : (s-1)^2 < b) (hi : b ≤ s^2)
    (h : d ≤ (s-1)+2*b/s) : d^2 ≤ 9*b := by
  have pos : 0 < s := by
    by_contra! e
    have h0 : s = 0 := by omega
    rw [h0] at hi
    simp at hi
    omega
  let q := 2*b/s
  have q1 : q*s ≤ 2*b := Nat.div_mul_le_self _ _
  have q2 : q ≤ 2*s := by
    by_contra! e
    have := Nat.mul_lt_mul_of_pos_right e pos
    nlinarith
  have hs : (s-1)*q ≤ 2*b := le_trans
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by simpa [mul_comm] using q1)
  have hq : q*q ≤ 4*b := by nlinarith [Nat.mul_le_mul_left q q2]
  have hd : d*d ≤ ((s-1)+q)*((s-1)+q) := Nat.mul_le_mul h h
  nlinarith

omit [DecidableEq V] in
/-- Each off-path point z pays its remaining code length from its
conflicts with C and the total number of missing positions. -/
theorem suffixes (D : Finset V) (L count : V → ℕ) (b : ℕ)
    (sq : D.card ^ 2 ≤ 9*b)
    (charges : ∀ z ∈ D, L z ≤ count z + D.card)
    (budget : ∑ z ∈ D, count z ≤ b) :
    ∑ z ∈ D, L z ≤ 10*b := by
  have h := sum_le_sum charges
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  nlinarith

theorem encoding (b d k : ℕ) (hk : 6 ≤ k) (hb : 1 ≤ b) (hd : d^2 ≤ 9*b) :
    (k+1)*k^d*(8*k^3)^d*k^d*k^(3*d+30*b) ≤ k^(100*b) := by
  have h1 : k+1 ≤ k^2 := by nlinarith
  have h2 : 8*k^3 ≤ k^5 := by
    calc
      _ ≤ k^2*k^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have h3 : d ≤ 3*b := by nlinarith
  calc
    _ ≤ k^2*k^d*(k^5)^d*k^d*k^(3*d+30*b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (Nat.pow_le_pow_left h2 d)))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms near_path
#print axioms defects
#print axioms suffixes
#print axioms encoding
end BranchCount
