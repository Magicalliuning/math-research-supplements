import Mathlib.Tactic

/-! From cut estimates to transferring ramsey witnesses through a graph. -/
namespace MaskTransfer
open Finset

/-- The two-sided estimate holds for ratios whose denominator is a
power of the fraction of retained vertices. -/
theorem ratio (a b z F e r : ℝ)
    (hf : F ≤ 1) (ha : 0 < a) (hb : |b-a| ≤ e)
    (hF : 0 ≤ F) (hx : |a*z-b*F| ≤ e) (hr : 2*e ≤ a*r) :
    |z-F| ≤ r := by
  rw [abs_le] at hb hx ⊢
  have h1 := mul_le_mul_of_nonneg_right hb.1 hF
  have h2 := mul_le_mul_of_nonneg_right hb.2 hF
  have he : 0 ≤ e := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ ha
    nlinarith
  · apply le_of_mul_le_mul_left _ ha
    nlinarith

/-- Three prescribed times in a growing clique need only three
large factors. All other steps incur additive losses. -/
theorem transfer (n : ℕ) (F : ℕ → ℝ) (a : ℕ → ℕ) (E : ℝ)
    (he : 0 ≤ E)
    (run : ∀ i < n, F (i+1) ≤ (8:ℝ)^(a i)*F i+E) :
    F n ≤ (8:ℝ)^(∑ i ∈ range n, a i) * (F 0 + n*E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i h => run i (by omega))
    rw [sum_range_succ, pow_add, Nat.cast_succ]
    have u : (1:ℝ) ≤ 8^((∑ i ∈ range n, a i) + a n) :=
      one_le_pow₀ (by norm_num)
    rw [pow_add] at u
    have v := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (8:ℝ)^(a n))
    linarith [run n (by omega), mul_le_mul_of_nonneg_right u he]

/-- A list of excluded vertices cannot meet every allowed block
if its size is below the incidence threshold. -/
theorem choose_block {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (X : Finset V) (c : ℕ)
    (degree : ∀ x ∈ X, (F.filter fun e => x ∈ e).card ≤ c)
    (mass : X.card * c < F.card) :
    ∃ e ∈ F, Disjoint e X := by
  by_contra! h
  have sub : F ⊆ X.biUnion (fun x => F.filter fun e => x ∈ e) := by
    intro e he
    obtain ⟨x,hx,hX⟩ := not_disjoint_iff.mp (h e he)
    exact mem_biUnion.mpr ⟨x,hX,mem_filter.mpr ⟨he,hx⟩⟩
  have v := (card_le_card sub).trans card_biUnion_le
  have u := v.trans (sum_le_sum degree)
  rw [sum_const, smul_eq_mul] at u
  omega

#print axioms ratio
#print axioms transfer
#print axioms choose_block
end MaskTransfer
