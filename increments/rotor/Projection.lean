import Price

/-!
Response at every floor edge, with one universal additive constant.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def probe (m : ℤ) (e : Edge) : ℤ := if e = (true,m-1,0) then 1 else 0
def slope (R : ℤ) (n : ℕ) (m : ℤ) := price R n (probe m) - price R n 0

theorem floor_response (b : Fits R n) (m : ℤ) (lo : 1-R ≤ m) (hi : m ≤ R) :
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have := b.1
    simp [edges,hedges,vedges]
    omega
  have lin : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  have e := response b (probe m)
  rw [lin,q] at e
  exact e

theorem simultaneous (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, ∀ m : ℤ, 1-R ≤ m → m ≤ R →
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  obtain ⟨K,h⟩ := large n
  exact ⟨K,fun R hr => floor_response (h R hr)⟩

/-- The original target, separately for each fixed m. The minimum is
over a finite rectangle of integer arrays with three zero sides. -/
theorem response_iff (m : ℤ) :
    (∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ)-n*q m| ≤ B) ↔
    (∃ D : ℝ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*n*q m| ≤ D) := by
  have approx (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*(c n m:ℝ)| ≤ 1 := by
    obtain ⟨K,h⟩ := simultaneous n
    refine ⟨max K (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    have x := le_abs_self m
    have y := neg_le_abs m
    exact_mod_cast h R hr1 m (by omega) (by omega)
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+1,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    refine ⟨K,fun R hr => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h n),abs_le.mp (hK R hr)]
  · rintro ⟨D,h⟩
    refine ⟨(D+1)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    obtain ⟨L,hL⟩ := h n
    have a := hK (max K L) (le_max_left _ _)
    have b := hL (max K L) (le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

/-- No limits or harmonic measure enter the remaining doubled-slope test. -/
theorem doubling_iff (m : ℤ) :
    (∃ B : ℕ, ∀ n : ℕ, |(c (2*n) m:ℤ)-2*c n m| ≤ B) ↔
    (∃ D : ℕ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |slope R (2*n) m-2*slope R n m| ≤ D) := by
  have eq (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K,
      |(slope R (2*n) m-2*slope R n m)-2*((c (2*n) m:ℤ)-2*c n m)| ≤ 3 := by
    obtain ⟨K,h⟩ := simultaneous n
    obtain ⟨L,g⟩ := simultaneous (2*n)
    refine ⟨max (max K L) (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    obtain ⟨hr3,hr4⟩ := max_le_iff.mp hr1
    have x := le_abs_self m
    have y := neg_le_abs m
    have a := h R hr3 m (by omega) (by omega)
    have b := g R hr4 m (by omega) (by omega)
    rw [abs_le] at a b ⊢
    omega
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+3,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    refine ⟨K,fun R hr => ?_⟩
    have a := abs_le.mp (h n)
    have b := abs_le.mp (hK R hr)
    rw [abs_le]
    omega
  · rintro ⟨D,h⟩
    refine ⟨(D+3)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    obtain ⟨L,hL⟩ := h n
    have a := abs_le.mp (hK (max K L) (le_max_left _ _))
    have b := abs_le.mp (hL (max K L) (le_max_right _ _))
    rw [abs_le]
    omega

end RotorDual
end
#print axioms RotorDual.simultaneous
#print axioms RotorDual.response_iff
#print axioms RotorDual.doubling_iff
