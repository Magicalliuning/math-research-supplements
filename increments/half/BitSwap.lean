import FirstBit
import UnitColumns

/-! When the long clique has a power-of-two number of vertices, the
alternating identity forces a transposition changing the first unfixed bit. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset Colors
open scoped Classical
variable {k n s : ℕ} {H : SimpleGraph (Fin n)}
variable {A : Labels k → Fin n} {B : Fin k → Fin n}

lemma sign_unit (π : Order k) : |ε π| = 1 := by
  unfold ε
  rcases Int.units_eq_one_or (sign π) with h|h <;> rw [h] <;> norm_num

lemma different_bit {v : ℕ} (x y : ℕ) (hx : 2^v ∣ x) (hy : 2^v ∣ y)
    (he : 2^(v+1) ∣ x ↔ 2^(v+1) ∣ y) :
    (2:ℤ)^(v+1) ∣ (x:ℤ)-y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _),
    Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at he
  push_cast
  rw [pow_succ,← mul_sub]
  exact mul_dvd_mul (dvd_refl _) (show (2:ℤ) ∣ (a:ℤ)-b by omega)

theorem find_flip (_hk : 0 < k) (F : Order k → ℕ)
    (hdiv : ∀ π, 2^cost k ∣ F π)
    (hsum : ∀ z : ℤ, |∑ π : Order k, ε π * ((F π:ℤ)-z)| = k.factorial) :
    ∃ (π : Order k) (i j : Labels k), i ≠ j ∧
      2^(cost k+1) ∣ F π ∧ ¬2^(cost k+1) ∣ F (swap i j * π) := by
  let P := fun π => 2^(cost k+1) ∣ F π
  by_contra hn
  have step (π : Order k) (i j : Labels k) (hne : i ≠ j) :
      P (swap i j * π) ↔ P π := by
    constructor
    · intro h
      by_contra e
      apply hn
      refine ⟨swap i j * π,i,j,hne,h,?_⟩
      simpa only [← mul_assoc,swap_mul_self,one_mul] using e
    · intro h
      by_contra e
      exact hn ⟨π,i,j,hne,h,e⟩
  have cons (π : Order k) : P π ↔ P 1 := by
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact Iff.rfl
    | swap_mul π i j h ih => exact (step π i j h).trans ih
  have hd : (2:ℤ)^(cost k+1) ∣ ∑ π : Order k, ε π * ((F π:ℤ) - F 1) := by
    apply Finset.dvd_sum
    intro π _
    exact dvd_mul_of_dvd_right (different_bit _ _ (hdiv π) (hdiv _) (cons π)) _
  have hF : (2:ℤ)^(cost k+1) ∣ (k.factorial:ℤ) := by
    rw [← hsum (F 1)]
    rw [abs_eq_max_neg]
    rcases le_total (∑ π : Order k, ε π * ((F π:ℤ) - F 1)) (-(∑ π : Order k, ε π * ((F π:ℤ) - F 1))) with h|h
    · rw [max_eq_right h]; exact dvd_neg.mpr hd
    rw [max_eq_left h]; exact hd
  exact cost_not k (by exact_mod_cast hF)

lemma wire_clique (S : Columns k) (π : Order k) : AtLeast (wire S π) (k+1) :=
  clique_atLeast (a k) (fun i j he => Or.inl ((design_core S).completeA i j he))

theorem wire_bits (hk : 0 < k) (hs : 0 < s) (hw : k+1 = 2^s)
    (S : Columns k) (hS : regular S) :
    (∀ π, 2^cost k ∣ connectingCount (wire S π)) ∧
    ∃ (π : Order k) (i j : Labels k), i ≠ j ∧
      2^(cost k+1) ∣ connectingCount (wire S π) ∧
      ¬2^(cost k+1) ∣ connectingCount (wire S (swap i j * π)) := by
  have hdiv (π) := clique_div (a k 0) hs hw (wire_clique S π)
  exact ⟨hdiv, find_flip hk _ hdiv (regular_sum hk S hS)⟩

theorem color_toggle (hk : 0 < k) (hs : 0 < s) (hw : k+1=2^s)
    (S : Columns k) (hS : regular S) :
    ∃ (π : Order k) (i j : Labels k), i ≠ j ∧
      2 ∣ properCount (wire S π) (k+1) ∧ ¬2 ∣ properCount (wire S (swap i j * π)) (k+1) := by
  obtain ⟨π,i,j,ne,he,hn⟩ := (wire_bits hk hs hw S hS).2
  exact ⟨π,i,j,ne,(more_bit (a k 0) hs hw (wire_clique S π)).mp he,
    mt (more_bit (a k 0) hs hw (wire_clique S _)).mpr hn⟩

#print axioms wire_bits
#print axioms color_toggle
end OMA.S_half_connected_spanning_subgraphs.Matching
