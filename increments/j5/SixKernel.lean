import FourthMarginals
import SixForms

/-! Formalization of `a22886`:
- Lemma `lem:cap` (sum-of-squares cap bound by majorization)
- Lemma `lem:product` (leading product expectation `eq:product` and `K_j` eigenvalue lower bounds)
- Lemma `lem:six-kernel` (active kernel bound `v² + w² > 0.66`, `M < 0.603`, and target exclusion)
- `six_common_to_target` (connecting `lem:six-check`'s output + `witness_fourth_bound1` to `eq:six-target`).

Note: `lem:product` is proved completely self-containedly without citing `thm:two-row`
(using an explicit 6-projector separable decomposition of `I₄ - P_V`). -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker BigOperators ComplexOrder
namespace Qutrit.Six
open Qutrit.Wick Qutrit.Fourth

/-! ### Lemma `lem:cap`: sum-of-squares cap bound -/

theorem lem_cap {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {a : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxa : ∀ i, x i ≤ a) (ht : ∑ i, x i ≤ 2 * a) :
    ∑ i, x i ^ 2 ≤ a ^ 2 + (∑ i, x i - a) ^ 2 := by
  have ha0 : 0 ≤ a := by
    by_cases he : Nonempty ι
    · obtain ⟨i⟩ := he; exact (hx0 i).trans (hxa i)
    · have : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => (he ⟨i⟩).elim
      linarith
  by_cases hta : ∑ i, x i ≤ a
  · have h1 : ∑ i, x i ^ 2 ≤ a * ∑ i, x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hx0 i, hxa i]
    have ht0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx0 i
    nlinarith
  · push Not at hta
    -- Strong induction on the number of entries strictly inside `(0, a)`.
    have hmain : ∀ n : ℕ, ∀ y : ι → ℝ,
        (Finset.univ.filter fun i => 0 < y i ∧ y i < a).card ≤ n →
        (∀ i, 0 ≤ y i) → (∀ i, y i ≤ a) →
        a ≤ ∑ i, y i → ∑ i, y i ≤ 2 * a →
        ∑ i, y i ^ 2 ≤ a ^ 2 + (∑ i, y i - a) ^ 2 := by
      intro n
      induction n with
      | zero =>
        intro y hc hy0 hya hlo hhi
        have hbn (i : ι) : y i = 0 ∨ y i = a := by
          by_contra h; push Not at h
          have hmem : i ∈ Finset.univ.filter fun j => 0 < y j ∧ y j < a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              (hy0 i).lt_of_ne' h.1, (hya i).lt_of_ne h.2⟩
          have : 0 < (Finset.univ.filter fun j => 0 < y j ∧ y j < a).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have hsq : ∑ i, y i ^ 2 = a * ∑ i, y i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rcases hbn i with h | h <;> rw [h] <;> ring
        rw [hsq]
        have ha_pos : 0 < a := by linarith
        set B := Finset.univ.filter fun i => y i = a
        have hsum_B : ∑ i, y i = (B.card : ℝ) * a := by
          calc ∑ i, y i = ∑ i ∈ B, y i + ∑ i ∈ Bᶜ, y i :=
                (Finset.sum_add_sum_compl B y).symm
            _ = ∑ _i ∈ B, a + ∑ _i ∈ Bᶜ, (0 : ℝ) := by
                congr 1
                · exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
                · exact Finset.sum_congr rfl fun i hi => by
                    have hne : y i ≠ a := by
                      intro h; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                    exact (hbn i).resolve_right hne
            _ = (B.card : ℝ) * a := by simp
        have hB_lo : 1 ≤ B.card := by
          have : (1 : ℝ) * a ≤ (B.card : ℝ) * a := by linarith
          have : (1 : ℝ) ≤ (B.card : ℝ) := le_of_mul_le_mul_right this ha_pos
          exact_mod_cast this
        have hB_hi : B.card ≤ 2 := by
          have : (B.card : ℝ) * a ≤ (2 : ℝ) * a := by linarith
          have : (B.card : ℝ) ≤ (2 : ℝ) := le_of_mul_le_mul_right this ha_pos
          exact_mod_cast this
        have hB12 : B.card = 1 ∨ B.card = 2 := by omega
        rcases hB12 with h1 | h2
        · rw [hsum_B, h1]; norm_num; linarith
        · rw [hsum_B, h2]; norm_num; linarith
      | succ n ih =>
        intro y hc hy0 hya hlo hhi
        set S := Finset.univ.filter fun i => 0 < y i ∧ y i < a
        by_cases h1 : S.card ≤ 1
        · by_cases h0 : S.card = 0
          · exact ih y (by change S.card ≤ n; omega) hy0 hya hlo hhi
          · obtain ⟨j, hSj⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
            have hj_mem : j ∈ S := by rw [hSj]; simp
            have hj_bnd : 0 < y j ∧ y j < a := (Finset.mem_filter.mp hj_mem).2
            have hrest (i : ι) (hij : i ≠ j) : y i = 0 ∨ y i = a := by
              by_contra h; push Not at h
              have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                (hy0 i).lt_of_ne' h.1, (hya i).lt_of_ne h.2⟩
              rw [hSj, Finset.mem_singleton] at this
              exact hij this
            set A := Finset.univ.filter fun i => i ≠ j ∧ y i = a
            have hsum_eq : ∑ i, y i = A.card * a + y j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
              congr 1
              calc ∑ i ∈ Finset.univ.erase j, y i
                  = ∑ i ∈ A, y i := by
                    symm
                    refine Finset.sum_subset (fun i hi => by
                      simp [A] at hi; simp [hi.1]) fun i hi hni => ?_
                    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                    rcases hrest i hij with h | h
                    · exact h
                    · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, h⟩)
                _ = ∑ _i ∈ A, a := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2
                _ = A.card * a := by simp
            have hsq_eq : ∑ i, y i ^ 2 = A.card * a ^ 2 + y j ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
              congr 1
              calc ∑ i ∈ Finset.univ.erase j, y i ^ 2
                  = ∑ i ∈ A, y i ^ 2 := by
                    symm
                    refine Finset.sum_subset (fun i hi => by
                      simp [A] at hi; simp [hi.1]) fun i hi hni => ?_
                    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                    rcases hrest i hij with h | h
                    · simp [h]
                    · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, h⟩)
                _ = ∑ _i ∈ A, a ^ 2 := Finset.sum_congr rfl fun i hi => by
                      rw [(Finset.mem_filter.mp hi).2.2]
                _ = A.card * a ^ 2 := by simp
            have hcard1 : A.card = 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hc0 : (A.card : ℝ) = 0 := by exact_mod_cast (Nat.lt_one_iff.mp hlt)
                rw [hc0, zero_mul, zero_add] at hsum_eq; linarith
              · have hc2 : (2 : ℝ) ≤ A.card := by exact_mod_cast hgt
                have : 2 * a ≤ A.card * a := mul_le_mul_of_nonneg_right hc2 ha0
                linarith
            have hcard1r : (A.card : ℝ) = 1 := by exact_mod_cast hcard1
            rw [hsum_eq, hsq_eq, hcard1r]; ring_nf; exact le_rfl
        · -- At least two entries strictly in `(0, a)`: push them to `{0, a}`.
          have h2 : 1 < S.card := by omega
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
          have hiy := (Finset.mem_filter.mp hi).2
          have hjy := (Finset.mem_filter.mp hj).2
          by_cases hsum : y i + y j ≤ a
          · let y' : ι → ℝ := Function.update (Function.update y i (y i + y j)) j 0
            have hsum' : ∑ k, y' k = ∑ k, y k := by
              have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
              rw [← Finset.add_sum_erase _ y' (Finset.mem_univ j),
                ← Finset.add_sum_erase _ y' hi',
                ← Finset.add_sum_erase _ y (Finset.mem_univ j),
                ← Finset.add_sum_erase _ y hi']
              have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, y' k =
                  ∑ k ∈ (Finset.univ.erase j).erase i, y k :=
                Finset.sum_congr rfl fun k hk => by
                  simp only [Finset.mem_erase] at hk
                  simp [y', hk.1, hk.2.1]
              rw [hrest]
              simp [y', hij]; ring
            have hsq' : ∑ k, y k ^ 2 ≤ ∑ k, y' k ^ 2 := by
              have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
              rw [← Finset.add_sum_erase _ (fun k => y' k ^ 2) (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun k => y' k ^ 2) hi',
                ← Finset.add_sum_erase _ (fun k => y k ^ 2) (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun k => y k ^ 2) hi']
              have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, y' k ^ 2 =
                  ∑ k ∈ (Finset.univ.erase j).erase i, y k ^ 2 :=
                Finset.sum_congr rfl fun k hk => by
                  simp only [Finset.mem_erase] at hk
                  simp [y', hk.1, hk.2.1]
              rw [hrest]
              simp only [y', Function.update_self, Function.update_of_ne hij]
              nlinarith
            have hsub : (Finset.univ.filter fun k => 0 < y' k ∧ y' k < a) ⊂ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun k hk => ?_, fun heq => ?_⟩
              · have hk' := (Finset.mem_filter.mp hk).2
                by_cases hkj : k = j
                · subst hkj; simp [y'] at hk'
                · by_cases hki : k = i
                  · subst hki; exact hi
                  · simp only [y', Function.update_of_ne hkj, Function.update_of_ne hki] at hk'
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk'⟩
              · have : j ∈ Finset.univ.filter fun k => 0 < y' k ∧ y' k < a := by rwa [heq]
                simp [y'] at this
            have hcard' : (Finset.univ.filter fun k => 0 < y' k ∧ y' k < a).card ≤ n := by
              have := Finset.card_lt_card hsub; omega
            have h0' (k : ι) : 0 ≤ y' k := by
              by_cases hkj : k = j
              · subst hkj; simp [y']
              · by_cases hki : k = i
                · subst hki; simp [y', hij]; linarith
                · simp [y', hkj, hki]; exact hy0 k
            have ha' (k : ι) : y' k ≤ a := by
              by_cases hkj : k = j
              · subst hkj; simp [y']; exact ha0
              · by_cases hki : k = i
                · subst hki; simp [y', hij]; exact hsum
                · simp [y', hkj, hki]; exact hya k
            have hrec := ih y' hcard' h0' ha' (by rwa [hsum']) (by rwa [hsum'])
            rw [hsum'] at hrec
            linarith
          · push Not at hsum
            let y' : ι → ℝ := Function.update (Function.update y i a) j (y i + y j - a)
            have hsum' : ∑ k, y' k = ∑ k, y k := by
              have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
              rw [← Finset.add_sum_erase _ y' (Finset.mem_univ j),
                ← Finset.add_sum_erase _ y' hi',
                ← Finset.add_sum_erase _ y (Finset.mem_univ j),
                ← Finset.add_sum_erase _ y hi']
              have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, y' k =
                  ∑ k ∈ (Finset.univ.erase j).erase i, y k :=
                Finset.sum_congr rfl fun k hk => by
                  simp only [Finset.mem_erase] at hk
                  simp [y', hk.1, hk.2.1]
              rw [hrest]
              simp [y', hij]; ring
            have hsq' : ∑ k, y k ^ 2 ≤ ∑ k, y' k ^ 2 := by
              have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
              rw [← Finset.add_sum_erase _ (fun k => y' k ^ 2) (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun k => y' k ^ 2) hi',
                ← Finset.add_sum_erase _ (fun k => y k ^ 2) (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun k => y k ^ 2) hi']
              have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, y' k ^ 2 =
                  ∑ k ∈ (Finset.univ.erase j).erase i, y k ^ 2 :=
                Finset.sum_congr rfl fun k hk => by
                  simp only [Finset.mem_erase] at hk
                  simp [y', hk.1, hk.2.1]
              rw [hrest]
              simp only [y', Function.update_self, Function.update_of_ne hij]
              nlinarith
            have hsub : (Finset.univ.filter fun k => 0 < y' k ∧ y' k < a) ⊂ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun k hk => ?_, fun heq => ?_⟩
              · have hk' := (Finset.mem_filter.mp hk).2
                by_cases hkj : k = j
                · subst hkj; exact hj
                · by_cases hki : k = i
                  · subst hki; simp [y', hij] at hk'
                  · simp only [y', Function.update_of_ne hkj, Function.update_of_ne hki] at hk'
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk'⟩
              · have : i ∈ Finset.univ.filter fun k => 0 < y' k ∧ y' k < a := by rwa [heq]
                simp [y', hij] at this
            have hcard' : (Finset.univ.filter fun k => 0 < y' k ∧ y' k < a).card ≤ n := by
              have := Finset.card_lt_card hsub; omega
            have h0' (k : ι) : 0 ≤ y' k := by
              by_cases hkj : k = j
              · subst hkj; simp [y']; linarith
              · by_cases hki : k = i
                · subst hki; simp [y', hij]; exact ha0
                · simp [y', hkj, hki]; exact hy0 k
            have ha' (k : ι) : y' k ≤ a := by
              by_cases hkj : k = j
              · subst hkj; simp [y']; linarith
              · by_cases hki : k = i
                · subst hki; simp [y', hij]
                · simp [y', hkj, hki]; exact hya k
            have hrec := ih y' hcard' h0' ha' (by rwa [hsum']) (by rwa [hsum'])
            rw [hsum'] at hrec
            linarith
    exact hmain _ x le_rfl hx0 hxa hta.le ht

/-! ### Lemma `lem:product`: leading product expectation and `K_j` eigenvalue bounds -/

def hParam (p : ℝ) : ℝ := max (1 / 3) (Real.sqrt (p * (1 - p)))

def zProduct (m p : ℝ) : ℝ :=
  m * p - (1 - m) * (1 - p) * hParam p / (1 - hParam p)

theorem hParam_lt_one (p : ℝ) : hParam p < 1 := by
  unfold hParam
  apply max_lt (by norm_num)
  have hle : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc Real.sqrt (p * (1 - p)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hle
    _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ < 1 := by norm_num

theorem hParam_pos (p : ℝ) : 0 < hParam p :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (le_max_left _ _)

/-- A nonnegative product lower bound `z` gives `λ_max(K_j) ≥ z²` on both parties. -/
theorem product_gives_K_lower {W : Big} (hw : W.IsHermitian) {a b : Wick.C}
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) {z : ℝ} (hz : 0 ≤ z)
    (hab : z ≤ (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re) :
    z ^ 2 ≤ (star a ⬝ᵥ (marginalA (W * W) *ᵥ a)).re ∧
    z ^ 2 ≤ (star b ⬝ᵥ (marginalB (W * W) *ᵥ b)).re := by
  have hnorm_sq (M : Big) (hM : M.IsHermitian) (u v : Wick.C) (hv : star v ⬝ᵥ v = 1)
      (hle : z ^ 2 ≤ (star (ket u v) ⬝ᵥ ((M * M) *ᵥ ket u v)).re) :
      z ^ 2 ≤ (star u ⬝ᵥ (marginalA (M * M) *ᵥ u)).re := by
    obtain ⟨v1, v2, h11, h22, h01, h02, h12⟩ := complete_one hv
    have h10 : star v1 ⬝ᵥ v = 0 := by rw [dot_conj_symm, h01, map_zero]
    have h20 : star v2 ⬝ᵥ v = 0 := by rw [dot_conj_symm, h02, map_zero]
    have h21 : star v2 ⬝ᵥ v1 = 0 := by rw [dot_conj_symm, h12, map_zero]
    let S : Small := Matrix.of fun k i => (![v, v1, v2] i) k
    have hS1 : Sᴴ * S = 1 := by
      ext i j
      have he : (Sᴴ * S) i j = star (![v, v1, v2] i) ⬝ᵥ ![v, v1, v2] j := by
        simp [S, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply]
      rw [he]
      fin_cases i <;> fin_cases j <;>
        simp [hv, h11, h22, h01, h10, h02, h20, h12, h21]
    have hS2 : S * Sᴴ = 1 := mul_eq_one_comm.mp hS1
    have hsum_eq : ∑ i : T, star (ket u (S.col i)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col i)) =
        star u ⬝ᵥ (marginalA (M * M) *ᵥ u) := by
      have hterm (i : T) : star (ket u (S.col i)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col i)) =
          ∑ r : T, ∑ c : T, conj (u r) * (∑ p : T, ∑ q : T,
            conj (S p i) * (M * M) (r, p) (c, q) * S q i) * u c := by
        simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, col_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc ∑ r : T, ∑ i : T, ∑ c : T, ∑ p : T, ∑ q : T,
            conj (u r) * (conj (S p i) * (M * M) (r, p) (c, q) * S q i) * u c
          = ∑ r : T, ∑ c : T, ∑ p : T, ∑ q : T,
              conj (u r) * ((M * M) (r, p) (c, q) * (∑ i : T, S q i * conj (S p i))) * u c := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ r : T, ∑ c : T, ∑ p : T,
              conj (u r) * ((M * M) (r, p) (c, p)) * u c := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun p _ => ?_
              have hqp (q : T) : ∑ i : T, S q i * conj (S p i) = if q = p then 1 else 0 := by
                have := congrArg (fun X : Small => X q p) hS2
                simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
              simp_rw [hqp]
              simp
        _ = star u ⬝ᵥ (marginalA (M * M) *ᵥ u) := by
              simp [marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply,
                dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have hnn (i : T) : 0 ≤ (star (ket u (S.col i)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col i))).re := by
      have : star (ket u (S.col i)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col i)) =
          star (M *ᵥ ket u (S.col i)) ⬝ᵥ (M *ᵥ ket u (S.col i)) := by
        symm
        rw [star_mulVec, hM.eq, ← dotProduct_mulVec, mulVec_mulVec]
      rw [this, dotProduct, Complex.re_sum]
      exact Finset.sum_nonneg fun p _ => by
        simp only [Pi.star_apply, Complex.star_def, mul_comm (conj _), Complex.mul_conj,
          Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    have h0 : S.col 0 = v := by funext k; simp [S, col_apply]
    calc z ^ 2 ≤ (star (ket u (S.col 0)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col 0))).re := by
            rwa [h0]
      _ ≤ ∑ i : T, (star (ket u (S.col i)) ⬝ᵥ ((M * M) *ᵥ ket u (S.col i))).re :=
            Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ 0)
      _ = (star u ⬝ᵥ (marginalA (M * M) *ᵥ u)).re := by rw [← Complex.re_sum, hsum_eq]
  have hcs : z ^ 2 ≤ (star (ket a b) ⬝ᵥ ((W * W) *ᵥ ket a b)).re := by
    let ψ := ket a b
    let φ := W *ᵥ ψ
    have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
      have := kron_eval_prod (1 : Small) (1 : Small) a b
      simpa [ψ, qform, ha, hb] using this
    have hquad (r : ℝ) : 0 ≤ r ^ 2 - 2 * r * (star ψ ⬝ᵥ φ).re + (star φ ⬝ᵥ φ).re := by
      let w := φ - (r : ℝ) • ψ
      have hnn : 0 ≤ (star w ⬝ᵥ w).re := by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_nonneg fun p _ => by
          simp only [Pi.star_apply, Complex.star_def, mul_comm (conj _), Complex.mul_conj,
            Complex.ofReal_re]
          exact Complex.normSq_nonneg _
      have him : (star φ ⬝ᵥ ψ).re = (star ψ ⬝ᵥ φ).re := by
        have hconj : star φ ⬝ᵥ ψ = conj (star ψ ⬝ᵥ φ) := by
          simp [dotProduct, map_sum, map_mul, mul_comm]
        rw [hconj, Complex.conj_re]
      simp only [w, star_sub, star_smul, star_trivial, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, Complex.real_smul, hψ1, mul_one,
        Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, him] at hnn
      nlinarith
    have h := hquad (star ψ ⬝ᵥ φ).re
    have hφ : star φ ⬝ᵥ φ = star ψ ⬝ᵥ ((W * W) *ᵥ ψ) := by
      rw [show φ = W *ᵥ ψ from rfl, star_mulVec, hw.eq, ← dotProduct_mulVec, mulVec_mulVec]
    rw [hφ] at h
    nlinarith
  constructor
  · exact hnorm_sq W hw a b hb hcs
  · have hsw_h : (switch W).IsHermitian := by
      ext ⟨i, j⟩ ⟨k, l⟩; simpa [switch, conjTranspose_apply] using hw.apply (j, i) (l, k)
    have hsw_cs : z ^ 2 ≤ (star (ket b a) ⬝ᵥ ((switch W * switch W) *ᵥ ket b a)).re := by
      have he : ket b a = ket a b ∘ Prod.swap := by funext i; simp [ket, mul_comm]
      rw [switch_mul, he]
      have hs : switch (W * W) *ᵥ (ket a b ∘ Prod.swap) = ((W * W) *ᵥ ket a b) ∘ Prod.swap := by
        change (W * W).submatrix Prod.swap (Equiv.prodComm T T) *ᵥ _ = _
        rw [submatrix_mulVec_equiv]; rfl
      rw [hs]
      have hh : star (ket a b ∘ Prod.swap) ⬝ᵥ (((W * W) *ᵥ ket a b) ∘ Prod.swap) =
          star (ket a b) ⬝ᵥ ((W * W) *ᵥ ket a b) :=
        (Equiv.prodComm T T).sum_comp fun i => star (ket a b i) * ((W * W) *ᵥ ket a b) i
      rwa [hh]
    have hres := hnorm_sq (switch W) hsw_h b a ha hsw_cs
    rwa [switch_mul, switch_a] at hres

set_option maxHeartbeats 800000 in
/-- Helper: `zProduct` lower bound for a conditional form `C` at `X = √p e₀₀ + √q (β e₁₁ + γ e₂₂)`. -/
theorem conditional_leading_product {p β γ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hbg : β ^ 2 + γ ^ 2 = 1)
    {C : Big} (hC : Conditional (fun (r, c) =>
      if r = 0 ∧ c = 0 then (Real.sqrt p : ℂ)
      else if r = 1 ∧ c = 1 then (Real.sqrt (1 - p) * β : ℂ)
      else if r = 2 ∧ c = 2 then (Real.sqrt (1 - p) * γ : ℂ)
      else 0) C)
    (htr : C.trace.re = 1) :
    let q := 1 - p
    let ξ : T × T → ℂ := fun (r, c) =>
      if r = 0 ∧ c = 0 then (Real.sqrt q : ℂ)
      else if r = 1 ∧ c = 1 then -(Real.sqrt p * β : ℂ)
      else if r = 2 ∧ c = 2 then -(Real.sqrt p * γ : ℂ)
      else 0;
    -hParam p / (1 - hParam p) ≤ (star ξ ⬝ᵥ (C *ᵥ ξ)).re := by
  dsimp only
  set q := 1 - p
  have hq : 0 < q := by linarith
  set g := Real.sqrt (q / p)
  have hg : 0 < g := Real.sqrt_pos.mpr (div_pos hq hp)
  have hpg : Real.sqrt p * g = Real.sqrt q := by
    rw [← Real.sqrt_mul hp.le, mul_div_cancel₀ q hp.ne']
  have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hsqg : g ^ 2 = q / p := Real.sq_sqrt (div_nonneg hq.le hp.le)
  let X : T × T → ℂ := fun (r, c) =>
    if r = 0 ∧ c = 0 then (Real.sqrt p : ℂ)
    else if r = 1 ∧ c = 1 then (Real.sqrt q * β : ℂ)
    else if r = 2 ∧ c = 2 then (Real.sqrt q * γ : ℂ)
    else 0
  let ξ : T × T → ℂ := fun (r, c) =>
    if r = 0 ∧ c = 0 then (Real.sqrt q : ℂ)
    else if r = 1 ∧ c = 1 then -(Real.sqrt p * β : ℂ)
    else if r = 2 ∧ c = 2 then -(Real.sqrt p * γ : ℂ)
    else 0
  let V : T × T → ℂ := fun (r, c) =>
    if r = 1 ∧ c = 1 then (β : ℂ) else if r = 2 ∧ c = 2 then (γ : ℂ) else 0
  let Vperp : T × T → ℂ := fun (r, c) =>
    if r = 1 ∧ c = 1 then (γ : ℂ) else if r = 2 ∧ c = 2 then -(β : ℂ) else 0
  let a := (star ξ ⬝ᵥ (C *ᵥ ξ)).re
  let b := (C (0, 1) (0, 1)).re + (C (0, 2) (0, 2)).re +
           (C (1, 0) (1, 0)).re + (C (2, 0) (2, 0)).re
  let c := (star Vperp ⬝ᵥ (C *ᵥ Vperp)).re + (C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re
  have hdiag_nn (r s : T) (hdiff : r ≠ s) : 0 ≤ (C (r, s) (r, s)).re := by
    have h := hC.2.2 (Pi.single r 1) (Pi.single s 1) (by
      simp [ket, dotProduct, Fintype.sum_prod_type, Pi.single_apply, hdiff, Ne.symm hdiff]
      fin_cases r <;> fin_cases s <;> simp_all)
    have he : star (ket (Pi.single r 1) (Pi.single s 1)) ⬝ᵥ
        (C *ᵥ ket (Pi.single r 1) (Pi.single s 1)) = C (r, s) (r, s) := by
      fin_cases r <;> fin_cases s <;>
        simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
    rwa [he] at h
  have hb_nn : 0 ≤ b := by
    have h1 := hdiag_nn 0 1 (by decide)
    have h2 := hdiag_nn 0 2 (by decide)
    have h3 := hdiag_nn 1 0 (by decide)
    have h4 := hdiag_nn 2 0 (by decide)
    linarith
  -- `c ≥ 0` via the 6-product decomposition of `I₄ - P_V` (zero `thm:two-row` dependency!)
  have hc_nn : 0 ≤ c := by
    let φ (ω : ℂ) : T × T → ℂ :=
      ket ((Real.sqrt γ : ℂ) • Pi.single 1 1 + ω • (Real.sqrt β : ℂ) • Pi.single 2 1)
          ((Real.sqrt γ : ℂ) • Pi.single 1 1 - conj ω • (Real.sqrt β : ℂ) • Pi.single 2 1)
    have hφ_nn (ω : ℂ) (hω : conj ω * ω = 1) : 0 ≤ (star (φ ω) ⬝ᵥ (C *ᵥ φ ω)).re := by
      refine hC.2.2 _ _ ?_
      simp [φ, ket, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply,
        Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
      have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
      have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
      linear_combination (Real.sqrt q * β : ℂ) * hsg - (Real.sqrt q * γ : ℂ) * ω * conj ω * hsb
        - (Real.sqrt q * β * γ : ℂ) * hω
    have hsum4 := add_nonneg
      (add_nonneg (hφ_nn 1 (by norm_num)) (hφ_nn (-1) (by norm_num)))
      (add_nonneg (hφ_nn Complex.I (by simp [Complex.conj_I]))
        (hφ_nn (-Complex.I) (by simp [Complex.conj_I])))
    have hφ_eq (ω : ℂ) (hω : conj ω * ω = 1) :
        φ ω = Vperp + (Real.sqrt (β * γ) : ℂ) • (ω • eij 2 1 - conj ω • eij 1 2) := by
      have hsbg : (Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) = (Real.sqrt (β * γ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.sqrt_mul hβ]
      have hsbg' : (Real.sqrt γ : ℂ) * (Real.sqrt β : ℂ) = (Real.sqrt (β * γ) : ℂ) := by
        rw [mul_comm, hsbg]
      have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
      have hsb2 : (Real.sqrt β : ℂ) ^ 2 = (β : ℂ) := by exact_mod_cast Real.sq_sqrt hβ
      have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
      funext ⟨r, s⟩
      fin_cases r <;> fin_cases s <;>
        simp [φ, ket, Vperp, eij, Pi.single_apply, hsb, hsb2, hsg] <;>
        (first | ring1 | (linear_combination (β : ℂ) * hω + ω * conj ω * hsb2) |
          (linear_combination conj ω * hsbg) | (linear_combination ω * hsbg))
    have havg4 : (star (φ 1) ⬝ᵥ (C *ᵥ φ 1) + star (φ (-1)) ⬝ᵥ (C *ᵥ φ (-1)) +
        star (φ Complex.I) ⬝ᵥ (C *ᵥ φ Complex.I) +
        star (φ (-Complex.I)) ⬝ᵥ (C *ᵥ φ (-Complex.I))) =
        4 * (star Vperp ⬝ᵥ (C *ᵥ Vperp) + ((β * γ : ℝ) : ℂ) * (C (1, 2) (1, 2) + C (2, 1) (2, 1))) := by
      rw [hφ_eq 1 (by norm_num), hφ_eq (-1) (by norm_num),
        hφ_eq Complex.I (by simp [Complex.conj_I]),
        hφ_eq (-Complex.I) (by simp [Complex.conj_I])]
      set r : ℂ := (Real.sqrt (β * γ) : ℂ)
      have hr2 : r * r = ((β * γ : ℝ) : ℂ) := by
        rw [show r = (Real.sqrt (β * γ) : ℂ) from rfl, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (mul_nonneg hβ hγ)]
      have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
          star (Vperp + r • (ω • eij 2 1 - conj ω • eij 1 2)) ⬝ᵥ
            (C *ᵥ (Vperp + r • (ω • eij 2 1 - conj ω • eij 1 2))) =
          star Vperp ⬝ᵥ (C *ᵥ Vperp) + r * r * (C (1, 2) (1, 2) + C (2, 1) (2, 1)) +
          r * (ω * (star Vperp ⬝ᵥ (C *ᵥ eij 2 1) - star (eij 1 2) ⬝ᵥ (C *ᵥ Vperp)) +
            conj ω * (star (eij 2 1) ⬝ᵥ (C *ᵥ Vperp) - star Vperp ⬝ᵥ (C *ᵥ eij 1 2))) -
          r * r * (ω * ω * (star (eij 1 2) ⬝ᵥ (C *ᵥ eij 2 1)) +
            conj ω * conj ω * (star (eij 2 1) ⬝ᵥ (C *ᵥ eij 1 2))) := by
        have h12 : star (eij 1 2) ⬝ᵥ (C *ᵥ eij 1 2) = C (1, 2) (1, 2) := by
          simp [eij, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]
        have h21 : star (eij 2 1) ⬝ᵥ (C *ᵥ eij 2 1) = C (2, 1) (2, 1) := by
          simp [eij, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]
        simp only [star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, Complex.star_def, starRingEnd_self_apply,
          show conj r = r by simp [r], h12, h21]
        linear_combination r * r * (C (1, 2) (1, 2) + C (2, 1) (2, 1)) * hω
      rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
        hexp Complex.I (by simp [Complex.conj_I]),
        hexp (-Complex.I) (by simp [Complex.conj_I]), hr2]
      simp only [map_one, map_neg, Complex.conj_I]
      ring_nf; simp [Complex.I_sq]
    have hre := congrArg Complex.re havg4
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
    have hbg_le : β * γ ≤ 1 := by nlinarith [sq_nonneg (β - γ)]
    have h12_nn := hdiag_nn 1 2 (by decide)
    have h21_nn := hdiag_nn 2 1 (by decide)
    nlinarith
  -- `a + b + c = tr C = 1`
  have hsum_abc : a + b + c = 1 := by
    have hCX : star X ⬝ᵥ (C *ᵥ X) = 0 := by rw [hC.2.1, dotProduct_zero]
    have hdiag_sum :
        star X ⬝ᵥ (C *ᵥ X) + star ξ ⬝ᵥ (C *ᵥ ξ) + star Vperp ⬝ᵥ (C *ᵥ Vperp) =
        C (0, 0) (0, 0) + C (1, 1) (1, 1) + C (2, 2) (2, 2) := by
      simp only [X, ξ, Vperp, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.star_apply, Complex.star_def, map_neg, map_mul, map_zero, Complex.conj_ofReal,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg]
      ring_nf
      rw [show (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) by exact_mod_cast hsqp,
          show (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) by exact_mod_cast hsqq]
      have hpq : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast (by linarith : p + q = 1)
      have hbgC : (β : ℂ) ^ 2 + (γ : ℂ) ^ 2 = 1 := by exact_mod_cast hbg
      linear_combination
        (C (0, 0) (0, 0) + C (1, 1) (1, 1) * (β : ℂ) ^ 2 + C (2, 2) (2, 2) * (γ : ℂ) ^ 2 +
          (C (1, 1) (2, 2) + C (2, 2) (1, 1)) * (β : ℂ) * (γ : ℂ)) * hpq +
        (C (1, 1) (1, 1) + C (2, 2) (2, 2)) * hbgC
    rw [hCX, zero_add] at hdiag_sum
    have hre := congrArg Complex.re hdiag_sum
    simp only [Complex.add_re] at hre
    have htr_exp : C.trace.re =
        (C (0, 0) (0, 0)).re + (C (1, 1) (1, 1)).re + (C (2, 2) (2, 2)).re +
        ((C (0, 1) (0, 1)).re + (C (0, 2) (0, 2)).re +
         (C (1, 0) (1, 0)).re + (C (2, 0) (2, 0)).re) +
        ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) := by
      simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Complex.add_re]
      ring
    linarith
  -- Helper: 4-point phase average kills `ω, ω̄, ω², ω̄²` terms.
  have havg4_kill (z0 z1 z2 z3 z4 : ℂ) :
      (z0 + 1 * z1 + 1 * z2 + 1 * z3 + 1 * z4) +
      (z0 + (-1) * z1 + (-1) * z2 + (-1)^2 * z3 + (-1)^2 * z4) +
      (z0 + Complex.I * z1 + (-Complex.I) * z2 + Complex.I^2 * z3 + (-Complex.I)^2 * z4) +
      (z0 + (-Complex.I) * z1 + Complex.I * z2 + (-Complex.I)^2 * z3 + Complex.I^2 * z4) =
      4 * z0 := by
    ring_nf; simp [Complex.I_sq]
  -- Helper: 4-phase average on `(ω √(g α) e₀ + u) ⊗ (-ω̄ √(g α) e₀ + v)` (perpendicular to `X`).
  have hpair_avg (u v : Wick.C) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
      {α : ℝ} (hα : 0 ≤ α)
      (hover : (β : ℂ) * conj (u 1) * conj (v 1) + (γ : ℂ) * conj (u 2) * conj (v 2) = (α : ℂ)) :
      let base : T × T → ℂ := ket u v - ((g * α : ℝ) : ℂ) • eij 0 0
      0 ≤ (star base ⬝ᵥ (C *ᵥ base)).re +
          g * α * ((star (ket (Pi.single 0 1) v) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) v)).re +
                   (star (ket u (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket u (Pi.single 0 1))).re) := by
    dsimp only
    let r : ℝ := Real.sqrt (g * α)
    have hr2 : (r : ℂ) * (r : ℂ) = ((g * α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hg.le hα)]
    let base : T × T → ℂ := ket u v - ((g * α : ℝ) : ℂ) • eij 0 0
    let a1 : T × T → ℂ := (r : ℂ) • ket (Pi.single 0 1) v
    let a2 : T × T → ℂ := (-(r : ℂ)) • ket u (Pi.single 0 1)
    let w (ω : ℂ) : T × T → ℂ := base + ω • a1 + conj ω • a2
    have hw_ket (ω : ℂ) (hω : conj ω * ω = 1) :
        w ω = ket ((ω * (r : ℂ)) • Pi.single 0 1 + u) ((-(conj ω * (r : ℂ))) • Pi.single 0 1 + v) := by
      have hr2' : (r : ℂ) ^ 2 = (g : ℂ) * (α : ℂ) := by
        rw [sq]; simpa [Complex.ofReal_mul] using hr2
      funext ⟨s1, s2⟩
      fin_cases s1 <;> fin_cases s2 <;>
        simp [w, base, a1, a2, ket, eij, hu0, hv0, Pi.single_apply] <;>
        (first | ring1 | (rw [← hr2']; linear_combination -((r : ℂ) ^ 2) * hω))
    have hw_nn (ω : ℂ) (hω : conj ω * ω = 1) : 0 ≤ (star (w ω) ⬝ᵥ (C *ᵥ w ω)).re := by
      rw [hw_ket ω hω]
      refine hC.2.2 _ _ ?_
      simp only [ket, X, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hu0, hv0,
        Pi.star_apply, Complex.star_def, map_add, map_mul, map_neg, map_one, map_zero,
        Complex.conj_ofReal, starRingEnd_self_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      have h0 : conj ω * (r : ℂ) * (-(ω * (r : ℂ))) = -((g * α : ℝ) : ℂ) := by
        linear_combination -((r : ℂ) * (r : ℂ)) * hω - hr2
      calc conj ω * (r : ℂ) * -(ω * (r : ℂ)) * (Real.sqrt p : ℂ) +
            conj (u 1) * conj (v 1) * ((Real.sqrt q : ℂ) * (β : ℂ)) +
            conj (u 2) * conj (v 2) * ((Real.sqrt q : ℂ) * (γ : ℂ))
          = -((g * α : ℝ) : ℂ) * (Real.sqrt p : ℂ) +
            (Real.sqrt q : ℂ) * ((β : ℂ) * conj (u 1) * conj (v 1) + (γ : ℂ) * conj (u 2) * conj (v 2)) := by
              rw [h0]; ring
        _ = -((Real.sqrt p * g : ℝ) : ℂ) * (α : ℂ) + (Real.sqrt q : ℂ) * (α : ℂ) := by
              rw [hover]; push_cast; ring
        _ = 0 := by rw [hpg]; ring
    have hsum4 := add_nonneg
      (add_nonneg (hw_nn 1 (by norm_num)) (hw_nn (-1) (by norm_num)))
      (add_nonneg (hw_nn Complex.I (by simp [Complex.conj_I]))
        (hw_nn (-Complex.I) (by simp [Complex.conj_I])))
    have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
        star (w ω) ⬝ᵥ (C *ᵥ w ω) =
        (star base ⬝ᵥ (C *ᵥ base) + star a1 ⬝ᵥ (C *ᵥ a1) + star a2 ⬝ᵥ (C *ᵥ a2)) +
        ω * (star base ⬝ᵥ (C *ᵥ a1) + star a2 ⬝ᵥ (C *ᵥ base)) +
        conj ω * (star base ⬝ᵥ (C *ᵥ a2) + star a1 ⬝ᵥ (C *ᵥ base)) +
        ω ^ 2 * (star a2 ⬝ᵥ (C *ᵥ a1)) +
        conj ω ^ 2 * (star a1 ⬝ᵥ (C *ᵥ a2)) := by
      simp only [w, star_add, star_smul, mulVec_add, mulVec_smul,
        add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.star_def, starRingEnd_self_apply]
      linear_combination (star a1 ⬝ᵥ (C *ᵥ a1) + star a2 ⬝ᵥ (C *ᵥ a2)) * hω
    have h4eq : star (w 1) ⬝ᵥ (C *ᵥ w 1) + star (w (-1)) ⬝ᵥ (C *ᵥ w (-1)) +
        star (w Complex.I) ⬝ᵥ (C *ᵥ w Complex.I) +
        star (w (-Complex.I)) ⬝ᵥ (C *ᵥ w (-Complex.I)) =
        4 * (star base ⬝ᵥ (C *ᵥ base) + star a1 ⬝ᵥ (C *ᵥ a1) + star a2 ⬝ᵥ (C *ᵥ a2)) := by
      rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
        hexp Complex.I (by simp [Complex.conj_I]),
        hexp (-Complex.I) (by simp [Complex.conj_I])]
      simp only [map_one, map_neg, Complex.conj_I, neg_neg]
      ring_nf; simp [Complex.I_sq]
    have hre := congrArg Complex.re h4eq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
    have ha1_eq : (star a1 ⬝ᵥ (C *ᵥ a1)).re =
        g * α * (star (ket (Pi.single 0 1) v) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) v)).re := by
      simp only [a1, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      rw [show (r : ℂ) * ((r : ℂ) * _) = ((g * α : ℝ) : ℂ) * _ by
        rw [← mul_assoc, hr2], Complex.re_ofReal_mul]
    have ha2_eq : (star a2 ⬝ᵥ (C *ᵥ a2)).re =
        g * α * (star (ket u (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket u (Pi.single 0 1))).re := by
      simp only [a2, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
      rw [show (r : ℂ) * ((r : ℂ) * _) = ((g * α : ℝ) : ℂ) * _ by
        rw [← mul_assoc, hr2], Complex.re_ofReal_mul]
    linarith
  -- Identity `V - g e₀₀ = -(1 / √p) ξ`
  have hVg : V - (g : ℂ) • eij 0 0 = (-(Real.sqrt p)⁻¹ : ℝ) • ξ := by
    funext ⟨r, s⟩
    fin_cases r <;> fin_cases s <;>
      simp [V, ξ, eij, Complex.real_smul] <;>
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'] <;>
      first | exact (by norm_cast; linarith [hpg]) | ring
  have hVg_eval : (star (V - (g : ℂ) • eij 0 0) ⬝ᵥ (C *ᵥ (V - (g : ℂ) • eij 0 0))).re = a / p := by
    rw [hVg, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      star_trivial, Complex.real_smul, Complex.real_smul,
      show ((-(Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((-(Real.sqrt p)⁻¹ : ℝ) : ℂ) * _) =
        ((p⁻¹ : ℝ) : ℂ) * _ by
          rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2
          rw [neg_mul_neg, ← mul_inv, Real.mul_self_sqrt hp.le],
      Complex.re_ofReal_mul]
    simp [a, div_eq_inv_mul]
  -- Core inequality: `∃ k ≥ 2, 0 ≤ c + (1 + k) * a / p + g * (1 + k) * b`
  have hmain : ∃ k : ℝ, 2 ≤ k ∧ 0 ≤ c + (1 + k) * a / p + g * (1 + k) * b := by
    by_cases hβ0 : β = 0
    · have hγ1 : γ = 1 := by nlinarith only [hbg, hγ, hβ0]
      refine ⟨2, le_rfl, ?_⟩
      have h2 := hpair_avg (Pi.single 2 1) (Pi.single 2 1) (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
        (by simp [hβ0, hγ1])
      dsimp only at h2
      have hb2 : ket (Pi.single 2 1) (Pi.single 2 1) - ((g * 1 : ℝ) : ℂ) • eij 0 0 = V - (g : ℂ) • eij 0 0 := by
        funext ⟨r, s⟩; fin_cases r <;> fin_cases s <;> simp [ket, V, eij, hβ0, hγ1, Pi.single_apply]
      rw [hb2, hVg_eval, mul_one] at h2
      have hk1 : (star (ket (Pi.single 0 1) (Pi.single 2 1)) ⬝ᵥ
          (C *ᵥ ket (Pi.single 0 1) (Pi.single 2 1))).re = (C (0, 2) (0, 2)).re := by
        simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
      have hk2 : (star (ket (Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
          (C *ᵥ ket (Pi.single 2 1) (Pi.single 0 1))).re = (C (2, 0) (2, 0)).re := by
        simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
      rw [hk1, hk2] at h2
      have hd01 := hdiag_nn 0 1 (by decide)
      have hd10 := hdiag_nn 1 0 (by decide)
      have hgb_extra : 0 ≤ g * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) :=
        mul_nonneg hg.le (add_nonneg hd01 hd10)
      have hsub : 0 ≤ a / p + g * b := by
        have hb_eq : g * b = g * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) +
            g * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) := by dsimp only [b]; ring
        linarith only [h2, hgb_extra, hb_eq]
      have h3 : (1 + 2) * a / p + g * (1 + 2) * b = 3 * (a / p + g * b) := by ring
      linarith only [hc_nn, hsub, h3]
    · by_cases hγ0 : γ = 0
      · have hβ1 : β = 1 := by nlinarith only [hbg, hβ, hγ0]
        refine ⟨2, le_rfl, ?_⟩
        have h1 := hpair_avg (Pi.single 1 1) (Pi.single 1 1) (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
          (by simp [hβ1, hγ0])
        dsimp only at h1
        have hb1 : ket (Pi.single 1 1) (Pi.single 1 1) - ((g * 1 : ℝ) : ℂ) • eij 0 0 = V - (g : ℂ) • eij 0 0 := by
          funext ⟨r, s⟩; fin_cases r <;> fin_cases s <;> simp [ket, V, eij, hβ1, hγ0, Pi.single_apply]
        rw [hb1, hVg_eval, mul_one] at h1
        have hk1 : (star (ket (Pi.single 0 1) (Pi.single 1 1)) ⬝ᵥ
            (C *ᵥ ket (Pi.single 0 1) (Pi.single 1 1))).re = (C (0, 1) (0, 1)).re := by
          simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
        have hk2 : (star (ket (Pi.single 1 1) (Pi.single 0 1)) ⬝ᵥ
            (C *ᵥ ket (Pi.single 1 1) (Pi.single 0 1))).re = (C (1, 0) (1, 0)).re := by
          simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
        rw [hk1, hk2] at h1
        have hd02 := hdiag_nn 0 2 (by decide)
        have hd20 := hdiag_nn 2 0 (by decide)
        have hgb_extra : 0 ≤ g * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) :=
          mul_nonneg hg.le (add_nonneg hd02 hd20)
        have hsub : 0 ≤ a / p + g * b := by
          have hb_eq : g * b = g * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
              g * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) := by dsimp only [b]; ring
          linarith only [h1, hgb_extra, hb_eq]
        have h3 : (1 + 2) * a / p + g * (1 + 2) * b = 3 * (a / p + g * b) := by ring
        linarith only [hc_nn, hsub, h3]
      · -- Generic case `β > 0, γ > 0`: `k = 1 / (β * γ) ≥ 2`.
        have hβp : 0 < β := hβ.lt_of_ne' hβ0
        have hγp : 0 < γ := hγ.lt_of_ne' hγ0
        let k : ℝ := 1 / (β * γ)
        have hk_pos : 0 < k := by positivity
        have hk2 : 2 ≤ k := by
          rw [le_div_iff₀ (mul_pos hβp hγp)]; nlinarith [sq_nonneg (β - γ)]
        refine ⟨k, hk2, ?_⟩
        -- Term 1: `e₁ ⊗ e₁` (`α = β`)
        have he11 := hpair_avg (Pi.single 1 1) (Pi.single 1 1) (by simp) (by simp) hβ
          (by simp)
        dsimp only at he11
        -- Term 2: `e₂ ⊗ e₂` (`α = γ`)
        have he22 := hpair_avg (Pi.single 2 1) (Pi.single 2 1) (by simp) (by simp) hγ
          (by simp)
        dsimp only at he22
        have hsum12 :
            (star (ket (Pi.single 1 1) (Pi.single 1 1) - ((g * β : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
              (C *ᵥ (ket (Pi.single 1 1) (Pi.single 1 1) - ((g * β : ℝ) : ℂ) • eij 0 0))).re +
            (star (ket (Pi.single 2 1) (Pi.single 2 1) - ((g * γ : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
              (C *ᵥ (ket (Pi.single 2 1) (Pi.single 2 1) - ((g * γ : ℝ) : ℂ) • eij 0 0))).re =
            a / p + (star Vperp ⬝ᵥ (C *ᵥ Vperp)).re := by
          have hv1 : ket (Pi.single 1 1) (Pi.single 1 1) - ((g * β : ℝ) : ℂ) • eij 0 0 =
              (β : ℝ) • (V - (g : ℂ) • eij 0 0) + (γ : ℝ) • Vperp := by
            funext ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
              simp [ket, V, Vperp, eij, Complex.real_smul, Pi.single_apply] <;>
              (first | ring1 | (norm_cast; linarith only [hbg]))
          have hv2 : ket (Pi.single 2 1) (Pi.single 2 1) - ((g * γ : ℝ) : ℂ) • eij 0 0 =
              (γ : ℝ) • (V - (g : ℂ) • eij 0 0) - (β : ℝ) • Vperp := by
            funext ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
              simp [ket, V, Vperp, eij, Complex.real_smul, Pi.single_apply] <;>
              (first | ring1 | (norm_cast; linarith only [hbg]))
          rw [hv1, hv2, ← hVg_eval]
          set u := V - (g : ℂ) • eij 0 0
          have hid :
              star ((β : ℝ) • u + (γ : ℝ) • Vperp) ⬝ᵥ (C *ᵥ ((β : ℝ) • u + (γ : ℝ) • Vperp)) +
              star ((γ : ℝ) • u - (β : ℝ) • Vperp) ⬝ᵥ (C *ᵥ ((γ : ℝ) • u - (β : ℝ) • Vperp)) =
              ((β ^ 2 + γ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (C *ᵥ u) + star Vperp ⬝ᵥ (C *ᵥ Vperp)) := by
            simp only [star_add, star_sub, star_smul, star_trivial, mulVec_add, mulVec_sub, mulVec_smul,
              add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
              dotProduct_smul, Complex.real_smul]
            push_cast; ring
          have hre := congrArg Complex.re hid
          rw [hbg, Complex.ofReal_one, one_mul, Complex.add_re, Complex.add_re] at hre
          exact hre
        have hdiag_e (r s : T) : (star (ket (Pi.single r 1) (Pi.single s 1)) ⬝ᵥ
            (C *ᵥ ket (Pi.single r 1) (Pi.single s 1))).re = (C (r, s) (r, s)).re := by
          fin_cases r <;> fin_cases s <;>
            simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply]
        simp only [hdiag_e] at he11 he22
        -- Term 3: 4-phase average over `u_ω = (0, √β, ω √γ), v_ω = (0, √β, ω̄ √γ)` (`α = 1`).
        have hph (ω : ℂ) (hω : conj ω * ω = 1) :=
          hpair_avg ((Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1)
                    ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1)
                    (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
                    (by
                      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
                        ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
                        map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
                      have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
                        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
                      have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
                        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
                      calc (β : ℂ) * (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) +
                            (γ : ℂ) * (conj ω * (Real.sqrt γ : ℂ)) * (ω * (Real.sqrt γ : ℂ))
                          = (β : ℂ) * ((Real.sqrt β : ℂ) * (Real.sqrt β : ℂ)) +
                            (γ : ℂ) * (conj ω * ω) * ((Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) := by ring
                        _ = ((β ^ 2 + γ ^ 2 : ℝ) : ℂ) := by rw [hsb, hsg, hω]; push_cast; ring
                        _ = 1 := by rw [hbg]; simp)
        have hph4 := add_nonneg
          (add_nonneg (hph 1 (by norm_num)) (hph (-1) (by norm_num)))
          (add_nonneg (hph Complex.I (by simp [Complex.conj_I]))
            (hph (-Complex.I) (by simp [Complex.conj_I])))
        have hph_eval :
            let u (ω : ℂ) : Wick.C := (Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1
            let v (ω : ℂ) : Wick.C := (Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1
            let B (ω : ℂ) : T × T → ℂ := ket (u ω) (v ω) - ((g * 1 : ℝ) : ℂ) • eij 0 0
            (star (B 1) ⬝ᵥ (C *ᵥ B 1) + star (B (-1)) ⬝ᵥ (C *ᵥ B (-1)) +
             star (B Complex.I) ⬝ᵥ (C *ᵥ B Complex.I) +
             star (B (-Complex.I)) ⬝ᵥ (C *ᵥ B (-Complex.I))) =
            4 * (star (V - (g : ℂ) • eij 0 0) ⬝ᵥ (C *ᵥ (V - (g : ℂ) • eij 0 0)) +
              ((β * γ : ℝ) : ℂ) * (C (1, 2) (1, 2) + C (2, 1) (2, 1))) := by
          dsimp only
          have hBeq (ω : ℂ) (hω : conj ω * ω = 1) :
              ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1)
                  ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                  ((g * 1 : ℝ) : ℂ) • eij 0 0 =
              (V - (g : ℂ) • eij 0 0) + (Real.sqrt (β * γ) : ℂ) • (conj ω • eij 1 2 + ω • eij 2 1) := by
            have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
            have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
            have hsg2 : (Real.sqrt γ : ℂ) ^ 2 = (γ : ℂ) := by exact_mod_cast Real.sq_sqrt hγ
            have hsbg : (Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) = (Real.sqrt (β * γ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.sqrt_mul hβ]
            funext ⟨r, s⟩
            fin_cases r <;> fin_cases s <;>
              simp [ket, V, eij, Pi.single_apply, hsb, hsg, hsg2] <;>
              (first | ring1 | (linear_combination (γ : ℂ) * hω + ω * conj ω * hsg2) |
                (linear_combination conj ω * hsbg) | (linear_combination ω * hsbg))
          rw [hBeq 1 (by norm_num), hBeq (-1) (by norm_num),
            hBeq Complex.I (by simp [Complex.conj_I]),
            hBeq (-Complex.I) (by simp [Complex.conj_I])]
          set U := V - (g : ℂ) • eij 0 0
          set r : ℂ := (Real.sqrt (β * γ) : ℂ)
          have hr2 : r * r = ((β * γ : ℝ) : ℂ) := by
            rw [show r = (Real.sqrt (β * γ) : ℂ) from rfl, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (mul_nonneg hβ hγ)]
          have h12 : star (eij 1 2) ⬝ᵥ (C *ᵥ eij 1 2) = C (1, 2) (1, 2) := by
            simp [eij, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]
          have h21 : star (eij 2 1) ⬝ᵥ (C *ᵥ eij 2 1) = C (2, 1) (2, 1) := by
            simp [eij, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three]
          have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
              star (U + r • (conj ω • eij 1 2 + ω • eij 2 1)) ⬝ᵥ
                (C *ᵥ (U + r • (conj ω • eij 1 2 + ω • eij 2 1))) =
              (star U ⬝ᵥ (C *ᵥ U) + r * r * (C (1, 2) (1, 2) + C (2, 1) (2, 1))) +
              ω * (r * (star U ⬝ᵥ (C *ᵥ eij 2 1) + star (eij 1 2) ⬝ᵥ (C *ᵥ U))) +
              conj ω * (r * (star U ⬝ᵥ (C *ᵥ eij 1 2) + star (eij 2 1) ⬝ᵥ (C *ᵥ U))) +
              ω ^ 2 * (r * r * (star (eij 1 2) ⬝ᵥ (C *ᵥ eij 2 1))) +
              conj ω ^ 2 * (r * r * (star (eij 2 1) ⬝ᵥ (C *ᵥ eij 1 2))) := by
            simp only [star_add, star_smul, mulVec_add, mulVec_smul,
              add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
              smul_eq_mul, Complex.star_def, starRingEnd_self_apply,
              show conj r = r by simp [r], h12, h21]
            linear_combination r * r * (C (1, 2) (1, 2) + C (2, 1) (2, 1)) * hω
          rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
            hexp Complex.I (by simp [Complex.conj_I]),
            hexp (-Complex.I) (by simp [Complex.conj_I]), hr2]
          simp only [map_one, map_neg, Complex.conj_I, neg_neg]
          ring_nf; simp [Complex.I_sq]
        have harm_eval :
            let u (ω : ℂ) : Wick.C := (Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1
            let v (ω : ℂ) : Wick.C := (Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1
            ((star (ket (Pi.single 0 1) (v 1)) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) (v 1))) +
             (star (ket (Pi.single 0 1) (v (-1))) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) (v (-1)))) +
             (star (ket (Pi.single 0 1) (v Complex.I)) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) (v Complex.I))) +
             (star (ket (Pi.single 0 1) (v (-Complex.I))) ⬝ᵥ (C *ᵥ ket (Pi.single 0 1) (v (-Complex.I))))) =
            4 * ((β : ℂ) * C (0, 1) (0, 1) + (γ : ℂ) * C (0, 2) (0, 2)) := by
          dsimp only
          have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
          have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
          have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
              star (ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1)) ⬝ᵥ
                (C *ᵥ ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj ω * Real.sqrt γ : ℂ) • Pi.single 2 1)) =
              ((β : ℂ) * C (0, 1) (0, 1) + (γ : ℂ) * C (0, 2) (0, 2)) +
              ω * ((Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) * C (0, 2) (0, 1)) +
              conj ω * ((Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) * C (0, 1) (0, 2)) := by
            simp only [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
              Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              Pi.star_apply, Complex.star_def, map_add, map_mul, map_one, map_zero, Complex.conj_ofReal,
              starRingEnd_self_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
              mul_one, mul_zero, add_zero, zero_add, zero_mul]
            linear_combination C (0, 1) (0, 1) * hsb + C (0, 2) (0, 2) * (ω * conj ω * hsg + (γ : ℂ) * hω)
          rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
            hexp Complex.I (by simp [Complex.conj_I]),
            hexp (-Complex.I) (by simp [Complex.conj_I])]
          simp only [map_one, map_neg, Complex.conj_I, Complex.I_mul_I]; ring
        have harm_eval2 :
            let u (ω : ℂ) : Wick.C := (Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1
            ((star (ket (u 1) (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket (u 1) (Pi.single 0 1))) +
             (star (ket (u (-1)) (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket (u (-1)) (Pi.single 0 1))) +
             (star (ket (u Complex.I) (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket (u Complex.I) (Pi.single 0 1))) +
             (star (ket (u (-Complex.I)) (Pi.single 0 1)) ⬝ᵥ (C *ᵥ ket (u (-Complex.I)) (Pi.single 0 1)))) =
            4 * ((β : ℂ) * C (1, 0) (1, 0) + (γ : ℂ) * C (2, 0) (2, 0)) := by
          dsimp only
          have hsb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
          have hsg : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
          have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
              star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
                (C *ᵥ ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (ω * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) =
              ((β : ℂ) * C (1, 0) (1, 0) + (γ : ℂ) * C (2, 0) (2, 0)) +
              ω * ((Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) * C (1, 0) (2, 0)) +
              conj ω * ((Real.sqrt β : ℂ) * (Real.sqrt γ : ℂ) * C (2, 0) (1, 0)) := by
            simp only [ket, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
              Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              Pi.star_apply, Complex.star_def, map_add, map_mul, map_one, map_zero, Complex.conj_ofReal,
              starRingEnd_self_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
              mul_one, mul_zero, add_zero, zero_add, zero_mul]
            linear_combination C (1, 0) (1, 0) * hsb + C (2, 0) (2, 0) * (conj ω * ω * hsg + (γ : ℂ) * hω)
          rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
            hexp Complex.I (by simp [Complex.conj_I]),
            hexp (-Complex.I) (by simp [Complex.conj_I])]
          simp only [map_one, map_neg, Complex.conj_I, Complex.I_mul_I]; ring
        have hph_re := congrArg Complex.re hph_eval
        have ha1_re := congrArg Complex.re harm_eval
        have ha2_re := congrArg Complex.re harm_eval2
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hph_re ha1_re ha2_re
        rw [hVg_eval] at hph_re
        have hph_comb : 0 ≤ a / p + β * γ * ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
            g * (β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
                 γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re)) := by
          have hga := congrArg (fun t => g * t) (congrArg₂ (· + ·) ha1_re ha2_re)
          have h4_eq :
              ((star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (1 * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj 1 * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
                (C *ᵥ (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (1 * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj 1 * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0))).re +
               g * 1 * ((star (ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj 1 * Real.sqrt γ : ℂ) • Pi.single 2 1)) ⬝ᵥ
                (C *ᵥ ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj 1 * Real.sqrt γ : ℂ) • Pi.single 2 1))).re +
                (star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (1 * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
                (C *ᵥ ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (1 * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1))).re) +
               ((star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
                (C *ᵥ (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0))).re +
               g * 1 * ((star (ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1)) ⬝ᵥ
                (C *ᵥ ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1))).re +
                (star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
                (C *ᵥ ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-1 : ℂ) * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1))).re))) +
              (((star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
                (C *ᵥ (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0))).re +
               g * 1 * ((star (ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1)) ⬝ᵥ
                (C *ᵥ ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1))).re +
                (star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
                (C *ᵥ ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + (Complex.I * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1))).re)) +
               ((star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0) ⬝ᵥ
                (C *ᵥ (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1)
                ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1) -
                ((g * 1 : ℝ) : ℂ) • eij 0 0))).re +
               g * 1 * ((star (ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1)) ⬝ᵥ
                (C *ᵥ ket (Pi.single 0 1) ((Real.sqrt β : ℂ) • Pi.single 1 1 + (conj (-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1))).re +
                (star (ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1)) ⬝ᵥ
                (C *ᵥ ket ((Real.sqrt β : ℂ) • Pi.single 1 1 + ((-Complex.I) * Real.sqrt γ : ℂ) • Pi.single 2 1) (Pi.single 0 1))).re))) =
              4 * (a / p + β * γ * ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
                g * (β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
                     γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re))) := by
            linear_combination hph_re + hga
          have h0_4 : 0 ≤ 4 * (a / p + β * γ * ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
              g * (β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
                   γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re))) := by
            rw [← h4_eq]; exact hph4
          linarith only [h0_4]
        have hscaled := mul_le_mul_of_nonneg_left hph_comb hk_pos.le
        have hkbg : k * (β * γ) = 1 := by dsimp only [k]; field_simp [hβp.ne', hγp.ne']
        have hβ1 : β ≤ 1 := by nlinarith only [hbg, hβ]
        have hγ1 : γ ≤ 1 := by nlinarith only [hbg, hγ]
        have hd01 := hdiag_nn 0 1 (by decide)
        have hd02 := hdiag_nn 0 2 (by decide)
        have hd10 := hdiag_nn 1 0 (by decide)
        have hd20 := hdiag_nn 2 0 (by decide)
        have hcomb_sum : 0 ≤ a / p + (star Vperp ⬝ᵥ (C *ᵥ Vperp)).re +
            g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
            g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) := by
          linarith only [he11, he22, hsum12]
        have hscaled_rw : 0 ≤ k * (a / p) + ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
            k * g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
            k * g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) := by
          have hid : k * (a / p + β * γ * ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
              g * (β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
                   γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re))) =
              k * (a / p) + (k * (β * γ)) * ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
              k * g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
              k * g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) := by ring
          rw [hid, hkbg, one_mul] at hscaled
          linarith only [hscaled]
        have harm1 : (1 + k) * g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) ≤
            g * (1 + k) * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) := by
          have h1 : (1 + k) * g * β ≤ (1 + k) * g * 1 :=
            mul_le_mul_of_nonneg_left hβ1 (mul_nonneg (by linarith only [hk_pos]) hg.le)
          exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (add_nonneg hd01 hd10)
        have harm2 : (1 + k) * g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) ≤
            g * (1 + k) * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) := by
          have h1 : (1 + k) * g * γ ≤ (1 + k) * g * 1 :=
            mul_le_mul_of_nonneg_left hγ1 (mul_nonneg (by linarith only [hk_pos]) hg.le)
          exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (add_nonneg hd02 hd20)
        have hsum_all :
            c + (1 + k) * a / p + g * (1 + k) * b =
            (a / p + (star Vperp ⬝ᵥ (C *ᵥ Vperp)).re +
              g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
              g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re)) +
            (k * (a / p) + ((C (1, 2) (1, 2)).re + (C (2, 1) (2, 1)).re) +
              k * g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) +
              k * g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re)) +
            (g * (1 + k) * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re) -
              (1 + k) * g * β * ((C (0, 1) (0, 1)).re + (C (1, 0) (1, 0)).re)) +
            (g * (1 + k) * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re) -
              (1 + k) * g * γ * ((C (0, 2) (0, 2)).re + (C (2, 0) (2, 0)).re)) := by
          dsimp only [b, c]; ring
        linarith only [hcomb_sum, hscaled_rw, harm1, harm2, hsum_all]
  obtain ⟨k, hk2, hbound⟩ := hmain
  have hk_pos : 0 < 1 + k := by linarith
  have hdiv : 0 ≤ p * c / (1 + k) + a + Real.sqrt (p * q) * b := by
    have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg hp.le hk_pos.le)
    have hpg_eq : p * g = Real.sqrt (p * q) := by
      rw [show p = Real.sqrt p * Real.sqrt p from (Real.mul_self_sqrt hp.le).symm,
        mul_assoc, hpg, ← Real.sqrt_mul hp.le, Real.mul_self_sqrt hp.le]
    have h1 : p / (1 + k) * (c + (1 + k) * a / p + g * (1 + k) * b) =
        p * c / (1 + k) + a + p * g * b := by
      field_simp [hp.ne', hk_pos.ne']
    rw [mul_zero, h1, hpg_eq] at hmul
    exact hmul
  have hpc_le : p * c / (1 + k) ≤ hParam p * c := by
    have h1 : p / (1 + k) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h2 : (1 / 3 : ℝ) ≤ hParam p := le_max_left _ _
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hc_nn
    simpa [mul_div_right_comm] using this
  have hsqrt_le : Real.sqrt (p * q) * b ≤ hParam p * b :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hb_nn
  have hbc_eq : hParam p * c + hParam p * b = hParam p * (1 - a) := by
    rw [← mul_add, show c + b = 1 - a by linarith only [hsum_abc]]
  have ha_ge : -hParam p * (1 - a) ≤ a := by linarith only [hdiv, hpc_le, hsqrt_le, hbc_eq]
  have h1mh : 0 < 1 - hParam p := sub_pos.mpr (hParam_lt_one p)
  rw [div_le_iff₀ h1mh]
  linarith only [ha_ge]

/-! ### Lemma `lem:six-kernel`: active kernels with `λ₇ = λ₈ = λ₉ = 1` -/

/-- Scaled APPT matrix `M₇` with `λ₇ = λ₈ = λ₉ = 1`. -/
def scaledSpec (lam : Spec) : Prop :=
  Feasible lam ∧ lam 6 = 1 ∧ lam 7 = 1 ∧ lam 8 = 1

/-- Test 7 active at `(1, v, w)` with `1 ≥ v ≥ w ≥ 0`. -/
def Active7 (lam : Spec) (v w : ℝ) : Prop :=
  scaledSpec lam ∧ 0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧ H lam 5 6 *ᵥ ![1, v, w] = 0

/-- Test 6 active at `(1, v, w)` with `1 ≥ v ≥ w ≥ 0`. -/
def Active6 (lam : Spec) (v w : ℝ) : Prop :=
  scaledSpec lam ∧ 0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧ H lam 6 5 *ᵥ ![1, v, w] = 0

/-- Helper: the elementary lower bound `L(w) = (1 / (1.15 * (1.15 - w)) - 1) * w² / 2 > w - 1/2`
on `[0.5, 0.575]`. -/
private theorem kernel_L_gt {w : ℝ} (hw1 : 1 / 2 ≤ w) (hw2 : w ≤ 0.575) :
    w - 1 / 2 < (1 / (1.15 * (1.15 - w)) - 1) * w ^ 2 / 2 := by
  have hmono : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 0.575 →
      (1 / (1.15 * (1.15 - a)) - 1) * a ^ 2 / 2 ≤
      (1 / (1.15 * (1.15 - b)) - 1) * b ^ 2 / 2 := by
    intro a b ha hab hb
    have hda : 0 < 1.15 * (1.15 - a) := by nlinarith
    have hdb : 0 < 1.15 * (1.15 - b) := by nlinarith
    have hinv : 1 / (1.15 * (1.15 - a)) ≤ 1 / (1.15 * (1.15 - b)) :=
      one_div_le_one_div_of_le hdb (by nlinarith)
    have hpos_a : 0 ≤ 1 / (1.15 * (1.15 - a)) - 1 := by
      have : 1.15 * (1.15 - a) ≤ 1 := by nlinarith
      linarith [one_le_one_div hda this]
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith
  by_cases hc1 : w ≤ 0.542
  · have h0 := hmono (1 / 2) w le_rfl hw1 (hc1.trans (by norm_num))
    have hval : (0.542 - 1 / 2 : ℝ) < (1 / (1.15 * (1.15 - 1 / 2)) - 1) * (1 / 2) ^ 2 / 2 := by
      norm_num
    linarith
  · push Not at hc1
    by_cases hc2 : w ≤ 0.562
    · have h0 := hmono 0.542 w (by norm_num) hc1.le (hc2.trans (by norm_num))
      have hval : (0.562 - 1 / 2 : ℝ) < (1 / (1.15 * (1.15 - 0.542)) - 1) * 0.542 ^ 2 / 2 := by
        norm_num
      linarith
    · push Not at hc2
      have h0 := hmono 0.562 w (by norm_num) hc2.le hw2
      have hval : (0.575 - 1 / 2 : ℝ) < (1 / (1.15 * (1.15 - 0.562)) - 1) * 0.562 ^ 2 / 2 := by
        norm_num
      linarith

/-- `lem:six-kernel` (first claim): every active kernel of test 7 with `λ₇ = λ₈ = λ₉ = 1`
satisfies `v² + w² > 0.66`. -/
theorem lem_six_kernel_7 {lam : Spec} {v w : ℝ} (h : Active7 lam v w) :
    0.66 < v ^ 2 + w ^ 2 := by
  rcases h with ⟨⟨hf, h6, h7, h8⟩, hw0, hwv, hv1, hker⟩
  have h0 : 2 + (1 - lam 0) * v + (lam 5 - lam 1) * w = 0 := by
    have := congrFun hker 0
    simp [H, mulVec, dotProduct, Fin.sum_univ_three, h7, h8] at this
    linarith
  have h1 : (1 - lam 0) + 2 * v + (lam 4 - lam 2) * w = 0 := by
    have := congrFun hker 1
    simp [H, mulVec, dotProduct, Fin.sum_univ_three, h6, h7] at this
    linarith
  set A := lam 0 - 1; set B := lam 1 - lam 5; set C := lam 2 - lam 4
  have hA : A ≥ 0 := by linarith [hf.1 (show (0 : Fin 9) ≤ 8 by decide)]
  have hB : B ≥ 0 := by linarith [hf.1 (show (1 : Fin 9) ≤ 5 by decide)]
  have hC : C ≥ 0 := by linarith [hf.1 (show (2 : Fin 9) ≤ 4 by decide)]
  have hAB : B ≤ A := by
    linarith [hf.1 (show (0 : Fin 9) ≤ 1 by decide), hf.1 (show (5 : Fin 9) ≤ 8 by decide)]
  have hsum : A * v + B * w = 2 := by linarith
  have hAv : A ≤ 2 * v := by nlinarith
  have hvvw : 1 ≤ v * (v + w) := by nlinarith
  have hsq2 : 2 * v * (v + w) ≤ (1 + Real.sqrt 2) * (v ^ 2 + w ^ 2) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ (1 + Real.sqrt 2) * ((Real.sqrt 2 - 1) * v - w) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (1 + Real.sqrt 2) * (v ^ 2 + w ^ 2) - 2 * v * (v + w) =
        (1 + Real.sqrt 2) * ((Real.sqrt 2 - 1) * v - w) ^ 2 := by
      linear_combination (-(Real.sqrt 2 - 1) * v ^ 2 + 2 * v * w) * hs
    linarith
  have hsqrt2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

set_option maxHeartbeats 800000 in
/-- `lem:six-kernel` (first claim): every active kernel of test 6 with `λ₇ = λ₈ = λ₉ = 1`
satisfies `v² + w² > 0.66`. -/
theorem lem_six_kernel_6 {lam : Spec} {v w : ℝ} (h : Active6 lam v w) :
    0.66 < v ^ 2 + w ^ 2 := by
  rcases h with ⟨⟨hf, h6, h7, h8⟩, hw0, hwv, hv1, hker⟩
  by_cases hE0 : lam 5 = 1
  · have hM : H lam 6 5 = H lam 5 6 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, hE0, h6]
    rw [hM] at hker
    exact lem_six_kernel_7 ⟨⟨hf, h6, h7, h8⟩, hw0, hwv, hv1, hker⟩
  · have hE_pos : 0 < lam 5 - 1 :=
      sub_pos.mpr ((hf.1 (show (5 : Fin 9) ≤ 6 by decide)).trans_eq' h6 |>.lt_of_ne' hE0)
    set A := lam 0 - 1
    set B := lam 1 - lam 5
    set C := lam 2 - lam 4
    set D := lam 3
    set E := lam 5 - 1
    set e := lam 5
    have hA_nn : 0 ≤ A := by linarith [hf.1 (show (0 : Fin 9) ≤ 8 by decide)]
    have hB_nn : 0 ≤ B := by linarith [hf.1 (show (1 : Fin 9) ≤ 5 by decide)]
    have hC_nn : 0 ≤ C := by linarith [hf.1 (show (2 : Fin 9) ≤ 4 by decide)]
    have hD_nn : 0 ≤ D := hf.2.1 3
    have hABE : B + E ≤ A := by linarith [hf.1 (show (0 : Fin 9) ≤ 1 by decide)]
    have hr0 : A * v + (B + E) * w = 2 := by
      have := congrFun hker 0
      simp [H, mulVec, dotProduct, Fin.sum_univ_three, h6, h7, h8] at this
      linarith
    have hr1 : A = 2 * e * v - C * w := by
      have := congrFun hker 1
      simp [H, mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have hr2 : B + E = 2 * D * w - C * v := by
      have := congrFun hker 2
      simp [H, mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have hv_pos : 0 < v := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := hle.antisymm (hw0.trans hwv)
      have hw0' : w = 0 := le_antisymm (by linarith) hw0
      rw [hv0, hw0'] at hr0; norm_num at hr0
    have he_lo : 1 / (v * (v + w)) + C * w / (2 * v) ≤ e := by
      have hvw_pos : 0 < v + w := by linarith
      have hA_lo : 2 / (v + w) ≤ A := (div_le_iff₀ hvw_pos).mpr (by nlinarith)
      have hmul : 2 * v * (1 / (v * (v + w)) + C * w / (2 * v)) ≤ 2 * v * e := by
        have hl : 2 * v * (1 / (v * (v + w)) + C * w / (2 * v)) = 2 / (v + w) + C * w := by
          field_simp [hv_pos.ne', hvw_pos.ne']
        rw [hl]; linarith
      linarith [le_of_mul_le_mul_left hmul (by linarith : 0 < 2 * v)]
    -- Test `M₇` on `(1, v + δ₁, w + δ₂)` using `M₇.PosSemidef`.
    have hM7_quad (δ1 δ2 : ℝ) :
        0 ≤ 2 * E * (w - v ^ 2) + 2 * E * (-2 * v * δ1 + δ2) +
          (2 * δ1 ^ 2 - 2 * C * δ1 * δ2 + 2 * D * δ2 ^ 2) := by
      let q : T → ℝ := ![1, v + δ1, w + δ2]
      have hpsd := hf.2.2.1.dotProduct_mulVec_nonneg q
      have hdiff : H lam 5 6 = H lam 6 5 + E • !![(0 : ℝ), 0, 1; 0, -2, 0; 1, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [H, E, h6]; try ring)
      have hq6 : q ⬝ᵥ (H lam 6 5 *ᵥ q) =
          ![0, δ1, δ2] ⬝ᵥ (H lam 6 5 *ᵥ ![0, δ1, δ2]) := by
        let s : T → ℝ := ![1, v, w]
        let δ : T → ℝ := ![0, δ1, δ2]
        have hq_eq : q = s + δ := by funext i; fin_cases i <;> simp [q, s, δ]
        rw [hq_eq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          show H lam 6 5 *ᵥ s = 0 from hker]
        simp only [dotProduct_zero, zero_add]
        have hsym : s ⬝ᵥ (H lam 6 5 *ᵥ δ) = δ ⬝ᵥ (H lam 6 5 *ᵥ s) := by
          simp [dotProduct, mulVec, H, Fin.sum_univ_three]; ring
        rw [hsym, hker, dotProduct_zero, zero_add]
      have hM6_d : (![0, δ1, δ2] : T → ℝ) ⬝ᵥ (H lam 6 5 *ᵥ ![0, δ1, δ2]) =
          2 * e * δ1 ^ 2 - 2 * C * δ1 * δ2 + 2 * D * δ2 ^ 2 := by
        simp [H, e, C, D, dotProduct, mulVec, Fin.sum_univ_three]; ring
      have hΔ : q ⬝ᵥ ((E • !![(0 : ℝ), 0, 1; 0, -2, 0; 1, 0, 0]) *ᵥ q) =
          2 * E * (w - v ^ 2) + 2 * E * (-2 * v * δ1 + δ2) - 2 * E * δ1 ^ 2 := by
        simp [q, dotProduct, mulVec, Fin.sum_univ_three]; ring
      simp only [star_trivial] at hpsd
      rw [hdiff, add_mulVec, dotProduct_add, hq6, hM6_d, hΔ] at hpsd
      have he1 : e = 1 + E := by simp [e, E]
      linarith
    have h4DC : 0 ≤ 4 * D - C ^ 2 := by
      have h1 := hf.2.2.1.dotProduct_mulVec_nonneg ![0, C, 2]
      simp [H, C, D, h6, dotProduct, mulVec, Fin.sum_univ_three] at h1
      linarith
    have hmin_ineq : E * (v ^ 2 + (1 - C * v) ^ 2 / (4 * D - C ^ 2)) ≤ w - v ^ 2 := by
      by_cases h0 : 4 * D - C ^ 2 = 0
      · have hlin (t : ℝ) : 0 ≤ 2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 +
            2 * E * (1 - C * v) * t := by
          have := hM7_quad (E * v + C / 2 * t) t
          nlinarith [h0]
        have h1Cv : 1 - C * v = 0 := by
          by_contra hne
          have := hlin (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - C * v)))
          have hden : 2 * E * (1 - C * v) ≠ 0 := mul_ne_zero (by linarith) hne
          rw [mul_div_cancel₀ _ hden] at this; linarith
        have hlin0 := hlin 0
        rw [h0, div_zero, add_zero]
        nlinarith [hE_pos]
      · have hpos : 0 < 4 * D - C ^ 2 := h4DC.lt_of_ne' h0
        let t := -2 * E * (1 - C * v) / (4 * D - C ^ 2)
        have hq := hM7_quad (E * v + C / 2 * t) t
        have halg : 2 * E * (w - v ^ 2) + 2 * E * (-2 * v * (E * v + C / 2 * t) + t) +
            (2 * (E * v + C / 2 * t) ^ 2 - 2 * C * (E * v + C / 2 * t) * t + 2 * D * t ^ 2) =
            2 * E * (w - v ^ 2 - E * v ^ 2 - E * (1 - C * v) ^ 2 / (4 * D - C ^ 2)) := by
          dsimp only [t]; field_simp [hpos.ne']; ring
        rw [halg] at hq
        have hq' := nonneg_of_mul_nonneg_right hq (by linarith : 0 < 2 * E)
        have hdist : E * (v ^ 2 + (1 - C * v) ^ 2 / (4 * D - C ^ 2)) =
            E * v ^ 2 + E * (1 - C * v) ^ 2 / (4 * D - C ^ 2) := by ring
        linarith
    -- Derive `w ≥ e v² ≥ 1/2 + y w / 2` where `y = C v ≥ 0`.
    set y := C * v
    have hy_nn : 0 ≤ y := mul_nonneg hC_nn hv_pos.le
    have hw_ev : e * v ^ 2 ≤ w := by
      have hterm : 0 ≤ (1 - C * v) ^ 2 / (4 * D - C ^ 2) := by positivity
      have he1 : e = 1 + E := by simp [e, E]
      nlinarith [hmin_ineq, hE_pos]
    have hev_lo : 1 / 2 + y * w / 2 ≤ e * v ^ 2 := by
      have hvw_pos : 0 < v + w := by linarith
      have h1 : 1 / 2 ≤ v / (v + w) := by
        rw [div_le_div_iff₀ (by norm_num) hvw_pos]; linarith
      have h2 := mul_le_mul_of_nonneg_right he_lo (sq_nonneg v)
      have hl : (1 / (v * (v + w)) + C * w / (2 * v)) * v ^ 2 = v / (v + w) + y * w / 2 := by
        dsimp only [y]; field_simp [hv_pos.ne', hvw_pos.ne']
      rw [hl] at h2
      linarith
    have hw_lo : 1 / 2 ≤ w := by linarith [mul_nonneg hy_nn hw0]
    -- Suppose for contradiction that `v² + w² ≤ 0.66`.
    by_contra hle; push Not at hle
    have hvw_le : v + w ≤ 1.15 := by nlinarith [sq_nonneg (v - w)]
    have hw_hi : w ≤ 0.575 := by linarith
    have hD_hi : D * w ^ 2 ≤ (1 + y * w) / 2 := by
      have hident : 2 * D * w ^ 2 = 2 - 2 * e * v ^ 2 + 2 * y * w := by
        dsimp only [y]
        linear_combination hr0 - v * hr1 - w * hr2
      linarith [hev_lo]
    have hE_lo : 1 / (1.15 * (1.15 - w)) - 1 ≤ E := by
      have hv_le : v ≤ 1.15 - w := by linarith
      have h1 : v * (v + w) ≤ 1.15 * (1.15 - w) := by nlinarith
      have h2 : 1 / (1.15 * (1.15 - w)) ≤ 1 / (v * (v + w)) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h3 : 0 ≤ C * w / (2 * v) := by positivity
      have he1 : e = 1 + E := by simp [e, E]
      linarith
    have hL_def : (1 / (1.15 * (1.15 - w)) - 1) * w ^ 2 / 2 ≤ E * w ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE_lo (sq_nonneg w)) (by norm_num)
    set L := (1 / (1.15 * (1.15 - w)) - 1) * w ^ 2 / 2
    have hL_nn : 0 ≤ L := by
      have h1 : 1.15 * (1.15 - w) ≤ 1 := by linarith only [hw_lo]
      have h1p : 0 < 1.15 * (1.15 - w) := by linarith only [hw_hi]
      have h2 : 0 ≤ 1 / (1.15 * (1.15 - w)) - 1 := by linarith only [one_le_one_div h1p h1]
      exact div_nonneg (mul_nonneg h2 (sq_nonneg w)) (by norm_num)
    have h4DC_hi : 4 * D - C ^ 2 ≤ 2 * (1 + y * w) / w ^ 2 := by
      have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos (by linarith only [hw_lo])
      rw [le_div_iff₀ hw2_pos]
      have hsqCw : 0 ≤ C ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg C) (sq_nonneg w)
      linarith only [hD_hi, hsqCw]
    have hgap : w - 1 / 2 ≥ y * w / 2 + L * ((1 - y) ^ 2 / (1 + y * w)) := by
      have h1 : E * (1 - y) ^ 2 / (4 * D - C ^ 2) ≤ w - e * v ^ 2 := by
        have he1 : e = 1 + E := by simp [e, E]
        have hd : E * (v ^ 2 + (1 - y) ^ 2 / (4 * D - C ^ 2)) =
            E * v ^ 2 + E * (1 - y) ^ 2 / (4 * D - C ^ 2) := by ring
        have hev : e * v ^ 2 = v ^ 2 + E * v ^ 2 := by rw [he1]; ring
        linarith only [hmin_ineq, hd, hev]
      have h2 : L * ((1 - y) ^ 2 / (1 + y * w)) ≤ E * (1 - y) ^ 2 / (4 * D - C ^ 2) := by
        by_cases hz : 4 * D - C ^ 2 = 0
        · rw [hz, div_zero]
          -- Wait: if `4D - C² = 0`, we already got `1 - y = 0` above!
          have h1y : 1 - y = 0 := by
            by_contra hne
            have := hM7_quad (E * v + C / 2 * (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y))))
              (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y)))
            have hden : 2 * E * (1 - y) ≠ 0 := mul_ne_zero (by linarith only [hE_pos]) hne
            have halg : 2 * E * (w - v ^ 2) +
                2 * E * (-2 * v * (E * v + C / 2 * (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y)))) +
                  (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y)))) +
                (2 * (E * v + C / 2 * (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y)))) ^ 2 -
                 2 * C * (E * v + C / 2 * (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y)))) *
                  (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y))) +
                 2 * D * (-(2 * E * (w - v ^ 2) - 2 * E ^ 2 * v ^ 2 + 1) / (2 * E * (1 - y))) ^ 2) = -1 := by
              have h4D : 4 * D = C ^ 2 := by linarith only [hz]
              field_simp [hden]; nlinarith only [h4D]
            rw [halg] at this; linarith only [this]
          rw [h1y]; simp
        · have hpos : 0 < 4 * D - C ^ 2 := h4DC.lt_of_ne' hz
          have h1yw_pos : 0 < 1 + y * w := by nlinarith only [hy_nn, hw_lo]
          have hfrac : w ^ 2 / (2 * (1 + y * w)) ≤ 1 / (4 * D - C ^ 2) := by
            have := one_div_le_one_div_of_le hpos h4DC_hi
            simpa [one_div_div] using this
          calc L * ((1 - y) ^ 2 / (1 + y * w))
              ≤ (E * w ^ 2 / 2) * ((1 - y) ^ 2 / (1 + y * w)) :=
                mul_le_mul_of_nonneg_right hL_def (div_nonneg (sq_nonneg _) h1yw_pos.le)
            _ = E * (1 - y) ^ 2 * (w ^ 2 / (2 * (1 + y * w))) := by
                field_simp [h1yw_pos.ne']
            _ ≤ E * (1 - y) ^ 2 * (1 / (4 * D - C ^ 2)) :=
                mul_le_mul_of_nonneg_left hfrac (mul_nonneg hE_pos.le (sq_nonneg _))
            _ = E * (1 - y) ^ 2 / (4 * D - C ^ 2) := by ring
      linarith only [hev_lo, h1, h2]
    have hmin_gt : min L (w / (2 * (2 + w))) ≤ y * w / 2 + L * ((1 - y) ^ 2 / (1 + y * w)) := by
      have h2w_pos : 0 < 2 + w := by linarith only [hw_lo]
      have h1yw_pos : 0 < 1 + y * w := by nlinarith only [hy_nn, hw_lo]
      by_cases hyw : 1 ≤ (2 + w) * y
      · have h1 : w / (2 * (2 + w)) ≤ y * w / 2 := by
          rw [div_le_div_iff₀ (by linarith only [h2w_pos]) (by norm_num)]
          have hw_mul : 1 * w ≤ ((2 + w) * y) * w :=
            mul_le_mul_of_nonneg_right hyw (by linarith only [hw_lo])
          have hrhs : y * w * (2 * (2 + w)) = 2 * (((2 + w) * y) * w) := by ring
          linarith only [hw_mul, hrhs]
        have h2 : 0 ≤ L * ((1 - y) ^ 2 / (1 + y * w)) :=
          mul_nonneg hL_nn (div_nonneg (sq_nonneg _) h1yw_pos.le)
        exact (min_le_right _ _).trans (by linarith only [h1, h2])
      · push Not at hyw
        have hfrac : 1 - (2 + w) * y ≤ (1 - y) ^ 2 / (1 + y * w) := by
          rw [le_div_iff₀ h1yw_pos]
          have hid : (1 - y) ^ 2 - (1 - (2 + w) * y) * (1 + y * w) =
              y ^ 2 * (1 + w * (2 + w)) := by ring
          have hnn : 0 ≤ y ^ 2 * (1 + w * (2 + w)) :=
            mul_nonneg (sq_nonneg y) (by nlinarith only [hw_lo])
          linarith only [hid, hnn]
        have h1 : y * w / 2 + L * (1 - (2 + w) * y) ≤
            y * w / 2 + L * ((1 - y) ^ 2 / (1 + y * w)) := by
          linarith only [mul_le_mul_of_nonneg_left hfrac hL_nn]
        have hconv : min L (w / (2 * (2 + w))) ≤
            (1 - (2 + w) * y) * L + ((2 + w) * y) * (w / (2 * (2 + w))) := by
          have ht0 : 0 ≤ (2 + w) * y := mul_nonneg h2w_pos.le hy_nn
          have ht1 : 0 ≤ 1 - (2 + w) * y := by linarith only [hyw]
          have hm1 := mul_le_mul_of_nonneg_left (min_le_left L (w / (2 * (2 + w)))) ht1
          have hm2 := mul_le_mul_of_nonneg_left (min_le_right L (w / (2 * (2 + w)))) ht0
          linarith only [hm1, hm2]
        have heq : ((2 + w) * y) * (w / (2 * (2 + w))) = y * w / 2 := by
          field_simp [h2w_pos.ne']
        linarith only [h1, hconv, heq]
    have hL_gt : w - 1 / 2 < L := kernel_L_gt hw_lo hw_hi
    have hR_gt : w - 1 / 2 < w / (2 * (2 + w)) := by
      have h2w_pos : 0 < 2 * (2 + w) := by linarith only [hw_lo]
      have h01 : 0.1 ≤ w / (2 * (2 + w)) := by
        rw [le_div_iff₀ h2w_pos]; linarith only [hw_lo, hw_hi]
      linarith only [h01, hw_hi]
    linarith only [hgap, hmin_gt, lt_min hL_gt hR_gt]

/-- `lem:six-kernel` (second claim): `M = u 8 ≤ 1 / (1 + 0.66) < 0.603` when `M = 1 + F_8`
for a convex combination of active kernels with `λ₇ = λ₈ = λ₉ = 1`. -/
theorem lem_six_kernel_M {M : ℝ}
    (hM_bound : ∃ (k : ℕ) (wt v w : Fin k → ℝ),
      (∀ i, 0 ≤ wt i) ∧ (∑ i, wt i) = 1 ∧
      (∀ i, 0.66 < v i ^ 2 + w i ^ 2) ∧
      M ≤ ∑ i, wt i * (1 / (1 + v i ^ 2 + w i ^ 2))) :
    M < 0.603 := by
  obtain ⟨k, wt, v, w, hnn, hsum, hvw, hle⟩ := hM_bound
  have hterm (i : Fin k) : 1 / (1 + v i ^ 2 + w i ^ 2) < 0.603 := by
    have hpos : 0 < 1 + v i ^ 2 + w i ^ 2 := by linarith [hvw i]
    rw [div_lt_iff₀ hpos]
    linarith [hvw i]
  have hex : ∃ i : Fin k, 0 < wt i := by
    by_contra h; push Not at h
    have : ∑ i : Fin k, wt i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hlt : ∑ i : Fin k, wt i * (1 / (1 + v i ^ 2 + w i ^ 2)) < ∑ i : Fin k, wt i * 0.603 :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hterm i).le (hnn i))
      ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hterm i0) hi0⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  linarith

/-- Fully packaged `lem:six-kernel` contradiction using `lem:cap` on the squared eigenvalues
of `revA (orbit V u)` (obtained via `IsHermitian.eigenvalues`). -/
theorem lem_six_target_from_eig {V : Frame} {u : Spec} (hw : Joint.Witness V u)
    (hM : u 8 < 0.603)
    (htarget : let t := squareSum u; let r : ℝ := 100 / 169
      r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re)
    {μ p : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hp_le : p ≤ 1)
    (hμ_eig_bound : let hrev := (ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)).1
      ∀ i : Fin 3 × Fin 3,
        |((show (revA (orbit V u)).IsHermitian from by
          rw [← transpose_transpose (revA (orbit V u)), ← ptB_eq_revA_transpose]
          exact hrev.transpose).eigenvalues i)| ≤ μ)
    (hproj : 10 / 13 < μ → 0.82 ≤ p)
    (hprod : zProduct μ p ≤ u 8) :
    False := by
  have hrev_h : (revA (orbit V u)).IsHermitian := by
    have hpt := (ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)).1
    have he : revA (orbit V u) = (ptB (orbit V u))ᵀ := by
      rw [ptB_eq_revA_transpose, transpose_transpose]
    rw [he]
    ext a b; simpa [conjTranspose_apply, transpose_apply] using hpt.apply b a
  let d : Fin 3 × Fin 3 → ℝ := hrev_h.eigenvalues
  let e : Fin 3 × Fin 3 → ℝ := fun i => d i ^ 2
  have he0 (i : Fin 3 × Fin 3) : 0 ≤ e i := sq_nonneg _
  have heμ (i : Fin 3 × Fin 3) : e i ≤ μ ^ 2 := by
    have := hμ_eig_bound i
    dsimp only [e]
    rw [← sq_abs (d i)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hU1 := hrev_h.eigenvectorUnitary.property.1
  have hU2 : (hrev_h.eigenvectorUnitary : Big) * (hrev_h.eigenvectorUnitary : Big)ᴴ = 1 :=
    hrev_h.eigenvectorUnitary.property.2
  have hdiag : (hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
      (hrev_h.eigenvectorUnitary : Big) = diagonal (fun i => (d i : ℂ)) := by
    have hraw := hrev_h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  have hsum_e : ∑ i, e i = squareSum u := by
    have htr2_revA : tr2 (revA (orbit V u)) = tr2 (orbit V u) := by
      simp only [tr2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, revA, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ j : T, ∑ i : T, ∑ k : T, ∑ l : T,
            orbit V u (k, j) (i, l) * orbit V u (i, l) (k, j)
          = ∑ j : T, ∑ k : T, ∑ i : T, ∑ l : T,
              orbit V u (k, j) (i, l) * orbit V u (i, l) (k, j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : T, ∑ j : T, ∑ i : T, ∑ l : T,
              orbit V u (k, j) (i, l) * orbit V u (i, l) (k, j) :=
            Finset.sum_comm
    have htr2_eq : (tr2 (revA (orbit V u))).re = squareSum u := by
      rw [htr2_revA, orbit_tr2 hw.1]
    have hsq : (hrev_h.eigenvectorUnitary : Big)ᴴ *
        (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
        diagonal (fun i => ((e i : ℝ) : ℂ)) := by
      have hx : (hrev_h.eigenvectorUnitary : Big)ᴴ *
          (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
          (hrev_h.eigenvectorUnitary : Big)) *
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
          (hrev_h.eigenvectorUnitary : Big)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hrev_h.eigenvectorUnitary : Big), hU2, Matrix.one_mul]
      rw [hx, hdiag, diagonal_mul_diagonal]
      ext i j; simp only [diagonal_apply, e]; split_ifs <;> push_cast <;> ring
    have h := congrArg (fun M : Big => M.trace.re) hsq
    rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at h
    simp only [Complex.ofReal_re] at h
    rw [← htr2_eq]
    exact h.symm
  have hsq_e : ∑ i, e i ^ 2 = (tr4 (revA (orbit V u))).re := by
    have h4 : (hrev_h.eigenvectorUnitary : Big)ᴴ *
        (revA (orbit V u) * revA (orbit V u) * revA (orbit V u) * revA (orbit V u)) *
        (hrev_h.eigenvectorUnitary : Big) =
        diagonal (fun i => ((e i ^ 2 : ℝ) : ℂ)) := by
      have hx : (hrev_h.eigenvectorUnitary : Big)ᴴ *
          (revA (orbit V u) * revA (orbit V u) * revA (orbit V u) * revA (orbit V u)) *
          (hrev_h.eigenvectorUnitary : Big) =
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) *
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) *
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) *
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hrev_h.eigenvectorUnitary : Big), hU2, Matrix.one_mul,
          ← Matrix.mul_assoc (hrev_h.eigenvectorUnitary : Big), hU2, Matrix.one_mul,
          ← Matrix.mul_assoc (hrev_h.eigenvectorUnitary : Big), hU2, Matrix.one_mul]
      rw [hx, hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j; simp only [diagonal_apply, e]; split_ifs <;> push_cast <;> ring
    have h := congrArg (fun M : Big => M.trace.re) h4
    rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at h
    simp only [Complex.ofReal_re] at h
    exact h.symm
  have ht_hi : squareSum u ≤ 1 := by
    have hp := (purity_bounds (orbit_positive hw.2.2.2)
      (by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one])).2
    rwa [orbit_tr2 hw.1] at hp
  have hμ_gt : 10 / 13 < μ := by
    by_contra hle; push Not at hle
    have hcap := lem_cap he0 (fun i => (heμ i).trans (by nlinarith : μ ^ 2 ≤ (10 / 13 : ℝ) ^ 2))
      (by linarith)
    rw [hsum_e, hsq_e] at hcap
    norm_num at hcap htarget
    linarith
  have hp_ge : 0.82 ≤ p := hproj hμ_gt
  have hh_le : hParam p ≤ 0.385 := by
    unfold hParam
    apply max_le (by norm_num)
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hfrac : hParam p / (1 - hParam p) ≤ 0.627 := by
    have h1 : 0 < 1 - hParam p := sub_pos.mpr (hParam_lt_one p)
    rw [div_le_iff₀ h1]; linarith
  have hz_gt : 0.603 < zProduct μ p := by
    unfold zProduct
    have h1 : 0 ≤ 1 - μ := by linarith
    have h2 : 0 ≤ 1 - p := by linarith
    have hdiv_eq : (1 - μ) * (1 - p) * hParam p / (1 - hParam p) =
        (1 - μ) * (1 - p) * (hParam p / (1 - hParam p)) := by ring
    have h4 : (1 - μ) * (1 - p) * (hParam p / (1 - hParam p)) ≤ (1 - μ) * (1 - p) * 0.627 :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg h1 h2)
    have h5 : (1 - μ) * (1 - p) * 0.627 ≤ (1 - μ) * (1 - 0.82) * 0.627 := by nlinarith
    have h6 : μ * 0.82 ≤ μ * p := mul_le_mul_of_nonneg_left hp_ge hμ_pos.le
    rw [hdiv_eq]
    linarith
  linarith

/-! ### Connecting `lem:six-check` + `witness_fourth_bound1` to `eq:six-target` (`thm:first`) -/

/-- Endpoint concavity inequality of `thm:first`:
`7t/4 - 1.195 < t²/9 - 2(1-t)² + 2r(t-r)` on `[0.74, 1]` for `r = 100/169`. -/
theorem six_common_scalar {t : ℝ} (hlo : 0.74 ≤ t) (hhi : t ≤ 1) :
    let r : ℝ := 100 / 169
    7 * t / 4 - 1.195 < t ^ 2 / 9 - 2 * (1 - t) ^ 2 + 2 * r * (t - r) := by
  dsimp only
  -- Quadratic with negative leading coeff `-17/9`: concave, check at `0.74` and `1`!
  have h1 : 7 * (0.74 : ℝ) / 4 - 1.195 <
      0.74 ^ 2 / 9 - 2 * (1 - 0.74) ^ 2 + 2 * (100 / 169) * (0.74 - 100 / 169) := by norm_num
  have h2 : 7 * (1 : ℝ) / 4 - 1.195 <
      1 ^ 2 / 9 - 2 * (1 - 1) ^ 2 + 2 * (100 / 169) * (1 - 100 / 169) := by norm_num
  let θ := (t - 0.74) / (1 - 0.74)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by norm_num)
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
    linarith
  have ht_eq : t = (1 - θ) * 0.74 + θ * 1 := by dsimp only [θ]; ring
  nlinarith [sq_nonneg (t - 0.74), sq_nonneg (1 - t), mul_nonneg hθ0 hθ1]

/-- Glue ready for Round-3's `FirstSix.lean`: consumes `lem:six-check`'s output
`t > 0.74 ∧ 7*t/4 - Q > 1.195` and produces `eq:six-target` (`Q' > r² + (t - r)²`)
using `Qutrit.Fourth.witness_fourth_bound1` (with `k = 0, z = 0`, zero extra assumptions!). -/
theorem six_common_to_target {V : Frame} {u : Spec} (hw : Joint.Witness V u)
    (hcheck : 0.74 < squareSum u ∧ 1.195 < 7 * squareSum u / 4 - ∑ i, u i ^ 4) :
    let t := squareSum u
    let r : ℝ := 100 / 169
    r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re := by
  dsimp only
  have ht1 : (orbit V u).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have hp : BlockPositive (orbit V u) := orbit_positive hw.2.2.2
  have ht_hi : squareSum u ≤ 1 := by
    have := (purity_bounds hp ht1).2; rwa [orbit_tr2 hw.1] at this
  -- Choose `a = b = e₀`, `z = 0`, `k = 0`? Wait: `⟨a⊗b|W|a⊗b⟩ ≥ 0` holds unconditionally since `BlockPositive W`!
  have hprod0 : ∃ a b : Wick.C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      (0 : ℝ) ≤ (star (ket a b) ⬝ᵥ (orbit V u *ᵥ ket a b)).re :=
    ⟨Pi.single 0 1, Pi.single 0 1, by simp [dotProduct, Pi.single_apply],
      by simp [dotProduct, Pi.single_apply], hp.2 _ _⟩
  have hk0 : (∃ v : Wick.C, star v ⬝ᵥ v = 1 ∧
      (0 : ℝ) ≤ (star v ⬝ᵥ (marginalA (orbit V (u * u)) *ᵥ v)).re) ∨
      (∃ v : Wick.C, star v ⬝ᵥ v = 1 ∧
      (0 : ℝ) ≤ (star v ⬝ᵥ (marginalB (orbit V (u * u)) *ᵥ v)).re) := by
    left
    refine ⟨Pi.single 0 1, by simp [dotProduct, Pi.single_apply], ?_⟩
    rw [← orbit_prod hw.1]
    have hK_psd : (marginalA (orbit V u * orbit V u)).PosSemidef := by
      have hW2 : (orbit V u * orbit V u).PosSemidef := by
        have h := posSemidef_conjTranspose_mul_self (orbit V u)
        rwa [hp.1.eq] at h
      have hA_eq : marginalA (orbit V u * orbit V u) =
          ∑ k : T, (orbit V u * orbit V u).submatrix (fun i => (i, k)) (fun j => (j, k)) := by
        ext i j; simp [marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, Matrix.sum_apply]
      rw [hA_eq]
      exact posSemidef_sum _ fun k _ => hW2.submatrix _
    have := hK_psd.dotProduct_mulVec_nonneg (Pi.single 0 1)
    exact (Complex.nonneg_iff.mp this).1
  have hb1 := witness_fourth_bound1 hw (k := 0) (z := 0) le_rfl hprod0 hk0
  dsimp only at hb1
  have hG0 : 0 ≤ G_fun 0 0 (squareSum u) := by
    unfold G_fun; dsimp only; split_ifs <;> positivity
  have hsc := six_common_scalar hcheck.1.le ht_hi
  dsimp only at hsc
  linarith [hcheck.2]

#print axioms lem_cap
#print axioms product_gives_K_lower
#print axioms conditional_leading_product
#print axioms lem_six_kernel_7
#print axioms lem_six_kernel_6
#print axioms lem_six_kernel_M
#print axioms lem_six_target_from_eig
#print axioms six_common_scalar
#print axioms six_common_to_target
end Qutrit.Six
