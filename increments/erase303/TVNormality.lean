import SharpLength
/-!
# Quantitative total-variation normality of the OEIS A303462 digit stream

Formalizes the first half of @Ho2ru's A303462 board note 2663323:
* `tv M h`: total variation distance between the empirical law `empLaw M h` of length-`h`
  blocks `D[y .. y + h - 1]` (`0 ≤ y < M`) and the uniform distribution on `Fin h → Fin 10`.
* Self-contained finite Gibbs inequality, log-sum inequality, Pinsker's inequality, and
  KL subadditivity over disjoint coordinate blocks.
* `sum_full_row_env_le`: the full-row envelope sum satisfies `∑ 10^(freeCount ρ) ≤ 284 * N`.
* `tv_bound`: for all `M ≥ 2` and `h ≥ 1`,
  `tv M h ≤ 800 * Real.sqrt (h / Real.logb 2 M)`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## Finite KL divergence, Gibbs, log-sum, Pinsker, and subadditivity -/

def klTerm (p q : ℝ) : ℝ := if p = 0 then 0 else p * Real.log (p / q)

def klDiv {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ x : α, klTerm (P x) (Q x)

def tvDist {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |P x - Q x|

theorem gibbs_ineq {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hsumP : ∑ x, P x = 1) (hsumQ : ∑ x, Q x = 1)
    (hsupp : ∀ x, 0 < P x → 0 < Q x) :
    0 ≤ klDiv P Q := by
  let S := Finset.univ.filter fun x : α => 0 < P x
  have hneg : -klDiv P Q ≤ 0 := by
    have heq : -klDiv P Q = ∑ x ∈ S, P x * Real.log (Q x / P x) := by
      unfold klDiv
      rw [← Finset.sum_neg_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 < P x)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x : α => ¬0 < P x), -klTerm (P x) (Q x) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hpx : P x = 0 := le_antisymm (le_of_not_gt (Finset.mem_filter.mp hx).2) (hP x)
        simp [klTerm, hpx]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro x hx
      have hpx : 0 < P x := (Finset.mem_filter.mp hx).2
      have hqx : 0 < Q x := hsupp x hpx
      simp only [klTerm, hpx.ne', ↓reduceIte, ← mul_neg, ← Real.log_inv, inv_div]
    rw [heq]
    have hle : ∑ x ∈ S, P x * Real.log (Q x / P x) ≤ ∑ x ∈ S, (Q x - P x) := by
      apply Finset.sum_le_sum; intro x hx
      have hpx : 0 < P x := (Finset.mem_filter.mp hx).2
      have hqx : 0 < Q x := hsupp x hpx
      have h1 := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
      calc
        P x * Real.log (Q x / P x) ≤ P x * (Q x / P x - 1) :=
          mul_le_mul_of_nonneg_left h1 hpx.le
        _ = Q x - P x := by field_simp
    have hSP : ∑ x ∈ S, P x = 1 := by
      rw [← hsumP, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 < P x)]
      have hz : ∑ x ∈ Finset.univ.filter (fun x : α => ¬0 < P x), P x = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (le_of_not_gt (Finset.mem_filter.mp hx).2) (hP x)
      rw [hz, add_zero]
    have hSQ : ∑ x ∈ S, Q x ≤ 1 := by
      rw [← hsumQ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hQ x)
    linarith [Finset.sum_sub_distrib (s := S) Q P]
  linarith

theorem log_sum_ineq {α : Type*} (S : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 < q x)
    (hPpos : 0 < ∑ x ∈ S, p x) :
    (∑ x ∈ S, p x) * Real.log ((∑ x ∈ S, p x) / (∑ x ∈ S, q x)) ≤
      ∑ x ∈ S, klTerm (p x) (q x) := by
  let P := ∑ x ∈ S, p x
  let Q := ∑ x ∈ S, q x
  have hQpos : 0 < Q := by
    by_contra! hle
    have hq0 := Finset.sum_nonneg (s := S) (fun x hx => (hq x hx).le)
    have hQ0 : Q = 0 := le_antisymm hle hq0
    have hSemp : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := lt_of_lt_of_le (hq x hx)
        (Finset.single_le_sum (fun y hy => (hq y hy).le) hx)
      linarith
    simp [hSemp] at hPpos
  have hg : 0 ≤ klDiv (fun x : ↥S => p x.val / P) (fun x : ↥S => q x.val / Q) := by
    apply gibbs_ineq
    · intro x; exact div_nonneg (hp x.val x.property) hPpos.le
    · intro x; exact div_nonneg (hq x.val x.property).le hQpos.le
    · rw [Finset.sum_coe_sort S (fun x => p x / P), ← Finset.sum_div, div_self hPpos.ne']
    · rw [Finset.sum_coe_sort S (fun x => q x / Q), ← Finset.sum_div, div_self hQpos.ne']
    · intro x _; exact div_pos (hq x.val x.property) hQpos
  have heq : P * klDiv (fun x : ↥S => p x.val / P) (fun x : ↥S => q x.val / Q) =
      (∑ x ∈ S, klTerm (p x) (q x)) - P * Real.log (P / Q) := by
    unfold klDiv
    rw [Finset.sum_coe_sort S (fun x => klTerm (p x / P) (q x / Q)), Finset.mul_sum]
    have hterm : ∀ x ∈ S, P * klTerm (p x / P) (q x / Q) =
        klTerm (p x) (q x) - p x * Real.log (P / Q) := by
      intro x hx
      by_cases hpx : p x = 0
      · simp [klTerm, hpx]
      · have hpxp : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hpx)
        have hqxp : 0 < q x := hq x hx
        have hd : p x / P ≠ 0 := (div_pos hpxp hPpos).ne'
        simp only [klTerm, hd, hpx, ↓reduceIte]
        have harg : (p x / P) / (q x / Q) = (p x / q x) / (P / Q) := by field_simp
        rw [harg, Real.log_div (div_pos hpxp hqxp).ne' (div_pos hPpos hQpos).ne']
        have hPne : P ≠ 0 := hPpos.ne'
        field_simp [hPne]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hnn : 0 ≤ P * klDiv (fun x : ↥S => p x.val / P) (fun x : ↥S => q x.val / Q) :=
    mul_nonneg hPpos.le hg
  linarith

private theorem binary_pinsker {p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1) :
    2 * (p - q) ^ 2 ≤ klTerm p q + klTerm (1 - p) (1 - q) := by
  by_cases hq1 : q = 1
  · have hp_eq : p = 1 := le_antisymm hp1 (hq1 ▸ hqp)
    subst hq1; subst hp_eq; simp [klTerm]
  have hq_lt1 : q < 1 := lt_of_le_of_ne (hqp.trans hp1) hq1
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    simp only [klTerm, one_ne_zero, sub_self, ↓reduceIte, one_mul, one_div, Real.log_inv, add_zero]
    -- Show `g(q) := -log q - 2 * (1 - q)^2 ≥ 0` on `(0, 1]`.
    let g : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
    have hderiv : ∀ x ∈ Set.Icc q 1, HasDerivAt g (-x⁻¹ + 4 * (1 - x)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hq0 hx.1
      have h1 := (Real.hasDerivAt_log hxpos.ne').neg
      have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ 2) (-4 * (1 - x)) x := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id' x).const_sub 1
        exact ((ha.pow 2).const_mul 2).congr_deriv (by norm_num; ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Icc q 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc q 1)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hq0 (interior_subset hx).1
        have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
        have : -x⁻¹ + 4 * (1 - x) = -(2 * x - 1) ^ 2 / x := by field_simp; ring
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hxpos.le
    have := hanti (Set.left_mem_Icc.mpr hq_lt1.le) (Set.right_mem_Icc.mpr hq_lt1.le) hq_lt1.le
    simp only [g, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, neg_zero] at this
    linarith
  have hp_lt1 : p < 1 := lt_of_le_of_ne hp1 hp_eq1
  have hp_pos : 0 < p := lt_of_lt_of_le hq0 hqp
  simp only [klTerm, hp_pos.ne', (sub_pos.mpr hp_lt1).ne', ↓reduceIte]
  let φ : ℝ → ℝ := fun x => x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) - 2 * (x - q) ^ 2
  let φ' : ℝ → ℝ := fun x => Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)
  have hd1 : ∀ x ∈ Set.Icc q p, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hq0 hx.1
    have h1xp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hp_lt1)
    have h1qp : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hA : HasDerivAt (fun x : ℝ => x * Real.log (x / q)) (Real.log (x / q) + 1) x := by
      have hl : HasDerivAt (fun x : ℝ => Real.log (x / q)) (x⁻¹) x := by
        have := ((hasDerivAt_id' x).div_const q).log (div_pos hxp hq0).ne'
        convert this using 1; field_simp
      exact ((hasDerivAt_id' x).mul hl).congr_deriv (by rw [one_mul, mul_inv_cancel₀ hxp.ne'])
    have hB : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - q)))
        (-Real.log ((1 - x) / (1 - q)) - 1) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id' x).const_sub 1
      have hl : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - q))) (-(1 - x)⁻¹) x := by
        have := (ha.div_const (1 - q)).log (div_pos h1xp h1qp).ne'
        convert this using 1; field_simp
      exact (ha.mul hl).congr_deriv (by rw [mul_neg, mul_inv_cancel₀ h1xp.ne']; ring)
    have hC : HasDerivAt (fun x : ℝ => 2 * (x - q) ^ 2) (4 * (x - q)) x := by
      have ha : HasDerivAt (fun x : ℝ => x - q) 1 x := (hasDerivAt_id' x).sub_const q
      exact ((ha.pow 2).const_mul 2).congr_deriv (by norm_num; ring)
    exact ((hA.add hB).sub hC).congr_deriv (by dsimp [φ']; ring)
  have hd2 : ∀ x ∈ Set.Icc q p, HasDerivAt φ' ((x * (1 - x))⁻¹ - 4) x := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hq0 hx.1
    have h1xp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hp_lt1)
    have h1qp : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hA : HasDerivAt (fun x : ℝ => Real.log (x / q)) (x⁻¹) x := by
      convert ((hasDerivAt_id' x).div_const q).log (div_pos hxp hq0).ne' using 1; field_simp
    have hB : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - q))) (-(1 - x)⁻¹) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id' x).const_sub 1
      convert (ha.div_const (1 - q)).log (div_pos h1xp h1qp).ne' using 1; field_simp
    have hC : HasDerivAt (fun x : ℝ => 4 * (x - q)) 4 x := by
      exact (((hasDerivAt_id' x).sub_const q).const_mul 4).congr_deriv (by ring)
    exact ((hA.sub hB).sub hC).congr_deriv (by field_simp [hxp.ne', h1xp.ne']; ring)
  have hmono' : MonotoneOn φ' (Set.Icc q p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
    · exact fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hxp : 0 < x := lt_of_lt_of_le hq0 (interior_subset hx).1
      have h1xp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt (interior_subset hx).2 hp_lt1)
      have hprod : 0 < x * (1 - x) := mul_pos hxp h1xp
      have hle : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
      have h1 : (4 : ℝ) ≤ (x * (1 - x))⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hprod]
        linarith
      linarith
  have hmono : MonotoneOn φ (Set.Icc q p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
    · exact fun x hx => (hd1 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h1 := hmono' (Set.left_mem_Icc.mpr hqp) (interior_subset hx) (interior_subset hx).1
      have hφ'q : φ' q = 0 := by
        simp [φ', div_self hq0.ne', div_self (sub_pos.mpr hq_lt1).ne']
      linarith
  have hfinal := hmono (Set.left_mem_Icc.mpr hqp) (Set.right_mem_Icc.mpr hqp) hqp
  have hφq : φ q = 0 := by
    simp [φ, div_self hq0.ne', div_self (sub_pos.mpr hq_lt1).ne']
  dsimp [φ] at hfinal
  linarith

theorem pinsker_ineq {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 < Q x)
    (hsumP : ∑ x, P x = 1) (hsumQ : ∑ x, Q x = 1) :
    tvDist P Q ≤ Real.sqrt (klDiv P Q / 2) := by
  let A := Finset.univ.filter fun x : α => Q x ≤ P x
  let p := ∑ x ∈ A, P x
  let q := ∑ x ∈ A, Q x
  have htv_eq : tvDist P Q = p - q := by
    unfold tvDist
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => Q x ≤ P x)]
    have hA : ∑ x ∈ A, |P x - Q x| = p - q := by
      calc
        ∑ x ∈ A, |P x - Q x| = ∑ x ∈ A, (P x - Q x) :=
          Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
        _ = p - q := Finset.sum_sub_distrib _ _
    have hAc : ∑ x ∈ Aᶜ, |P x - Q x| = (1 - q) - (1 - p) := by
      have hp_c : ∑ x ∈ Aᶜ, P x = 1 - p := by
        have := Finset.sum_add_sum_compl A P; linarith
      have hq_c : ∑ x ∈ Aᶜ, Q x = 1 - q := by
        have := Finset.sum_add_sum_compl A Q; linarith
      calc
        ∑ x ∈ Aᶜ, |P x - Q x| = ∑ x ∈ Aᶜ, (Q x - P x) :=
          Finset.sum_congr rfl fun x hx => by
            have hn : P x < Q x := lt_of_not_ge (by simpa [A] using hx)
            rw [abs_of_neg (sub_neg.mpr hn)]; ring
        _ = ∑ x ∈ Aᶜ, Q x - ∑ x ∈ Aᶜ, P x := Finset.sum_sub_distrib _ _
        _ = (1 - q) - (1 - p) := by rw [hq_c, hp_c]
    have heq_compl : Finset.univ.filter (fun x : α => ¬Q x ≤ P x) = Aᶜ := by
      ext x; simp [A]
    rw [heq_compl, hA, hAc]; ring
  rw [htv_eq]
  have hqp : q ≤ p := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
  have hp1 : p ≤ 1 := by
    rw [← hsumP]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hP x
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg fun x _ => hP x
  by_cases hAemp : A = ∅
  · have : p = 0 := by simp [p, hAemp]
    have : q = 0 := by simp [q, hAemp]
    rw [this, ‹p = 0›, sub_self]; exact Real.sqrt_nonneg _
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
  have hq0 : 0 < q := by
    obtain ⟨x, hx⟩ := hAne
    exact lt_of_lt_of_le (hQ x) (Finset.single_le_sum (fun y _ => (hQ y).le) hx)
  have hp_pos : 0 < p := lt_of_lt_of_le hq0 hqp
  have hlog1 : klTerm p q ≤ ∑ x ∈ A, klTerm (P x) (Q x) := by
    simpa [klTerm, hp_pos.ne'] using
      log_sum_ineq A P Q (fun x _ => hP x) (fun x _ => hQ x) hp_pos
  have hlog2 : klTerm (1 - p) (1 - q) ≤ ∑ x ∈ Aᶜ, klTerm (P x) (Q x) := by
    have hp_c : ∑ x ∈ Aᶜ, P x = 1 - p := by have := Finset.sum_add_sum_compl A P; linarith
    have hq_c : ∑ x ∈ Aᶜ, Q x = 1 - q := by have := Finset.sum_add_sum_compl A Q; linarith
    by_cases h1p : 1 - p = 0
    · simp only [klTerm, h1p, ↓reduceIte]
      apply Finset.sum_nonneg; intro x hx
      have hpx : P x = 0 := by
        have hsum0 : ∑ y ∈ Aᶜ, P y = 0 := by linarith
        exact le_antisymm
          (le_of_le_of_eq (Finset.single_le_sum (fun y _ => hP y) hx) hsum0) (hP x)
      simp only [hpx, ↓reduceIte, le_refl]
    · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (Ne.symm h1p)
      have := log_sum_ineq Aᶜ P Q (fun x _ => hP x) (fun x _ => hQ x) (by linarith)
      rw [hp_c, hq_c] at this
      simpa [klTerm, h1p] using this
  have hkl : klTerm p q + klTerm (1 - p) (1 - q) ≤ klDiv P Q := by
    unfold klDiv
    rw [← Finset.sum_add_sum_compl A (fun x => klTerm (P x) (Q x))]
    exact add_le_add hlog1 hlog2
  have hbin := binary_pinsker hq0 hqp hp1
  rw [Real.le_sqrt (sub_nonneg.mpr hqp) (div_nonneg (by linarith [hbin, hkl, sq_nonneg (p - q)]) (by norm_num))]
  linarith

/-! ## KL subadditivity over disjoint coordinate blocks -/

/-- Marginal distribution of `P` on a subset `T ⊆ Fin f`. -/
def marg {f : ℕ} (P : (Fin f → Fin 10) → ℝ) (T : Finset (Fin f)) (w : ↥T → Fin 10) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin f → Fin 10 => ∀ i : ↥T, g i.val = w i), P g

def unifLaw {α : Type*} [Fintype α] (_x : α) : ℝ := (1 : ℝ) / (Fintype.card α : ℝ)

theorem marg_nonneg {f : ℕ} {P : (Fin f → Fin 10) → ℝ} (hP : ∀ g, 0 ≤ P g)
    (T : Finset (Fin f)) (w : ↥T → Fin 10) : 0 ≤ marg P T w :=
  Finset.sum_nonneg fun g _ => hP g

theorem sum_marg {f : ℕ} (P : (Fin f → Fin 10) → ℝ) (T : Finset (Fin f)) :
    ∑ w : ↥T → Fin 10, marg P T w = ∑ g : Fin f → Fin 10, P g := by
  unfold marg
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun (g : Fin f → Fin 10) (i : ↥T) => g i.val)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext g; simp [funext_iff]

theorem sum_P_mul_log_marg {f : ℕ} (P : (Fin f → Fin 10) → ℝ) (T : Finset (Fin f)) :
    ∑ g : Fin f → Fin 10, (if P g = 0 then 0 else P g * Real.log (marg P T (fun i => g i.val))) =
    ∑ w : ↥T → Fin 10, (if marg P T w = 0 then 0 else marg P T w * Real.log (marg P T w)) := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun (g : Fin f → Fin 10) (i : ↥T) => g i.val)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro w _
  let fib := Finset.univ.filter (fun g : Fin f → Fin 10 => (fun i : ↥T => g i.val) = w)
  have hfib_eq : fib = Finset.univ.filter (fun g : Fin f → Fin 10 => ∀ i : ↥T, g i.val = w i) := by
    ext g; simp [fib, funext_iff]
  change (if marg P T w = 0 then 0 else marg P T w * Real.log (marg P T w)) =
    ∑ g ∈ fib, (if P g = 0 then 0 else P g * Real.log (marg P T (fun i => g i.val)))
  have hrhs : ∑ g ∈ fib, (if P g = 0 then 0 else P g * Real.log (marg P T (fun i => g i.val))) =
      (∑ g ∈ fib, P g) * Real.log (marg P T w) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g hg
    have hgw : (fun i : ↥T => g i.val) = w := (Finset.mem_filter.mp hg).2
    rw [hgw]
    split <;> simp_all
  rw [hrhs, hfib_eq]
  change (if marg P T w = 0 then 0 else marg P T w * Real.log (marg P T w)) =
    marg P T w * Real.log (marg P T w)
  split <;> simp_all

theorem klDiv_unif_eq {α : Type*} [Fintype α] [Nonempty α] (P : α → ℝ)
    (hsumP : ∑ x, P x = 1) :
    klDiv P unifLaw =
      (∑ x : α, if P x = 0 then 0 else P x * Real.log (P x)) +
      Real.log (Fintype.card α : ℝ) := by
  unfold klDiv unifLaw
  have hcpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hterm : ∀ x : α, klTerm (P x) (1 / (Fintype.card α : ℝ)) =
      (if P x = 0 then 0 else P x * Real.log (P x)) + P x * Real.log (Fintype.card α : ℝ) := by
    intro x
    by_cases hpx : P x = 0
    · simp [klTerm, hpx]
    · simp only [klTerm, hpx, ↓reduceIte]
      rw [show P x / (1 / (Fintype.card α : ℝ)) = P x * (Fintype.card α : ℝ) by field_simp,
        Real.log_mul hpx hcpos.ne']
      ring
  have hcongr : ∑ x : α, klTerm (P x) (1 / (Fintype.card α : ℝ)) =
      ∑ x : α, ((if P x = 0 then 0 else P x * Real.log (P x)) + P x * Real.log (Fintype.card α : ℝ)) :=
    Finset.sum_congr rfl fun x _ => by
      by_cases hpx : P x = 0
      · simp [klTerm, hpx]
      · simp only [klTerm, hpx, ↓reduceIte]
        rw [show P x / (1 / (Fintype.card α : ℝ)) = P x * (Fintype.card α : ℝ) by field_simp,
          Real.log_mul hpx hcpos.ne']
        ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, hsumP, one_mul]

/-- KL subadditivity for disjoint coordinate blocks against the uniform product measure. -/
theorem kl_subadditive {f : ℕ} {ι : Type*} (I : Finset ι) (blk : ι → Finset (Fin f))
    (hpw : (I : Set ι).PairwiseDisjoint blk)
    (P : (Fin f → Fin 10) → ℝ) (hP : ∀ g, 0 ≤ P g) (hsumP : ∑ g, P g = 1) :
    ∑ i ∈ I, klDiv (marg P (blk i)) unifLaw ≤ klDiv P unifLaw := by
  let used : Finset (Fin f) := I.biUnion blk
  let rem : Finset (Fin f) := Finset.univ \ used
  let Q (g : Fin f → Fin 10) : ℝ :=
    (∏ i ∈ I, marg P (blk i) (fun j => g j.val)) * marg P rem (fun j => g j.val)
  -- Equivalence splitting `Fin f → Fin 10` into disjoint blocks + remainder.
  let e : (Fin f → Fin 10) ≃
      ((i : ↥I) → (↥(blk i.val) → Fin 10)) × (↥rem → Fin 10) :=
    { toFun := fun g => (fun i j => g j.val, fun j => g j.val)
      invFun := fun p k =>
        if hk : ∃ i : ↥I, k ∈ blk i.val then
          p.1 (Classical.choose hk) ⟨k, Classical.choose_spec hk⟩
        else
          p.2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hu => by
            obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hu
            exact hk ⟨⟨i, hi⟩, hm⟩⟩⟩
      left_inv := fun g => by
        funext k; dsimp only; split <;> rfl
      right_inv := fun p => by
        apply Prod.ext
        · funext i j; dsimp only
          have hex : ∃ i' : ↥I, j.val ∈ blk i'.val := ⟨i, j.property⟩
          rw [dif_pos hex]
          have hsame : Classical.choose hex = i := by
            by_contra hne
            have hd := hpw (Classical.choose hex).property i.property (fun h => hne (Subtype.ext h))
            exact Finset.disjoint_left.mp hd (Classical.choose_spec hex) j.property
          have hsub : ∀ (ic : ↥I) (hm : j.val ∈ blk ic.val), ic = i → p.1 ic ⟨j.val, hm⟩ = p.1 i j := by
            rintro _ _ rfl; rfl
          exact hsub _ (Classical.choose_spec hex) hsame
        · funext j; dsimp only
          have hno : ¬∃ i : ↥I, j.val ∈ blk i.val := fun ⟨i, hm⟩ =>
            (Finset.mem_sdiff.mp j.property).2 (Finset.mem_biUnion.mpr ⟨i.val, i.property, hm⟩)
          rw [dif_neg hno] }
  have hsumQ : ∑ g : Fin f → Fin 10, Q g = 1 := by
    have hre : ∑ g : Fin f → Fin 10, Q g =
        ∑ p : ((i : ↥I) → (↥(blk i.val) → Fin 10)) × (↥rem → Fin 10),
          (∏ i : ↥I, marg P (blk i.val) (p.1 i)) * marg P rem p.2 := by
      refine Fintype.sum_equiv e _ _ fun g => ?_
      dsimp [Q, e]
      rw [← Finset.prod_attach I (fun i => marg P (blk i) (fun j => g j.val))]
    rw [hre, Fintype.sum_prod_type]
    have hrem_sum : ∑ w : ↥rem → Fin 10, marg P rem w = 1 := by rw [sum_marg, hsumP]
    simp_rw [← Finset.mul_sum, hrem_sum, mul_one]
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one; intro i _
    rw [sum_marg, hsumP]
  have hQ_nn : ∀ g, 0 ≤ Q g := fun g =>
    mul_nonneg (Finset.prod_nonneg fun i _ => marg_nonneg hP _ _) (marg_nonneg hP _ _)
  have hmarg_pos : ∀ (T : Finset (Fin f)) (g : Fin f → Fin 10), 0 < P g →
      0 < marg P T (fun j => g j.val) := fun T g hpg =>
    lt_of_lt_of_le hpg (Finset.single_le_sum (fun x _ => hP x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun _ => rfl⟩))
  have hsupp : ∀ g, 0 < P g → 0 < Q g := fun g hpg =>
    mul_pos (Finset.prod_pos fun i _ => hmarg_pos (blk i) g hpg) (hmarg_pos rem g hpg)
  have hgibbs := gibbs_ineq P Q hP hQ_nn hsumP hsumQ hsupp
  have hgibbs_rem : 0 ≤ klDiv (marg P rem) unifLaw := by
    apply gibbs_ineq
    · exact marg_nonneg hP rem
    · intro _; unfold unifLaw; positivity
    · rw [sum_marg, hsumP]
    · unfold unifLaw; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := ↥rem → Fin 10)).ne')
    · intro _ _; unfold unifLaw; positivity
  have hklPQ : klDiv P Q =
      (∑ g, if P g = 0 then 0 else P g * Real.log (P g)) -
      (∑ i ∈ I, ∑ w : ↥(blk i) → Fin 10,
        if marg P (blk i) w = 0 then 0 else marg P (blk i) w * Real.log (marg P (blk i) w)) -
      (∑ w : ↥rem → Fin 10,
        if marg P rem w = 0 then 0 else marg P rem w * Real.log (marg P rem w)) := by
    have hsplit : klDiv P Q =
        (∑ g, if P g = 0 then 0 else P g * Real.log (P g)) -
        (∑ i ∈ I, ∑ g, if P g = 0 then 0 else P g * Real.log (marg P (blk i) (fun j => g j.val))) -
        (∑ g, if P g = 0 then 0 else P g * Real.log (marg P rem (fun j => g j.val))) := by
      unfold klDiv
      rw [Finset.sum_comm (s := I), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro g _
      by_cases hpg : P g = 0
      · simp [klTerm, hpg]
      · have hpp : 0 < P g := lt_of_le_of_ne (hP g) (Ne.symm hpg)
        have hqp : 0 < Q g := hsupp g hpp
        have hlogQ : Real.log (Q g) =
            (∑ i ∈ I, Real.log (marg P (blk i) (fun j => g j.val))) +
            Real.log (marg P rem (fun j => g j.val)) := by
          dsimp [Q]
          rw [Real.log_mul (Finset.prod_pos fun i _ => hmarg_pos (blk i) g hpp).ne'
              (hmarg_pos rem g hpp).ne',
            Real.log_prod fun i _ => (hmarg_pos (blk i) g hpp).ne']
        simp only [klTerm, hpg, ↓reduceIte]
        rw [Real.log_div hpp.ne' hqp.ne', hlogQ, mul_sub, mul_add, Finset.mul_sum]
        ring
    rw [hsplit]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl; intro i _
      exact sum_P_mul_log_marg P (blk i)
    · exact sum_P_mul_log_marg P rem
  have hlog_card : ∀ T : Finset (Fin f),
      Real.log (Fintype.card (↥T → Fin 10) : ℝ) = (T.card : ℝ) * Real.log 10 := by
    intro T
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow]
  have hcard_sum : (∑ i ∈ I, ((blk i).card : ℝ)) + (rem.card : ℝ) = (f : ℝ) := by
    have hnat : (∑ i ∈ I, (blk i).card) + rem.card = f := by
      rw [← Finset.card_biUnion hpw]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      change rem.card + used.card = (Finset.univ : Finset (Fin f)).card at this
      rw [Finset.card_univ, Fintype.card_fin] at this
      change used.card + rem.card = f
      omega
    exact_mod_cast hnat
  have hsum_lhs : ∑ i ∈ I, klDiv (marg P (blk i)) unifLaw =
      (∑ i ∈ I, ∑ w : ↥(blk i) → Fin 10,
        if marg P (blk i) w = 0 then 0 else marg P (blk i) w * Real.log (marg P (blk i) w)) +
      (∑ i ∈ I, ((blk i).card : ℝ)) * Real.log 10 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [klDiv_unif_eq _ (by rw [sum_marg, hsumP]), hlog_card]
  have hrem_eq : klDiv (marg P rem) unifLaw =
      (∑ w : ↥rem → Fin 10,
        if marg P rem w = 0 then 0 else marg P rem w * Real.log (marg P rem w)) +
      (rem.card : ℝ) * Real.log 10 := by
    rw [klDiv_unif_eq _ (by rw [sum_marg, hsumP]), hlog_card]
  have hP_eq : klDiv P unifLaw =
      (∑ g, if P g = 0 then 0 else P g * Real.log (P g)) + (f : ℝ) * Real.log 10 := by
    rw [klDiv_unif_eq P hsumP]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hcard_mul : (∑ i ∈ I, ((blk i).card : ℝ)) * Real.log 10 + (rem.card : ℝ) * Real.log 10 =
      (f : ℝ) * Real.log 10 := by rw [← add_mul, hcard_sum]
  linarith [hgibbs, hgibbs_rem, hklPQ, hsum_lhs, hrem_eq, hP_eq, hcard_mul]

/-! ## Empirical block law and full-row envelope bound -/

/-- Empirical law of `h`-digit blocks starting at `0 ≤ y < M`. -/
def empLaw (M h : ℕ) (u : Fin h → Fin 10) : ℝ :=
  (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) / (M : ℝ)

/-- Total variation distance from uniform of `empLaw M h`. -/
def tv (M h : ℕ) : ℝ := tvDist (empLaw M h) unifLaw

theorem empLaw_nonneg (M h : ℕ) (u : Fin h → Fin 10) : 0 ≤ empLaw M h u := by
  unfold empLaw; positivity

theorem sum_empLaw {M : ℕ} (hM : 0 < M) (h : ℕ) : ∑ u : Fin h → Fin 10, empLaw M h u = 1 := by
  unfold empLaw
  rw [← Finset.sum_div]
  have htot : ∑ u : Fin h → Fin 10,
      ((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card = M := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := Finset.range M) (t := (Finset.univ : Finset (Fin h → Fin 10)))
      (f := fun y (j : Fin h) => ⟨D (y + j.val), bounded _⟩)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_range] at this
    conv_rhs => rw [this]
    apply Finset.sum_congr rfl; intro u _
    congr 1; ext y; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
  rw [show (∑ u : Fin h → Fin 10,
      (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ)) =
      (M : ℝ) by exact_mod_cast htot, div_self (by exact_mod_cast hM.ne')]

theorem tv_le_one {M : ℕ} (hM : 0 < M) (h : ℕ) : tv M h ≤ 1 := by
  unfold tv tvDist
  have hsum : ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| ≤
      ∑ u : Fin h → Fin 10, (empLaw M h u + unifLaw u) :=
    Finset.sum_le_sum fun u _ => by
      have ha := empLaw_nonneg M h u
      have hb : 0 ≤ unifLaw u := by unfold unifLaw; positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
  rw [Finset.sum_add_distrib, sum_empLaw hM h,
    show ∑ u : Fin h → Fin 10, unifLaw u = 1 by
      unfold unifLaw; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Fin h → Fin 10)).ne')] at hsum
  linarith

theorem tv_zero_right {M : ℕ} (hM : 0 < M) : tv M 0 = 0 := by
  unfold tv tvDist
  have heq : ∀ u : Fin 0 → Fin 10, empLaw M 0 u = unifLaw u := by
    intro u; unfold empLaw unifLaw
    have hcard : Fintype.card (Fin 0 → Fin 10) = 1 := by simp
    rw [hcard]
    have hf : (Finset.range M).filter (fun y => ∀ j : Fin 0, D (y + j.val) = (u j).val) =
        Finset.range M := by ext y; simp
    rw [hf, Finset.card_range, Nat.cast_one, div_one, div_self (by exact_mod_cast hM.ne')]
  simp [heq]

/-- Full-row signature `(length, startParity, forcedDigits)` of a term `p`. -/
def fullRowOf (p : ℕ) : ShortSig :=
  ((W p).length, ⟨cut p % 2, Nat.mod_lt _ (by decide)⟩,
    (List.range (W p).length).map fun j => if (cut p + j) % 2 = 0 then (W p).getD j 0 else 0)

def fullFreeCount (ρ : ShortSig) : ℕ := (ρ.1 + ρ.2.1.val) / 2

def rowTerms (N : ℕ) (ρ : ShortSig) : Finset ℕ :=
  (Finset.range N).filter fun p => fullRowOf p = ρ

/-- Envelope bound for full rows: `∑_{ρ ∈ fullRows N} 10^(fullFreeCount ρ) ≤ 284 * N`. -/
theorem sum_full_row_env_le (N : ℕ) :
    ∑ ρ ∈ (Finset.range N).image fullRowOf, 10 ^ fullFreeCount ρ ≤ 284 * N := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  let rows := (Finset.range N).image fullRowOf
  let r1 := rows.filter fun ρ => ρ.1 ≤ 2 ∨ (ρ.1 = 3 ∧ ρ.2.1 = 0)
  let r2 := rows.filter fun ρ => 4 ≤ ρ.1 ∨ (ρ.1 = 3 ∧ ρ.2.1 = 1)
  have hsplit : ∑ ρ ∈ rows, 10 ^ fullFreeCount ρ =
      ∑ ρ ∈ r1, 10 ^ fullFreeCount ρ + ∑ ρ ∈ r2, 10 ^ fullFreeCount ρ := by
    have := Finset.sum_filter_add_sum_filter_not rows
      (fun ρ => ρ.1 ≤ 2 ∨ (ρ.1 = 3 ∧ ρ.2.1 = 0)) (fun ρ => 10 ^ fullFreeCount ρ)
    have heq : rows.filter (fun ρ => ¬(ρ.1 ≤ 2 ∨ (ρ.1 = 3 ∧ ρ.2.1 = 0))) = r2 := by
      ext ρ; simp only [r2, Finset.mem_filter, and_congr_right_iff]; intro _
      have := ρ.2.1.isLt
      constructor
      · intro h
        by_cases h4 : 4 ≤ ρ.1
        · exact .inl h4
        · refine .inr ⟨by omega, Fin.ext ?_⟩
          by_contra h0
          exact h (.inr ⟨by omega, Fin.ext (by omega)⟩)
      · intro h
        rcases h with h4 | ⟨h3, h1⟩
        · omega
        · intro hor
          rcases hor with h2 | ⟨_, h0⟩
          · omega
          · rw [h0] at h1; exact absurd h1 (by decide)
    rw [heq] at this; exact this.symm
  -- Small rows: each has `fullFreeCount ρ ≤ 1`, and there are at most `N` rows total.
  have hr1_bd' : ∑ ρ ∈ r1, 10 ^ fullFreeCount ρ ≤ 20 * N := by
    have hr1_card : r1.card ≤ N := by
      calc
        r1.card ≤ rows.card := Finset.card_filter_le _ _
        _ ≤ (Finset.range N).card := Finset.card_image_le
        _ = N := by simp
    calc
      ∑ ρ ∈ r1, 10 ^ fullFreeCount ρ
        ≤ ∑ _ρ ∈ r1, 10 := Finset.sum_le_sum fun ρ hρ => by
          have hle := (Finset.mem_filter.mp hρ).2
          have hpar_lt : ρ.2.1.val < 2 := ρ.2.1.isLt
          have hfc : fullFreeCount ρ ≤ 1 := by
            unfold fullFreeCount
            rcases hle with h2 | ⟨h3, h0⟩
            · omega
            · rw [h0]; simp; omega
          simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hfc
      _ = r1.card * 10 := by simp
      _ ≤ 20 * N := by omega
  -- Large rows (`4 ≤ ρ.1` or `ρ.1 = 3 ∧ par = 1`): group by shortened signature `s`.
  let shorten (ρ : ShortSig) : ShortSig :=
    let r' := ρ.1 - 1 - (ρ.2.1.val + ρ.1) % 2
    (r', ρ.2.1, ρ.2.2.take r')
  have hsh_eq {p : ℕ} (hp : 2 ≤ (W p).length) : shorten (fullRowOf p) = sigOf p := by
    unfold shorten fullRowOf sigOf keepLen cutBack
    dsimp only
    have hle : (W p).length - 1 - (cut p % 2 + (W p).length) % 2 =
        (W p).length - (1 + (cut p + (W p).length) % 2) := by omega
    refine Prod.ext hle (Prod.ext rfl ?_)
    rw [hle, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  let sigs := ((Finset.range N).filter fun p =>
    4 ≤ (W p).length ∨ ((W p).length = 3 ∧ cut p % 2 = 1)).image sigOf
  have hr2_bd : ∑ ρ ∈ r2, 10 ^ fullFreeCount ρ ≤ 264 * N := by
    have hcov : ∑ ρ ∈ r2, 10 ^ fullFreeCount ρ ≤
        ∑ s ∈ sigs, ∑ ρ ∈ r2.filter (fun ρ => shorten ρ = s), 10 ^ fullFreeCount ρ := by
      have hmap : ∀ ρ ∈ r2, shorten ρ ∈ sigs := by
        intro ρ hρ
        obtain ⟨p, hpN, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hρ).1
        have hpcond := (Finset.mem_filter.mp hρ).2
        have hcond : 4 ≤ (W p).length ∨ ((W p).length = 3 ∧ cut p % 2 = 1) := by
          rcases hpcond with h4 | ⟨h3, h1⟩
          · exact .inl (by simpa [fullRowOf] using h4)
          · exact .inr ⟨by simpa [fullRowOf] using h3, by simpa [fullRowOf] using congrArg Fin.val h1⟩
        rw [hsh_eq (by rcases hcond with h | ⟨h, _⟩ <;> omega)]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpN, hcond⟩, rfl⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfib : ∀ s ∈ sigs,
        ∑ ρ ∈ r2.filter (fun ρ => shorten ρ = s), 10 ^ fullFreeCount ρ ≤
        132 * (chargedOf N s).card := by
      intro s hs
      obtain ⟨p₀, hp₀f, hp₀eq⟩ := Finset.mem_image.mp hs
      have hp₀N : p₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp hp₀f).1
      have hp₀len : 4 ≤ (W p₀).length ∨ ((W p₀).length = 3 ∧ cut p₀ % 2 = 1) :=
        (Finset.mem_filter.mp hp₀f).2
      have hodd : (s.2.1.val + s.1) % 2 = 1 := by
        rw [← hp₀eq]; exact sigOf_free_odd_of_ge2 (by rcases hp₀len with h | ⟨h, _⟩ <;> omega)
      have hf'_pos : 1 ≤ (s.1 + s.2.1.val) / 2 := by
        rw [← hp₀eq]; change 1 ≤ (keepLen p₀ + cut p₀ % 2) / 2; unfold keepLen cutBack
        rcases hp₀len with h | ⟨h1, h2⟩ <;> omega
      have hch : 9 * 10 ^ ((s.1 + s.2.1.val) / 2 - 1) ≤ (chargedOf N s).card := by
        rw [← hp₀eq]; exact sig_card_ge hp₀N hp₀len
      let F := r2.filter fun ρ => shorten ρ = s
      have hF_card : F.card ≤ 11 := by
        have hcard : F.card ≤ (Finset.univ : Finset (Option (Fin 10))).card := by
          apply Finset.card_le_card_of_injOn (fun ρ =>
            if ρ.1 = s.1 + 1 then none
            else some ⟨ρ.2.2.getD (s.1 + 1) 0 % 10, Nat.mod_lt _ (by decide)⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro ρ₁ h1 ρ₂ h2 heq
            have h1f := Finset.mem_filter.mp h1; have h2f := Finset.mem_filter.mp h2
            obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1f.1).1
            obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2f.1).1
            have hlen1_ge : 2 ≤ (W p₁).length := by
              have := (Finset.mem_filter.mp h1f.1).2; rw [← hp₁] at this
              rcases this with h | ⟨h, _⟩ <;> dsimp only [fullRowOf] at h <;> omega
            have hlen2_ge : 2 ≤ (W p₂).length := by
              have := (Finset.mem_filter.mp h2f.1).2; rw [← hp₂] at this
              rcases this with h | ⟨h, _⟩ <;> dsimp only [fullRowOf] at h <;> omega
            have hsh1 : sigOf p₁ = s := by rw [← hsh_eq hlen1_ge, hp₁, h1f.2]
            have hsh2 : sigOf p₂ = s := by rw [← hsh_eq hlen2_ge, hp₂, h2f.2]
            have hkl1 : keepLen p₁ = s.1 := congrArg Prod.fst hsh1
            have hkl2 : keepLen p₂ = s.1 := congrArg Prod.fst hsh2
            have hl1_opts : ρ₁.1 = s.1 + 1 ∨ ρ₁.1 = s.1 + 2 := by
              rw [← hp₁]; dsimp [fullRowOf]; unfold keepLen cutBack at hkl1; omega
            have hl2_opts : ρ₂.1 = s.1 + 1 ∨ ρ₂.1 = s.1 + 2 := by
              rw [← hp₂]; dsimp [fullRowOf]; unfold keepLen cutBack at hkl2; omega
            have hpar1 : ρ₁.2.1 = s.2.1 := congrArg (fun z => z.2.1) h1f.2
            have hpar2 : ρ₂.2.1 = s.2.1 := congrArg (fun z => z.2.1) h2f.2
            have htake1 : ρ₁.2.2.take s.1 = s.2.2 := by
              have := congrArg (fun z : ShortSig => z.2.2) h1f.2
              have hr1 : ρ₁.1 - 1 - (ρ₁.2.1.val + ρ₁.1) % 2 = s.1 := congrArg Prod.fst h1f.2
              dsimp [shorten] at this; rwa [hr1] at this
            have htake2 : ρ₂.2.2.take s.1 = s.2.2 := by
              have := congrArg (fun z : ShortSig => z.2.2) h2f.2
              have hr2 : ρ₂.1 - 1 - (ρ₂.2.1.val + ρ₂.1) % 2 = s.1 := congrArg Prod.fst h2f.2
              dsimp [shorten] at this; rwa [hr2] at this
            have hlen_eq : ρ₁.1 = ρ₂.1 := by
              rcases hl1_opts with a | a <;> rcases hl2_opts with b | b <;>
                simp_all
            have hlt_list1 : ρ₁.2.2.length = ρ₁.1 := by rw [← hp₁]; simp [fullRowOf]
            have hlt_list2 : ρ₂.2.2.length = ρ₂.1 := by rw [← hp₂]; simp [fullRowOf]
            refine Prod.ext hlen_eq (Prod.ext (hpar1.trans hpar2.symm) ?_)
            apply List.ext_getElem (by omega)
            intro j hj1 hj2
            rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
            by_cases hjs : j < s.1
            · have e1 : ρ₁.2.2.getD j 0 = (ρ₁.2.2.take s.1).getD j 0 := by
                rw [List.getD_eq_getElem _ _ hj1,
                  List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
              have e2 : ρ₂.2.2.getD j 0 = (ρ₂.2.2.take s.1).getD j 0 := by
                rw [List.getD_eq_getElem _ _ hj2,
                  List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
              rw [e1, e2, htake1, htake2]
            · by_cases hj_s : j = s.1
              · subst hj_s
                have hfree1 : (cut p₁ + s.1) % 2 ≠ 0 := by
                  unfold keepLen cutBack at hkl1; omega
                have hfree2 : (cut p₂ + s.1) % 2 ≠ 0 := by
                  unfold keepLen cutBack at hkl2; omega
                rw [← hp₁, ← hp₂]; dsimp [fullRowOf]
                rw [List.getD_eq_getElem _ _ (by rw [← hp₁] at hj1; simp [fullRowOf] at hj1; simp; omega),
                  List.getD_eq_getElem _ _ (by rw [← hp₂] at hj2; simp [fullRowOf] at hj2; simp; omega),
                  List.getElem_map, List.getElem_range, if_neg hfree1,
                  List.getElem_map, List.getElem_range, if_neg hfree2]
              · have hj_last : j = s.1 + 1 := by omega
                have hl1_2 : ρ₁.1 ≠ s.1 + 1 := by omega
                have hl2_2 : ρ₂.1 ≠ s.1 + 1 := by omega
                dsimp only at heq
                rw [if_neg hl1_2, if_neg hl2_2] at heq
                have hmod : ρ₁.2.2.getD (s.1 + 1) 0 % 10 = ρ₂.2.2.getD (s.1 + 1) 0 % 10 :=
                  congrArg Fin.val (Option.some.inj heq)
                have hbd1 : ρ₁.2.2.getD (s.1 + 1) 0 < 10 := by
                  rw [← hp₁]; dsimp [fullRowOf]
                  rw [List.getD_eq_getElem _ _ (by rw [← hp₁] at hj1; simpa [fullRowOf, hj_last] using hj1),
                    List.getElem_map, List.getElem_range]
                  by_cases hc : (cut p₁ + (s.1 + 1)) % 2 = 0
                  · rw [if_pos hc]; exact word_bound _ _
                  · rw [if_neg hc]; decide
                have hbd2 : ρ₂.2.2.getD (s.1 + 1) 0 < 10 := by
                  rw [← hp₂]; dsimp [fullRowOf]
                  rw [List.getD_eq_getElem _ _ (by rw [← hp₂] at hj2; simpa [fullRowOf, hj_last] using hj2),
                    List.getElem_map, List.getElem_range]
                  by_cases hc : (cut p₂ + (s.1 + 1)) % 2 = 0
                  · rw [if_pos hc]; exact word_bound _ _
                  · rw [if_neg hc]; decide
                rw [hj_last, ← Nat.mod_eq_of_lt hbd1, ← Nat.mod_eq_of_lt hbd2, hmod]
        simp at hcard; exact hcard
      have hterm : ∀ ρ ∈ F, 10 ^ fullFreeCount ρ = 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := by
        intro ρ hρ
        have hm := Finset.mem_filter.mp hρ
        have hlen2 := (Finset.mem_filter.mp hm.1).2
        have hs1 : ρ.1 - 1 - (ρ.2.1.val + ρ.1) % 2 = s.1 := congrArg Prod.fst hm.2
        have hpar : ρ.2.1 = s.2.1 := congrArg (fun z => z.2.1) hm.2
        congr 1; unfold fullFreeCount; rw [hpar]; omega
      calc
        ∑ ρ ∈ F, 10 ^ fullFreeCount ρ
          = ∑ _ρ ∈ F, 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := Finset.sum_congr rfl hterm
        _ = F.card * 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := by simp
        _ ≤ 11 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := Nat.mul_le_mul_right _ hF_card
        _ = 1100 * 10 ^ ((s.1 + s.2.1.val) / 2 - 1) := by
            rw [show (s.1 + s.2.1.val) / 2 + 1 = ((s.1 + s.2.1.val) / 2 - 1) + 2 by omega, pow_add]; ring
        _ ≤ 132 * (9 * 10 ^ ((s.1 + s.2.1.val) / 2 - 1)) := by omega
        _ ≤ 132 * (chargedOf N s).card := Nat.mul_le_mul_left 132 hch
    have hsum_ch : ∑ s ∈ sigs, (chargedOf N s).card ≤ 2 * N := by
      rw [← Finset.sum_filter_add_sum_filter_not sigs (fun s => s.2.1 = 0)]
      have hpart (par : Fin 2) :
          ∑ s ∈ sigs.filter (fun s => s.2.1 = par), (chargedOf N s).card ≤ N := by
        have hpw : ((sigs.filter fun s => s.2.1 = par) : Set ShortSig).PairwiseDisjoint
            (chargedOf N) := by
          intro s₁ hs₁ s₂ hs₂ hne
          change Disjoint (chargedOf N s₁) (chargedOf N s₂)
          rw [Finset.disjoint_left]; intro i hi₁ hi₂
          have hm1 := Finset.mem_filter.mp hs₁; have hm2 := Finset.mem_filter.mp hs₂
          obtain ⟨p₁, hp₁f, hp₁e⟩ := Finset.mem_image.mp hm1.1
          obtain ⟨p₂, hp₂f, hp₂e⟩ := Finset.mem_image.mp hm2.1
          have hw1 := sigOf_wellformed (p := p₁) (by rcases (Finset.mem_filter.mp hp₁f).2 with h | ⟨h, _⟩ <;> omega)
          have hw2 := sigOf_wellformed (p := p₂) (by rcases (Finset.mem_filter.mp hp₂f).2 with h | ⟨h, _⟩ <;> omega)
          rw [hp₁e] at hw1; rw [hp₂e] at hw2
          have e1 := eq_sigAtPar_of_mem_charged hw1 hi₁
          have e2 := eq_sigAtPar_of_mem_charged hw2 hi₂
          rw [hm1.2] at e1; rw [hm2.2] at e2
          exact hne (e1.trans e2.symm)
        rw [← Finset.card_biUnion hpw]
        have hsub : (sigs.filter fun s => s.2.1 = par).biUnion (chargedOf N) ⊆ Finset.range N := by
          intro i hi
          obtain ⟨s, _, his⟩ := Finset.mem_biUnion.mp hi
          exact (Finset.mem_filter.mp his).1
        exact (Finset.card_le_card hsub).trans (by simp)
      have heq_not : sigs.filter (fun s => ¬s.2.1 = 0) = sigs.filter (fun s => s.2.1 = 1) := by
        ext s; simp only [Finset.mem_filter]; constructor
        · intro ⟨hs, hn⟩; exact ⟨hs, Fin.ext (by have := s.2.1.isLt; omega)⟩
        · intro ⟨hs, h1⟩; exact ⟨hs, by rw [h1]; decide⟩
      rw [heq_not]
      have := hpart 0; have := hpart 1; omega
    calc
      ∑ ρ ∈ r2, 10 ^ fullFreeCount ρ
        ≤ ∑ s ∈ sigs, 132 * (chargedOf N s).card := hcov.trans (Finset.sum_le_sum hfib)
      _ = 132 * ∑ s ∈ sigs, (chargedOf N s).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 264 * N := by omega
  change ∑ ρ ∈ rows, 10 ^ fullFreeCount ρ ≤ 284 * N
  omega

/-! ## Length-vs-count bound `N * log₂ (cut N) ≤ 32 * cut N` -/

theorem cut_mul_log2_le {N : ℕ} (hN : 2 ^ 16 ≤ N) :
    (N : ℝ) * Real.logb 2 (cut N : ℝ) ≤ 32 * (cut N : ℝ) := by
  let k := Nat.log 10 (N / 2)
  let short := (Finset.range N).filter fun p => (W p).length ≤ k
  let long := (Finset.range N).filter fun p => k < (W p).length
  have hshort_le : short.card ≤ N / 2 := by
    have hcard : short.card ≤ (Finset.range (10 ^ k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => a (p + 1))
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        have h1 : a (p + 1) < 10 ^ (W p).length := by
          simpa [W, word, List.length_reverse] using
            Nat.lt_base_pow_length_digits (b := 10) (m := a (p + 1)) (by decide)
        exact Finset.mem_range.mpr (h1.trans_le (Nat.pow_le_pow_right (by decide) hle))
      · intro p₁ _ p₂ _ heq
        apply same_word_index; simp [W, heq]
    simp only [Finset.card_range] at hcard
    exact hcard.trans (Nat.pow_log_le_self 10 (by omega))
  have hlong_ge : N ≤ 2 * long.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun p => (W p).length ≤ k)
    have heq : (Finset.range N).filter (fun p => ¬(W p).length ≤ k) = long := by
      ext p; simp [long]
    rw [heq, Finset.card_range] at this
    change short.card + long.card = N at this
    omega
  have hcut_ge_nat : long.card * (k + 1) ≤ cut N := by
    rw [cut_eq_sum_lengths]
    calc
      long.card * (k + 1) = ∑ _p ∈ long, (k + 1) := by simp
      _ ≤ ∑ p ∈ long, (W p).length :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ Finset.range N, (W p).length :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hk_gt : Real.logb 10 ((N : ℝ) / 3) < (k : ℝ) + 1 := by
    have hlt : N / 2 < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (N / 2)
    have h3 : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
      have : N ≤ 3 * (N / 2) := by omega
      have : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlt' : ((N / 2 : ℕ) : ℝ) < (10 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by positivity) (lt_of_le_of_lt h3 hlt')
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)] using h
  have hlog_cmp : Real.logb 2 (N : ℝ) / 8 ≤ (k : ℝ) + 1 := by
    have h1 : Real.logb 2 10 ≤ 4 := by
      have : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have h2 : Real.logb 2 ((N : ℝ) / 3) = Real.logb 10 ((N : ℝ) / 3) * Real.logb 2 10 := by
      unfold Real.logb
      have hl10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    have h3 : Real.logb 2 (N : ℝ) / 2 ≤ Real.logb 2 ((N : ℝ) / 3) := by
      have hsq : (N : ℝ) ≤ ((N : ℝ) / 3) ^ 2 := by
        have : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 9 ≤ N by omega)
        nlinarith
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hsq
      rw [Real.logb_pow] at h
      linarith
    have hnn : 0 ≤ Real.logb 10 ((N : ℝ) / 3) :=
      Real.logb_nonneg (by norm_num) (by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
        linarith)
    nlinarith
  have hcut_lo : (N : ℝ) * Real.logb 2 (N : ℝ) / 16 ≤ (cut N : ℝ) := by
    have hl : (N : ℝ) / 2 ≤ (long.card : ℝ) := by
      have : (N : ℝ) ≤ 2 * (long.card : ℝ) := by exact_mod_cast hlong_ge
      linarith
    have hc : (long.card : ℝ) * ((k : ℝ) + 1) ≤ (cut N : ℝ) := by exact_mod_cast hcut_ge_nat
    have hlog_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    nlinarith
  have hcut_hi : Real.logb 2 (cut N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by
    have hlog10_le : 2 * Nat.log 10 N + 5 ≤ N := by
      have hpow_lt : ∀ m : ℕ, 10 * m + 2 < 10 ^ (m + 1) := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; omega
      have hlt : N < 10 ^ (N / 10 + 1) := by
        have := hpow_lt (N / 10)
        have := Nat.div_add_mod N 10
        have := Nat.mod_lt N (by decide : 0 < 10)
        omega
      have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) hlt
      omega
    have hle_sq : cut N ≤ N ^ 2 := by
      rw [sq]
      exact (cut_le_two_log10 N).trans (Nat.mul_le_mul_left N hlog10_le)
    have hle_sq' : (cut N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hle_sq
    have hcut_pos : 0 < (cut N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < N) (longer_tape N))
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcut_pos hle_sq'
    simpa [Real.logb_pow] using h
  nlinarith

/-! ## Quantitative TV-distance recursion and main theorem `tv_bound` -/

theorem tvDist_triangle {α : Type*} [Fintype α] (P Q R : α → ℝ) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  have h : ∑ x : α, |P x - R x| ≤ ∑ x : α, (|P x - Q x| + |Q x - R x|) :=
    Finset.sum_le_sum fun x _ => abs_sub_le (P x) (Q x) (R x)
  rw [Finset.sum_add_distrib] at h
  linarith

theorem tv_enlarge {M L : ℕ} (hM : 0 < M) (hML : M ≤ L) (h : ℕ) :
    tv M h ≤ tv L h + ((L - M : ℕ) : ℝ) / (L : ℝ) := by
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have hdiff : tvDist (empLaw M h) (empLaw L h) ≤ ((L - M : ℕ) : ℝ) / (L : ℝ) := by
    unfold tvDist empLaw
    have hterm : ∀ u : Fin h → Fin 10,
        |(((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) / M -
         (((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) / L| ≤
        (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) *
          (((L - M : ℕ) : ℝ) / ((M : ℝ) * L)) +
        ((((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) -
         (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ)) / L := by
      intro u
      let c1 := (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ)
      let c2 := (((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ)
      have hc1_nn : 0 ≤ c1 := by positivity
      have hc12 : c1 ≤ c2 := by
        dsimp only [c1, c2]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hML))
      have hLM : ((L - M : ℕ) : ℝ) = (L : ℝ) - (M : ℝ) := Nat.cast_sub hML
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      have heq : c1 / M - c2 / L = c1 * ((L - M : ℕ) : ℝ) / (M * L) - (c2 - c1) / L := by
        rw [hLM]; field_simp; ring
      change |c1 / M - c2 / L| ≤ c1 * (((L - M : ℕ) : ℝ) / (M * L)) + (c2 - c1) / L
      rw [heq]
      have ha : 0 ≤ c1 * ((L - M : ℕ) : ℝ) / (M * L) := by positivity
      have hb : 0 ≤ (c2 - c1) / L := div_nonneg (by linarith) hLr.le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; ring_nf; exact le_rfl)
    have hsum1 : ∑ u : Fin h → Fin 10,
        (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) = M := by
      have := sum_empLaw hM h; unfold empLaw at this; rw [← Finset.sum_div] at this
      exact (div_eq_one_iff_eq (by exact_mod_cast hM.ne')).mp this
    have hsum2 : ∑ u : Fin h → Fin 10,
        (((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) = L := by
      have := sum_empLaw hL h; unfold empLaw at this; rw [← Finset.sum_div] at this
      exact (div_eq_one_iff_eq (by exact_mod_cast hL.ne')).mp this
    have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hterm u
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
      hsum1, hsum2] at hs
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hLM : ((L - M : ℕ) : ℝ) = (L : ℝ) - (M : ℝ) := Nat.cast_sub hML
    have hsimp : (M : ℝ) * (((L - M : ℕ) : ℝ) / (M * L)) + ((L : ℝ) - M) / L =
        2 * (((L - M : ℕ) : ℝ) / L) := by
      rw [hLM]; field_simp; ring
    linarith
  unfold tv at *
  exact (tvDist_triangle _ _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- One-step TV recursion at a full term boundary `L = cut N`. -/
theorem tv_cut_step {N h : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h) :
    let L := cut N
    let M' := (L + 1) / 2
    tv L h ≤
      (1 / 2 : ℝ) * tv M' ((h + 1) / 2) + (1 / 2 : ℝ) * tv M' (h / 2) +
      ((h * N : ℕ) : ℝ) / (L : ℝ) +
      Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) +
      2 / (L : ℝ) := by
  intro L M'
  have hLpos : 0 < L := lt_of_lt_of_le (by omega) (longer_tape N)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hM'pos : 0 < M' := by dsimp [M']; omega
  -- Idealized block distribution at position `y`: keep forced digits, randomize free digits.
  let freeCnt (y : ℕ) : ℕ := if y % 2 = 0 then h / 2 else (h + 1) / 2
  let idealAt (y : ℕ) (u : Fin h → Fin 10) : ℝ :=
    if ∀ j : Fin h, (y + j.val) % 2 = 0 → D (y + j.val) = (u j).val then
      (1 : ℝ) / (10 : ℝ) ^ freeCnt y
    else 0
  let idealLaw (u : Fin h → Fin 10) : ℝ :=
    (1 / (L : ℝ)) * ∑ y ∈ Finset.range L, idealAt y u
  let empAt (y : ℕ) (u : Fin h → Fin 10) : ℝ :=
    if ∀ j : Fin h, D (y + j.val) = (u j).val then 1 else 0
  have hsum_idealAt (y : ℕ) : ∑ u : Fin h → Fin 10, idealAt y u = 1 := by
    let F : Finset (Fin h) := Finset.univ.filter fun j => (y + j.val) % 2 ≠ 0
    have hF_card : F.card = freeCnt y := by
      let g (k : ℕ) := 2 * k + (1 - y % 2)
      have h1 := Finset.card_le_card_of_injOn (fun j : Fin h => j.val / 2)
        (s := F) (t := Finset.range (freeCnt y))
        (fun j hj => by
          have := (Finset.mem_filter.mp hj).2; have := j.isLt
          refine Finset.mem_range.mpr ?_; dsimp [freeCnt]; split <;> omega)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by dsimp only at heq; omega))
      have h2 := Finset.card_le_card_of_injOn
        (fun k => if hk : g k < h then (⟨g k, hk⟩ : Fin h) else ⟨0, by omega⟩)
        (s := Finset.range (freeCnt y)) (t := F)
        (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          have hglt : g k < h := by dsimp [g, freeCnt] at hk' ⊢; split at hk' <;> omega
          simp only [hglt, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g]; omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have h1' := Finset.mem_range.mp hk₁; have h2' := Finset.mem_range.mp hk₂
          have hg1 : g k₁ < h := by dsimp [g, freeCnt] at h1' ⊢; split at h1' <;> omega
          have hg2 : g k₂ < h := by dsimp [g, freeCnt] at h2' ⊢; split at h2' <;> omega
          simp only [hg1, hg2, ↓reduceDIte] at heq
          have := congrArg Fin.val heq; dsimp [g] at this; omega)
      simp only [Finset.card_range] at h1 h2; omega
    let S := Finset.univ.filter fun u : Fin h → Fin 10 =>
      ∀ j : Fin h, (y + j.val) % 2 = 0 → D (y + j.val) = (u j).val
    have hS_card : S.card = 10 ^ freeCnt y := by
      have hbij : S.card = (Finset.univ : Finset (↥F → Fin 10)).card := by
        apply Finset.card_bij (fun u _ j => u j.val)
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
          funext j
          by_cases hf : (y + j.val) % 2 = 0
          · exact Fin.ext ((h1 j hf).symm.trans (h2 j hf))
          · exact congrFun heq ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
        · intro w _
          refine ⟨fun j => if hm : j ∈ F then w ⟨j, hm⟩ else ⟨D (y + j.val), bounded _⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
            have hnm : j ∉ F := by simp [F, hj]
            simp [hnm]
          · funext j; simp [j.property]
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hF_card]
    change ∑ u : Fin h → Fin 10, (if ∀ j : Fin h, (y + j.val) % 2 = 0 → D (y + j.val) = (u j).val
      then (1 : ℝ) / 10 ^ freeCnt y else 0) = 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun u : Fin h → Fin 10 =>
        ∀ j : Fin h, (y + j.val) % 2 = 0 → D (y + j.val) = (u j).val) = S from rfl,
      hS_card, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  -- Part 1: tvDist (empLaw L h) idealLaw ≤ (h * N) / L + sqrt (142 * h * N / L).
  have hpart1 : tvDist (empLaw L h) idealLaw ≤
      ((h * N : ℕ) : ℝ) / (L : ℝ) + Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) := by
    let allPos := (Finset.range N).sigma fun p => Finset.range (W p).length
    let intPos := allPos.filter fun po => po.2 + h ≤ (W po.1).length
    let crossPos := allPos.filter fun po => (W po.1).length < po.2 + h
    have hbij_sum (g : ℕ → ℝ) :
        ∑ y ∈ Finset.range L, g y = ∑ po ∈ allPos, g (cut po.1 + po.2) := by
      symm
      apply Finset.sum_bij (fun po _ => cut po.1 + po.2)
      · intro po hpo
        have hp := Finset.mem_range.mp (Finset.mem_sigma.mp hpo).1
        have ho := Finset.mem_range.mp (Finset.mem_sigma.mp hpo).2
        have := mono.monotone hp; rw [add] at this
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb heq
        have ha2 := Finset.mem_range.mp (Finset.mem_sigma.mp ha).2
        have hb2 := Finset.mem_range.mp (Finset.mem_sigma.mp hb).2
        have hp : a.1 = b.1 := by
          rcases lt_trichotomy a.1 b.1 with hl | hl | hl
          · have := mono.monotone (show a.1 + 1 ≤ b.1 by omega); rw [add] at this; omega
          · exact hl
          · have := mono.monotone (show b.1 + 1 ≤ a.1 by omega); rw [add] at this; omega
        exact Sigma.ext hp (heq_of_eq (by rw [hp] at heq; omega))
      · intro y hy
        obtain ⟨p, hlo, hhi⟩ := locate y
        have hpN : p < N := by
          by_contra! hge; have := mono.monotone hge; have := Finset.mem_range.mp hy; omega
        rw [add] at hhi
        have hlt : y - cut p < (W p).length := by omega
        have heq_y : cut p + (y - cut p) = y := by omega
        exact ⟨⟨p, y - cut p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hpN,
          Finset.mem_range.mpr hlt⟩, heq_y⟩
      · intro _ _; rfl
    have hcross_card : crossPos.card ≤ h * N := by
      calc
        crossPos.card
          ≤ ((Finset.range N).sigma fun p =>
              (Finset.range (W p).length).filter fun o => (W p).length < o + h).card := by
            apply Finset.card_le_card; intro po hpo
            have hm := Finset.mem_filter.mp hpo
            exact Finset.mem_sigma.mpr ⟨(Finset.mem_sigma.mp hm.1).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp hm.1).2, hm.2⟩⟩
        _ = ∑ p ∈ Finset.range N,
              ((Finset.range (W p).length).filter fun o => (W p).length < o + h).card :=
            Finset.card_sigma _ _
        _ ≤ ∑ _p ∈ Finset.range N, h := Finset.sum_le_sum fun p _ => by
            calc
              ((Finset.range (W p).length).filter fun o => (W p).length < o + h).card
                ≤ (Finset.range h).card := by
                  apply Finset.card_le_card_of_injOn (fun o => (W p).length - 1 - o)
                  · intro o ho
                    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ho).1
                    have h2 := (Finset.mem_filter.mp ho).2
                    exact Finset.mem_range.mpr (by dsimp only; omega)
                  · intro o₁ ho₁ o₂ ho₂ heq
                    have := Finset.mem_range.mp (Finset.mem_filter.mp ho₁).1
                    have := Finset.mem_range.mp (Finset.mem_filter.mp ho₂).1
                    dsimp only at heq; omega
              _ = h := by simp
        _ = h * N := by simp [mul_comm]
    let rows := (Finset.range N).image fullRowOf
    let rowOffs := rows.sigma fun ρ => Finset.range (ρ.1 + 1 - h)
    let rowOffs' := rows.sigma fun ρ => (Finset.range ρ.1).filter fun o => o + h ≤ ρ.1
    -- Split `empLaw - idealLaw` into crossing positions and `(ρ, o)` groups.
    have heq_emp (u : Fin h → Fin 10) :
        empLaw L h u = (1 / (L : ℝ)) * ∑ po ∈ allPos, empAt (cut po.1 + po.2) u := by
      unfold empLaw
      have hsum_emp : (((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) =
          ∑ y ∈ Finset.range L, empAt y u := by
        dsimp [empAt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_emp, hbij_sum (fun y => empAt y u), div_eq_inv_mul, one_div]
    have htv_split : tvDist (empLaw L h) idealLaw ≤
        (1 / (L : ℝ)) * (crossPos.card : ℝ) +
        (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
          ((rowTerms N ro.1).card : ℝ) *
          tvDist
            (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u)
            (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u) := by
      unfold tvDist
      have hdiff_eq (u : Fin h → Fin 10) :
          empLaw L h u - idealLaw u =
          (1 / (L : ℝ)) * (∑ po ∈ crossPos, (empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u)) +
          (1 / (L : ℝ)) * (∑ ro ∈ rowOffs', ∑ p ∈ rowTerms N ro.1,
            (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u)) := by
        rw [heq_emp u]; dsimp [idealLaw]
        rw [hbij_sum (fun y => idealAt y u), ← mul_sub, ← Finset.sum_sub_distrib]
        have hpart_all : ∑ po ∈ allPos, (empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u) =
            ∑ po ∈ crossPos, (empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u) +
            ∑ po ∈ intPos, (empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u) := by
          rw [← Finset.sum_filter_add_sum_filter_not allPos (fun po => (W po.1).length < po.2 + h)]
          congr 2; ext po; simp [intPos]
        have hpart_int : ∑ po ∈ intPos, (empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u) =
            ∑ ro ∈ rowOffs', ∑ p ∈ rowTerms N ro.1,
              (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun po : Σ _p : ℕ, ℕ => (⟨fullRowOf po.1, po.2⟩ : Σ _ρ : ShortSig, ℕ))
            (t := rowOffs')
            (fun po hpo => by
              have hm := Finset.mem_filter.mp hpo
              have h1 := Finset.mem_sigma.mp hm.1
              exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ h1.1,
                Finset.mem_filter.mpr ⟨h1.2, hm.2⟩⟩)]
          apply Finset.sum_congr rfl; intro ro hro
          apply Finset.sum_bij (fun po _ => po.1)
          · intro po hpo
            have hf := Finset.mem_filter.mp hpo
            have hr := congrArg Sigma.fst hf.2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp hf.1).1).1, hr⟩
          · intro a ha b hb heq
            have h1 := congrArg Sigma.snd (Finset.mem_filter.mp ha).2
            have h2 := congrArg Sigma.snd (Finset.mem_filter.mp hb).2
            exact Sigma.ext heq (heq_of_eq (h1.trans h2.symm))
          · intro p hp
            have hm := Finset.mem_filter.mp hp
            have hrm := Finset.mem_filter.mp (Finset.mem_sigma.mp hro).2
            have hplen : (W p).length = ro.1.1 := congrArg Prod.fst hm.2
            refine ⟨⟨p, ro.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨hm.1, Finset.mem_range.mpr (by rw [hplen]; exact Finset.mem_range.mp hrm.1)⟩,
               by rw [hplen]; exact hrm.2⟩, Sigma.ext hm.2 (heq_of_eq rfl)⟩, rfl⟩
          · intro po hpo
            have hs : po.2 = ro.2 := congrArg Sigma.snd (Finset.mem_filter.mp hpo).2
            rw [hs]
        rw [hpart_all, hpart_int, mul_add]
      calc
        (1 / 2 : ℝ) * ∑ u : Fin h → Fin 10, |empLaw L h u - idealLaw u|
          ≤ (1 / 2 : ℝ) * ∑ u : Fin h → Fin 10,
              ((1 / (L : ℝ)) * ∑ po ∈ crossPos, |empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u| +
               (1 / (L : ℝ)) * ∑ ro ∈ rowOffs', |∑ p ∈ rowTerms N ro.1,
                 (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u)|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro u _
            rw [hdiff_eq u]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            · rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (1 / (L : ℝ)) * ((1 / 2 : ℝ) * ∑ po ∈ crossPos,
              ∑ u : Fin h → Fin 10, |empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u|) +
            (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
              ((1 / 2 : ℝ) * ∑ u : Fin h → Fin 10,
                |∑ p ∈ rowTerms N ro.1, (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u)|) := by
            rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_comm (s := Finset.univ) (t := crossPos),
              Finset.sum_comm (s := Finset.univ) (t := rowOffs')]
            congr 1
            · ring
            · rw [← Finset.mul_sum]; ring
        _ ≤ (1 / (L : ℝ)) * (crossPos.card : ℝ) +
            (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
              ((rowTerms N ro.1).card : ℝ) *
              tvDist
                (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u)
                (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hle2 : ∀ po ∈ crossPos,
                  ∑ u : Fin h → Fin 10, |empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u| ≤ 2 := by
                intro po _
                calc
                  ∑ u, |empAt (cut po.1 + po.2) u - idealAt (cut po.1 + po.2) u|
                    ≤ ∑ u, (empAt (cut po.1 + po.2) u + idealAt (cut po.1 + po.2) u) :=
                      Finset.sum_le_sum fun u _ => by
                        have ha : 0 ≤ empAt (cut po.1 + po.2) u := by dsimp [empAt]; split <;> norm_num
                        have hb : 0 ≤ idealAt (cut po.1 + po.2) u := by dsimp [idealAt]; split <;> positivity
                        exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
                  _ = 1 + 1 := by
                      rw [Finset.sum_add_distrib, hsum_idealAt]
                      congr 1
                      dsimp [empAt]
                      rw [← Finset.sum_filter]
                      have hsing : Finset.univ.filter (fun u : Fin h → Fin 10 =>
                          ∀ j : Fin h, D (cut po.1 + po.2 + j.val) = (u j).val) =
                          {fun j : Fin h => ⟨D (cut po.1 + po.2 + j.val), bounded _⟩} := by
                        ext u; simp [funext_iff, Fin.ext_iff, eq_comm]
                      simp [hsing]
                  _ = 2 := by norm_num
              have hs := Finset.sum_le_sum hle2
              simp only [Finset.sum_const, nsmul_eq_mul] at hs
              linarith
            · apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro ro hro
              obtain ⟨p₀, hp₀, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro).1
              have hne : (rowTerms N ro.1).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀e⟩⟩
              have hbpos : (0 : ℝ) < (rowTerms N ro.1).card := by exact_mod_cast hne.card_pos
              unfold tvDist
              have heq_u (u : Fin h → Fin 10) :
                  ((rowTerms N ro.1).card : ℝ) *
                    |(1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u -
                     (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u| =
                  |∑ p ∈ rowTerms N ro.1, (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u)| := by
                rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
                field_simp
              have hs : ((rowTerms N ro.1).card : ℝ) *
                  ((1 / 2 : ℝ) * ∑ u,
                    |(1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u -
                     (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u|) =
                  (1 / 2 : ℝ) * ∑ u, |∑ p ∈ rowTerms N ro.1, (empAt (cut p + ro.2) u - idealAt (cut p + ro.2) u)| := by
                rw [show ((rowTerms N ro.1).card : ℝ) * ((1 / 2 : ℝ) * ∑ u, _) =
                  (1 / 2 : ℝ) * (((rowTerms N ro.1).card : ℝ) * ∑ u, _) by ring, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun u _ => heq_u u
              linarith
    -- Apply Pinsker + KL subadditivity + Cauchy-Schwarz to each `(ρ, o)`.
    let rowKL (ro : Σ _ρ : ShortSig, ℕ) : ℝ :=
      let ρ := ro.1; let o := ro.2
      let f := fullFreeCount ρ
      let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image fun p (k : Fin f) =>
        ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
      let P (g : Fin f → Fin 10) : ℝ := if g ∈ S then (1 : ℝ) / S.card else 0
      let blk : Finset (Fin f) := Finset.univ.filter fun k =>
        o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
      klDiv (marg P blk) unifLaw
    have hrow_pinsker (ro : Σ _ρ : ShortSig, ℕ) (hro : ro ∈ rowOffs') :
        tvDist
          (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u)
          (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u)
        ≤ Real.sqrt (rowKL ro / 2) := by
      let ρ := ro.1; let o := ro.2; let f := fullFreeCount ρ
      let enc (p : ℕ) : Fin f → Fin 10 := fun k => ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
      let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image enc
      let P (g : Fin f → Fin 10) : ℝ := if g ∈ S then (1 : ℝ) / S.card else 0
      let blk : Finset (Fin f) := Finset.univ.filter fun k =>
        o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
      obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro).1
      have hne : (rowTerms N ρ).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
      have hrom : o + h ≤ ρ.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hro).2).2
      have hpar_eq : ∀ p ∈ rowTerms N ρ, cut p % 2 = ρ.2.1.val := fun p hp =>
        congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp hp).2
      have hlen_eq : ∀ p ∈ rowTerms N ρ, (W p).length = ρ.1 := fun p hp =>
        congrArg Prod.fst (Finset.mem_filter.mp hp).2
      have hfor_eq : ∀ p ∈ rowTerms N ρ, ∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 →
          D (cut p + o + j.val) = ρ.2.2.getD (o + j.val) 0 := by
        intro p hp j he
        have hlen := hlen_eq p hp
        have hpar := hpar_eq p hp
        rw [Nat.add_assoc, digit p (o + j.val) (by have := j.isLt; omega)]
        have hmap := congrArg (fun z : ShortSig => z.2.2.getD (o + j.val) 0) (Finset.mem_filter.mp hp).2
        rw [← hmap]; dsimp [fullRowOf]
        conv_rhs => rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; have := j.isLt; omega),
          List.getElem_map, List.getElem_range, if_pos (by omega)]
      have henc_inj : Set.InjOn enc (rowTerms N ρ) := by
        intro p₁ h1 p₂ h2 heq
        apply same_word_index
        apply List.ext_getElem ((hlen_eq p₁ h1).trans (hlen_eq p₂ h2).symm)
        intro j hj1 hj2
        rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
        have hjl : j < ρ.1 := (hlen_eq p₁ h1) ▸ hj1
        by_cases hf : (ρ.2.1.val + j) % 2 = 0
        · have m1 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h1).2
          have m2 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h2).2
          have g1 : (fullRowOf p₁).2.2.getD j 0 = (W p₁).getD j 0 := by
            dsimp [fullRowOf]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
              if_pos (by have := hpar_eq p₁ h1; omega)]
          have g2 : (fullRowOf p₂).2.2.getD j 0 = (W p₂).getD j 0 := by
            dsimp [fullRowOf]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
              if_pos (by have := hpar_eq p₂ h2; omega)]
          exact g1.symm.trans (m1.trans (m2.symm.trans g2))
        · have hodd : (ρ.2.1.val + j) % 2 = 1 := by omega
          have hk_lt : j / 2 < f := div_two_lt_free_count (par := ρ.2.1.val) hjl hodd |>.trans_eq (by
            dsimp [f, fullFreeCount]; rw [Nat.mod_eq_of_lt ρ.2.1.isLt])
          have eq := congrArg Fin.val (congrFun heq ⟨j / 2, hk_lt⟩)
          change (W p₁).getD (freePos ρ.2.1.val (j / 2)) 0 =
            (W p₂).getD (freePos ρ.2.1.val (j / 2)) 0 at eq
          rwa [eq_freePos_of_odd hodd] at eq
      have hScard : S.card = (rowTerms N ρ).card := Finset.card_image_of_injOn henc_inj
      have hP_nn : ∀ g, 0 ≤ P g := fun g => by dsimp [P]; split <;> positivity
      have hsumP : ∑ g, P g = 1 := by
        dsimp [P]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        have : (S.card : ℝ) ≠ 0 := by exact_mod_cast (hScard ▸ hne.card_pos).ne'
        field_simp
      have hblk_card : blk.card = freeCnt (ρ.2.1.val + o) := by
        let q := ρ.2.1.val + o
        have h1 := Finset.card_le_card_of_injOn (fun k : Fin f => (freePos ρ.2.1.val k.val - o) / 2)
          (s := blk) (t := Finset.range (freeCnt q))
          (fun k hk => by
            have hm := (Finset.mem_filter.mp hk).2
            have hp := freePos_parity ρ.2.1.val k.val
            refine Finset.mem_range.mpr ?_; dsimp [freeCnt, q]; split <;> omega)
          (fun k₁ hk₁ k₂ hk₂ heq => by
            have hm1 := (Finset.mem_filter.mp hk₁).2; have hm2 := (Finset.mem_filter.mp hk₂).2
            have hp1 := freePos_parity ρ.2.1.val k₁.val
            have hp2 := freePos_parity ρ.2.1.val k₂.val
            dsimp only at heq
            exact Fin.ext (freePos_injective ρ.2.1.val (by omega)))
        have h2 : (Finset.range (freeCnt q)).card ≤ blk.card := by
          by_cases hf0 : f = 0
          · have hfc0 : freeCnt q = 0 := by
              dsimp [f, fullFreeCount, freeCnt, q] at hf0 ⊢
              split <;> omega
            simp [hfc0]
          · exact Finset.card_le_card_of_injOn
              (fun m =>
                let pos := o + 2 * m + (1 - q % 2)
                if hp : pos / 2 < f then (⟨pos / 2, hp⟩ : Fin f)
                else ⟨0, Nat.pos_of_ne_zero hf0⟩)
              (s := Finset.range (freeCnt q)) (t := blk)
              (fun m hm => by
                have hm' := Finset.mem_range.mp hm
                let pos := o + 2 * m + (1 - q % 2)
                have hpos_lt : pos < o + h := by dsimp [pos, freeCnt, q] at hm' ⊢; split at hm' <;> omega
                have hpos_odd : (ρ.2.1.val + pos) % 2 = 1 := by dsimp [pos, q]; omega
                have hdiv_lt : pos / 2 < f := by
                  have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) hpos_odd
                  dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
                dsimp only; rw [dif_pos hdiv_lt]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [eq_freePos_of_odd hpos_odd]; dsimp [pos]; omega)
              (fun m₁ hm₁ m₂ hm₂ heq => by
                have h1' := Finset.mem_range.mp hm₁; have h2' := Finset.mem_range.mp hm₂
                let pos₁ := o + 2 * m₁ + (1 - q % 2); let pos₂ := o + 2 * m₂ + (1 - q % 2)
                have hlt1 : pos₁ < o + h := by dsimp [pos₁, freeCnt, q] at h1' ⊢; split at h1' <;> omega
                have hlt2 : pos₂ < o + h := by dsimp [pos₂, freeCnt, q] at h2' ⊢; split at h2' <;> omega
                have ho1 : (ρ.2.1.val + pos₁) % 2 = 1 := by dsimp [pos₁, q]; omega
                have ho2 : (ρ.2.1.val + pos₂) % 2 = 1 := by dsimp [pos₂, q]; omega
                have hd1 : pos₁ / 2 < f := by
                  have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) ho1
                  dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
                have hd2 : pos₂ / 2 < f := by
                  have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) ho2
                  dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
                dsimp only at heq; rw [dif_pos hd1, dif_pos hd2] at heq
                have hdiv_eq : pos₁ / 2 = pos₂ / 2 := congrArg Fin.val heq
                have hmod_eq : pos₁ % 2 = pos₂ % 2 := by dsimp [pos₁, pos₂]; omega
                have hpos_eq : pos₁ = pos₂ := by omega
                dsimp [pos₁, pos₂] at hpos_eq; omega)
        simp only [Finset.card_range] at h1 h2; dsimp [q] at h1 h2; omega
      have htv_eq :
          tvDist
            (fun u => (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, empAt (cut p + o) u)
            (fun u => (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, idealAt (cut p + o) u) =
          tvDist (marg P blk) unifLaw := by
        let goodU := Finset.univ.filter fun u : Fin h → Fin 10 =>
          ∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 → ρ.2.2.getD (o + j.val) 0 = (u j).val
        have hsum_eq :
            ∑ u : Fin h → Fin 10,
              |(1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, empAt (cut p + o) u -
               (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, idealAt (cut p + o) u| =
            ∑ w : ↥blk → Fin 10, |marg P blk w - unifLaw w| := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin h → Fin 10 =>
            ∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 → ρ.2.2.getD (o + j.val) 0 = (u j).val)]
          have hbad : ∑ u ∈ Finset.univ.filter (fun u : Fin h → Fin 10 =>
              ¬∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 → ρ.2.2.getD (o + j.val) 0 = (u j).val),
              |(1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, empAt (cut p + o) u -
               (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, idealAt (cut p + o) u| = 0 := by
            apply Finset.sum_eq_zero; intro u hu
            have hn := (Finset.mem_filter.mp hu).2
            have he0 : ∑ p ∈ rowTerms N ρ, empAt (cut p + o) u = 0 := by
              apply Finset.sum_eq_zero; intro p hp
              dsimp [empAt]; rw [if_neg]; intro hall; apply hn; intro j hj
              rw [← hfor_eq p hp j hj]; exact hall j
            have hi0 : ∑ p ∈ rowTerms N ρ, idealAt (cut p + o) u = 0 := by
              apply Finset.sum_eq_zero; intro p hp
              dsimp [idealAt]; rw [if_neg]; intro hall; apply hn; intro j hj
              rw [← hfor_eq p hp j hj]
              exact hall j (by have := hpar_eq p hp; omega)
            simp [he0, hi0]
          rw [hbad, add_zero]
          apply Finset.sum_bij (fun u _ (k : ↥blk) =>
            u ⟨freePos ρ.2.1.val k.val.val - o, by
              have := (Finset.mem_filter.mp k.property).2; omega⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
            funext j
            by_cases hf : (ρ.2.1.val + o + j.val) % 2 = 0
            · exact Fin.ext ((h1 j hf).symm.trans (h2 j hf))
            · have hodd : (ρ.2.1.val + (o + j.val)) % 2 = 1 := by omega
              have hdiv_lt : (o + j.val) / 2 < f := by
                have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val)
                  (by have := j.isLt; omega) hodd
                dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
              have hkmem : (⟨(o + j.val) / 2, hdiv_lt⟩ : Fin f) ∈ blk := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [eq_freePos_of_odd hodd]; have := j.isLt; omega
              have eq := congrFun heq ⟨⟨(o + j.val) / 2, hdiv_lt⟩, hkmem⟩
              dsimp only at eq
              have hidx : freePos ρ.2.1.val ((o + j.val) / 2) - o = j.val := by
                rw [eq_freePos_of_odd hodd]; omega
              convert eq using 2 <;> exact Fin.ext hidx.symm
          · intro w _
            let u : Fin h → Fin 10 := fun j =>
              if hm : ∃ k : ↥blk, freePos ρ.2.1.val k.val.val - o = j.val then
                w (Classical.choose hm)
              else ⟨ρ.2.2.getD (o + j.val) 0, by
                have hfor := hfor_eq p₀ (Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩) j
                by_cases hf : (ρ.2.1.val + o + j.val) % 2 = 0
                · rw [← hfor hf]; exact bounded _
                · exfalso; apply hm
                  have hodd : (ρ.2.1.val + (o + j.val)) % 2 = 1 := by omega
                  have hdiv_lt : (o + j.val) / 2 < f := by
                    have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val)
                      (by have := j.isLt; omega) hodd
                    dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
                  refine ⟨⟨⟨(o + j.val) / 2, hdiv_lt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [eq_freePos_of_odd hodd]; have := j.isLt; omega⟩⟩,
                    by rw [eq_freePos_of_odd hodd]; omega⟩⟩
            refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
            · have hno : ¬∃ k : ↥blk, freePos ρ.2.1.val k.val.val - o = j.val := by
                rintro ⟨k, hk⟩
                have := freePos_parity ρ.2.1.val k.val.val
                have := (Finset.mem_filter.mp k.property).2
                omega
              dsimp only [u]; rw [dif_neg hno]
            · funext k; dsimp only [u]
              have hex : ∃ k' : ↥blk, freePos ρ.2.1.val k'.val.val - o =
                  freePos ρ.2.1.val k.val.val - o := ⟨k, rfl⟩
              rw [dif_pos hex]
              have hek := Classical.choose_spec hex
              have h1 := (Finset.mem_filter.mp (Classical.choose hex).property).2
              have h2 := (Finset.mem_filter.mp k.property).2
              have hsame : Classical.choose hex = k :=
                Subtype.ext (Fin.ext (freePos_injective ρ.2.1.val (by omega)))
              rw [hsame]
          · intro u hu
            have hgood := (Finset.mem_filter.mp hu).2
            let w : ↥blk → Fin 10 := fun k => u ⟨freePos ρ.2.1.val k.val.val - o, by
              have := (Finset.mem_filter.mp k.property).2; omega⟩
            have h_emp_eq :
                (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, empAt (cut p + o) u =
                marg P blk w := by
              unfold marg
              have hsum_P : ∑ g ∈ Finset.univ.filter (fun g : Fin f → Fin 10 => ∀ k : ↥blk, g k.val = w k), P g =
                  (1 / (S.card : ℝ)) * ((S.filter fun g => ∀ k : ↥blk, g k.val = w k).card : ℝ) := by
                dsimp [P]
                rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
                  show (Finset.univ.filter fun g => (∀ k : ↥blk, g k.val = w k) ∧ g ∈ S) =
                    S.filter (fun g => ∀ k : ↥blk, g k.val = w k) by ext g; simp [and_comm]]
                ring
              rw [hsum_P, hScard]
              congr 1
              dsimp [empAt]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast (Finset.card_bij (fun p _ => enc p)
                (fun p hp => by
                  have hmf := Finset.mem_filter.mp hp
                  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hmf.1, fun k => ?_⟩
                  have hkm := (Finset.mem_filter.mp k.property).2
                  have hplen := hlen_eq p hmf.1
                  apply Fin.ext
                  dsimp [enc, w]
                  have hd := digit p (freePos ρ.2.1.val k.val.val) (by omega)
                  rw [← hd, show cut p + freePos ρ.2.1.val k.val.val =
                    cut p + o + (freePos ρ.2.1.val k.val.val - o) by omega]
                  exact hmf.2 ⟨freePos ρ.2.1.val k.val.val - o, by omega⟩)
                (fun p₁ h1 p₂ h2 heq => henc_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq)
                (fun g hg => by
                  have hgf := Finset.mem_filter.mp hg
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgf.1
                  refine ⟨p, Finset.mem_filter.mpr ⟨hp, fun j => ?_⟩, rfl⟩
                  have hplen := hlen_eq p hp
                  have hpar := hpar_eq p hp
                  by_cases hf : (ρ.2.1.val + o + j.val) % 2 = 0
                  · rw [hfor_eq p hp j hf, hgood j hf]
                  · have hodd : (ρ.2.1.val + (o + j.val)) % 2 = 1 := by omega
                    have hdiv_lt : (o + j.val) / 2 < f := by
                      have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val)
                        (by have := j.isLt; omega) hodd
                      dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
                    let k : ↥blk := ⟨⟨(o + j.val) / 2, hdiv_lt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by rw [eq_freePos_of_odd hodd]; have := j.isLt; omega⟩⟩
                    have hw := congrArg Fin.val (hgf.2 k)
                    dsimp [enc, w] at hw
                    have hidx : (⟨freePos ρ.2.1.val ((o + j.val) / 2) - o, by
                        rw [eq_freePos_of_odd hodd]; have := j.isLt; omega⟩ : Fin h) = j :=
                      Fin.ext (by dsimp only; rw [eq_freePos_of_odd hodd]; omega)
                    dsimp only [k] at hw
                    rw [hidx] at hw
                    rw [eq_freePos_of_odd hodd] at hw
                    rw [Nat.add_assoc, digit p (o + j.val) (by have := j.isLt; omega)]
                    exact hw))
            have h_id_eq :
                (1 / ((rowTerms N ρ).card : ℝ)) * ∑ p ∈ rowTerms N ρ, idealAt (cut p + o) u =
                unifLaw w := by
              have hconst : ∀ p ∈ rowTerms N ρ,
                  idealAt (cut p + o) u = (1 : ℝ) / (10 : ℝ) ^ freeCnt (ρ.2.1.val + o) := by
                intro p hp
                have hpar := hpar_eq p hp
                have hfc : freeCnt (cut p + o) = freeCnt (ρ.2.1.val + o) := by
                  dsimp [freeCnt]; simp [show (cut p + o) % 2 = (ρ.2.1.val + o) % 2 by omega]
                dsimp [idealAt]
                rw [if_pos (fun j hj => by
                  have hj' : (ρ.2.1.val + o + j.val) % 2 = 0 := by omega
                  rw [hfor_eq p hp j hj', hgood j hj']), hfc]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              unfold unifLaw
              simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hblk_card,
                Nat.cast_pow, Nat.cast_ofNat]
              have hbne : ((rowTerms N ρ).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
              field_simp
            rw [h_emp_eq, h_id_eq]
        unfold tvDist; rw [hsum_eq]
      rw [htv_eq]
      exact pinsker_ineq (marg P blk) unifLaw (marg_nonneg hP_nn blk)
        (fun _ => by unfold unifLaw; positivity) (by rw [sum_marg, hsumP])
        (by unfold unifLaw; simp)
    -- Bound ∑ (b_ρ / L) * rowKL ≤ 142 * h * N / L via KL subadditivity mod h.
    have hkl_sum : ∑ ro ∈ rowOffs', (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2) ≤
        142 * (h : ℝ) * (N : ℝ) / (L : ℝ) := by
      have hper_row (ρ : ShortSig) (hρ : ρ ∈ rows) :
          ∑ o ∈ (Finset.range ρ.1).filter (fun o => o + h ≤ ρ.1), rowKL ⟨ρ, o⟩ ≤
          (h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ) := by
        let f := fullFreeCount ρ
        let enc (p : ℕ) : Fin f → Fin 10 := fun k => ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
        let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image enc
        let P (g : Fin f → Fin 10) : ℝ := if g ∈ S then (1 : ℝ) / S.card else 0
        let blkOf (o : ℕ) : Finset (Fin f) := Finset.univ.filter fun k =>
          o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
        obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp hρ
        have hne : (rowTerms N ρ).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
        have henc_inj : Set.InjOn enc (rowTerms N ρ) := by
          intro p₁ h1 p₂ h2 heq
          apply same_word_index
          have hlen1 : (W p₁).length = ρ.1 := congrArg Prod.fst (Finset.mem_filter.mp h1).2
          have hlen2 : (W p₂).length = ρ.1 := congrArg Prod.fst (Finset.mem_filter.mp h2).2
          have hp1 : cut p₁ % 2 = ρ.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp h1).2
          have hp2 : cut p₂ % 2 = ρ.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp h2).2
          apply List.ext_getElem (hlen1.trans hlen2.symm)
          intro j hj1 hj2
          rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
          by_cases hf : (ρ.2.1.val + j) % 2 = 0
          · have m1 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h1).2
            have m2 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h2).2
            have g1 : (fullRowOf p₁).2.2.getD j 0 = (W p₁).getD j 0 := by
              dsimp [fullRowOf]; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                List.getElem_range, if_pos (by omega)]
            have g2 : (fullRowOf p₂).2.2.getD j 0 = (W p₂).getD j 0 := by
              dsimp [fullRowOf]; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                List.getElem_range, if_pos (by omega)]
            exact g1.symm.trans (m1.trans (m2.symm.trans g2))
          · have hodd : (ρ.2.1.val + j) % 2 = 1 := by omega
            have hk_lt : j / 2 < f := by
              have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) hodd
              dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
            have eq := congrArg Fin.val (congrFun heq ⟨j / 2, hk_lt⟩)
            dsimp [enc] at eq; rwa [eq_freePos_of_odd hodd] at eq
        have hScard : S.card = (rowTerms N ρ).card := Finset.card_image_of_injOn henc_inj
        have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (hScard ▸ hne.card_pos)
        have hP_nn : ∀ g, 0 ≤ P g := fun g => by dsimp [P]; split <;> positivity
        have hsumP : ∑ g, P g = 1 := by
          dsimp [P]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          field_simp
        have hkl_le : klDiv P unifLaw ≤ ((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ) := by
          have heq : klDiv P unifLaw = Real.log (((10 ^ f : ℕ) : ℝ) / (S.card : ℝ)) := by
            unfold klDiv unifLaw
            have hcard : (Fintype.card (Fin f → Fin 10) : ℝ) = ((10 ^ f : ℕ) : ℝ) := by
              simp
            rw [hcard]
            have hterm : ∀ g : Fin f → Fin 10,
                klTerm (P g) (1 / ((10 ^ f : ℕ) : ℝ)) =
                if g ∈ S then (1 / (S.card : ℝ)) * Real.log (((10 ^ f : ℕ) : ℝ) / (S.card : ℝ))
                else 0 := by
              intro g; by_cases hg : g ∈ S
              · simp only [klTerm, P, hg, ↓reduceIte, one_div_ne_zero hSpos.ne']
                congr 2; field_simp
              · simp [klTerm, P, hg]
            simp_rw [hterm]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
            field_simp
          rw [heq, hScard]
          have hbpos : (0 : ℝ) < (rowTerms N ρ).card := by exact_mod_cast hne.card_pos
          have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((10 ^ f : ℕ) : ℝ)) hbpos)
          linarith
        let offs := (Finset.range ρ.1).filter fun o => o + h ≤ ρ.1
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun o => o % h)
          (t := Finset.range h) (fun o _ => Finset.mem_range.mpr (Nat.mod_lt o (by omega)))]
        calc
          ∑ c ∈ Finset.range h, ∑ o ∈ offs.filter (fun o => o % h = c), rowKL ⟨ρ, o⟩
            ≤ ∑ _c ∈ Finset.range h, klDiv P unifLaw := by
              apply Finset.sum_le_sum; intro c _
              apply kl_subadditive (offs.filter fun o => o % h = c) blkOf _ P hP_nn hsumP
              intro o₁ ho₁ o₂ ho₂ hne_o
              change Disjoint (blkOf o₁) (blkOf o₂)
              rw [Finset.disjoint_left]; intro k hk1 hk2
              have h1m := (Finset.mem_filter.mp hk1).2
              have h2m := (Finset.mem_filter.mp hk2).2
              have hm1 := (Finset.mem_filter.mp ho₁).2
              have hm2 := (Finset.mem_filter.mp ho₂).2
              have hdiff : o₁ + h ≤ o₂ ∨ o₂ + h ≤ o₁ := by
                have d1 := Nat.div_add_mod o₁ h
                have d2 := Nat.div_add_mod o₂ h
                have hne_q : o₁ / h ≠ o₂ / h := by
                  intro hq; rw [hq, hm1] at d1; rw [hm2] at d2; omega
                rcases lt_or_gt_of_ne hne_q with hlt | hlt
                · left; have : h * (o₁ / h + 1) ≤ h * (o₂ / h) := Nat.mul_le_mul_left h hlt; linarith
                · right; have : h * (o₂ / h + 1) ≤ h * (o₁ / h) := Nat.mul_le_mul_left h hlt; linarith
              rcases hdiff with hd | hd <;> omega
          _ = (h : ℝ) * klDiv P unifLaw := by simp
          _ ≤ (h : ℝ) * (((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hkl_le (by positivity)
          _ = (h : ℝ) * ((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ) := by ring
      calc
        ∑ ro ∈ rowOffs', (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2)
          = (1 / (2 * (L : ℝ))) * ∑ ρ ∈ rows,
              ((rowTerms N ρ).card : ℝ) *
              ∑ o ∈ (Finset.range ρ.1).filter (fun o => o + h ≤ ρ.1), rowKL ⟨ρ, o⟩ := by
            rw [Finset.sum_sigma, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ρ _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro o _; ring
        _ ≤ (1 / (2 * (L : ℝ))) * ∑ ρ ∈ rows, (h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro ρ hρ
            obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp hρ
            have hbne : ((rowTerms N ρ).card : ℝ) ≠ 0 := by
              exact_mod_cast (Finset.Nonempty.card_pos ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩).ne'
            calc
              ((rowTerms N ρ).card : ℝ) * ∑ o ∈ (Finset.range ρ.1).filter (fun o => o + h ≤ ρ.1), rowKL ⟨ρ, o⟩
                ≤ ((rowTerms N ρ).card : ℝ) * ((h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hper_row ρ hρ) (by positivity)
              _ = (h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) := by field_simp
        _ = ((h : ℝ) / (2 * (L : ℝ))) * (∑ ρ ∈ rows, ((10 ^ fullFreeCount ρ : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ ((h : ℝ) / (2 * (L : ℝ))) * (284 * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast sum_full_row_env_le N
        _ = 142 * (h : ℝ) * (N : ℝ) / (L : ℝ) := by ring
    have hwt_sum : ∑ ro ∈ rowOffs', (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) ≤ 1 := by
      have hnat : ∑ ro ∈ rowOffs', (rowTerms N ro.1).card ≤ L := by
        calc
          ∑ ro ∈ rowOffs', (rowTerms N ro.1).card
            = ∑ ρ ∈ rows, ((Finset.range ρ.1).filter fun o => o + h ≤ ρ.1).card * (rowTerms N ρ).card := by
              rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro ρ _; simp
          _ ≤ ∑ ρ ∈ rows, ρ.1 * (rowTerms N ρ).card :=
              Finset.sum_le_sum fun ρ _ => Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
          _ = ∑ ρ ∈ rows, ∑ p ∈ rowTerms N ρ, (W p).length :=
              Finset.sum_congr rfl fun ρ _ => by
                have : ∑ p ∈ rowTerms N ρ, (W p).length = ∑ _p ∈ rowTerms N ρ, ρ.1 :=
                  Finset.sum_congr rfl fun p hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2
                rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ p ∈ Finset.range N, (W p).length := by
              change ∑ ρ ∈ rows, ∑ p ∈ (Finset.range N).filter (fun p => fullRowOf p = ρ), (W p).length = _
              rw [Finset.sum_fiberwise_of_maps_to (g := fullRowOf) (t := rows)
                (fun p hp => Finset.mem_image_of_mem _ hp)]
          _ = L := (cut_eq_sum_lengths N).symm
      rw [← Finset.sum_div]
      exact (div_le_one hLr).mpr (by exact_mod_cast hnat)
    have hkl_nn (ro : Σ _ρ : ShortSig, ℕ) (hro : ro ∈ rowOffs') : 0 ≤ rowKL ro := by
      let ρ := ro.1; let f := fullFreeCount ρ
      let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image fun p (k : Fin f) =>
        ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
      obtain ⟨p₀, hp₀, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro).1
      have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp₀, hp₀e⟩)⟩
      have hsumP : ∑ g : Fin f → Fin 10, (if g ∈ S then (1 : ℝ) / S.card else 0) = 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hSne.card_pos.ne'
        field_simp
      apply gibbs_ineq
      · intro w; exact marg_nonneg (fun g => by split <;> positivity) _ w
      · intro _; unfold unifLaw; positivity
      · rw [sum_marg, hsumP]
      · unfold unifLaw; simp
      · intro _ _; unfold unifLaw; positivity
    have hcs : (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
        ((rowTerms N ro.1).card : ℝ) * Real.sqrt (rowKL ro / 2) ≤
        Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) := by
      have hre : (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
          ((rowTerms N ro.1).card : ℝ) * Real.sqrt (rowKL ro / 2) =
          ∑ ro ∈ rowOffs',
            Real.sqrt (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) *
            Real.sqrt ((((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ro _
        conv_rhs => rw [Real.sqrt_mul (by positivity), ← mul_assoc,
          Real.mul_self_sqrt (by positivity)]
        ring
      rw [hre]
      calc
        ∑ ro ∈ rowOffs',
            Real.sqrt (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) *
            Real.sqrt ((((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2))
          ≤ Real.sqrt (∑ ro ∈ rowOffs', (Real.sqrt (((rowTerms N ro.1).card : ℝ) / (L : ℝ))) ^ 2) *
            Real.sqrt (∑ ro ∈ rowOffs', (Real.sqrt ((((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2))) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = Real.sqrt (∑ ro ∈ rowOffs', ((rowTerms N ro.1).card : ℝ) / (L : ℝ)) *
            Real.sqrt (∑ ro ∈ rowOffs', (((rowTerms N ro.1).card : ℝ) / (L : ℝ)) * (rowKL ro / 2)) := by
            congr 2
            · exact Finset.sum_congr rfl fun ro _ => Real.sq_sqrt (by positivity)
            · exact Finset.sum_congr rfl fun ro hro =>
                Real.sq_sqrt (mul_nonneg (by positivity) (div_nonneg (hkl_nn ro hro) (by norm_num)))
        _ ≤ Real.sqrt 1 * Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) :=
            mul_le_mul (Real.sqrt_le_sqrt hwt_sum) (Real.sqrt_le_sqrt hkl_sum)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) := by simp
    have hpin_sum : (1 / (L : ℝ)) * ∑ ro ∈ rowOffs',
        ((rowTerms N ro.1).card : ℝ) *
        tvDist
          (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, empAt (cut p + ro.2) u)
          (fun u => (1 / ((rowTerms N ro.1).card : ℝ)) * ∑ p ∈ rowTerms N ro.1, idealAt (cut p + ro.2) u) ≤
        Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ro hro =>
        mul_le_mul_of_nonneg_left (hrow_pinsker ro hro) (by positivity)) (by positivity)).trans hcs
    have hc_le : (1 / (L : ℝ)) * (crossPos.card : ℝ) ≤ ((h * N : ℕ) : ℝ) / (L : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcross_card) hLr.le
    exact htv_split.trans (add_le_add hc_le hpin_sum)
  -- Part 2: tvDist idealLaw unifLaw ≤ (1/2)*tv M' ((h+1)/2) + (1/2)*tv M' (h/2) + 2/L.
  let h0 := (h + 1) / 2
  let h1 := h / 2
  let evenU (u : Fin h → Fin 10) : Fin h0 → Fin 10 := fun j => u ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩
  let oddU (u : Fin h → Fin 10) : Fin h1 → Fin 10 := fun j => u ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩
  let targetLaw (u : Fin h → Fin 10) : ℝ :=
    (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h1) * empLaw M' h0 (evenU u) +
    (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h0) * empLaw M' h1 (oddU u)
  -- Equivalence splitting `Fin h → Fin 10` into `(evenU, oddU)`.
  let splitE : (Fin h → Fin 10) ≃ (Fin h0 → Fin 10) × (Fin h1 → Fin 10) :=
    { toFun := fun u => (evenU u, oddU u)
      invFun := fun p j =>
        if hj : j.val % 2 = 0 then p.1 ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
        else p.2 ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
      left_inv := fun u => by
        funext j; dsimp only; split
        · dsimp [evenU]; congr 1; exact Fin.ext (by dsimp only; omega)
        · dsimp [oddU]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        apply Prod.ext
        · funext j; dsimp [evenU]; rw [dif_pos (by omega)]; exact congrArg p.1 (Fin.ext (by dsimp only; omega))
        · funext j; dsimp [oddU]; rw [dif_neg (by omega)]; exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hpart2a : tvDist targetLaw unifLaw ≤ (1 / 2 : ℝ) * tv M' h0 + (1 / 2 : ℝ) * tv M' h1 := by
    unfold tvDist tv unifLaw
    have hhh : h0 + h1 = h := by dsimp [h0, h1]; omega
    have hcard_all : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h0 * (10 : ℝ) ^ h1 := by
      simp [← pow_add, hhh]
    have hcard0 : (Fintype.card (Fin h0 → Fin 10) : ℝ) = (10 : ℝ) ^ h0 := by
      simp
    have hcard1 : (Fintype.card (Fin h1 → Fin 10) : ℝ) = (10 : ℝ) ^ h1 := by
      simp
    calc
      (1 / 2 : ℝ) * ∑ u : Fin h → Fin 10, |targetLaw u - 1 / (Fintype.card (Fin h → Fin 10) : ℝ)|
        ≤ (1 / 2 : ℝ) * ∑ u : Fin h → Fin 10,
            ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h1) * |empLaw M' h0 (evenU u) - 1 / (10 : ℝ) ^ h0| +
             (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h0) * |empLaw M' h1 (oddU u) - 1 / (10 : ℝ) ^ h1|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro u _
          have heq : targetLaw u - 1 / (Fintype.card (Fin h → Fin 10) : ℝ) =
              (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h1) * (empLaw M' h0 (evenU u) - 1 / (10 : ℝ) ^ h0) +
              (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h0) * (empLaw M' h1 (oddU u) - 1 / (10 : ℝ) ^ h1) := by
            rw [hcard_all]; dsimp [targetLaw]; field_simp; ring
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_nonneg (by positivity)])
            (by rw [abs_mul, abs_of_nonneg (by positivity)]))
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ p : (Fin h0 → Fin 10) × (Fin h1 → Fin 10),
              (1 / (10 : ℝ) ^ h1) * |empLaw M' h0 p.1 - 1 / (10 : ℝ) ^ h0|) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ p : (Fin h0 → Fin 10) × (Fin h1 → Fin 10),
              (1 / (10 : ℝ) ^ h0) * |empLaw M' h1 p.2 - 1 / (10 : ℝ) ^ h1|) := by
          rw [Finset.sum_add_distrib]
          have hs0 := Fintype.sum_equiv splitE
            (fun u => (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h1) * |empLaw M' h0 (evenU u) - 1 / (10 : ℝ) ^ h0|)
            (fun p => (1 / 2 : ℝ) * ((1 / (10 : ℝ) ^ h1) * |empLaw M' h0 p.1 - 1 / (10 : ℝ) ^ h0|))
            (fun u => by dsimp [splitE]; ring)
          have hs1 := Fintype.sum_equiv splitE
            (fun u => (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ h0) * |empLaw M' h1 (oddU u) - 1 / (10 : ℝ) ^ h1|)
            (fun p => (1 / 2 : ℝ) * ((1 / (10 : ℝ) ^ h0) * |empLaw M' h1 p.2 - 1 / (10 : ℝ) ^ h1|))
            (fun u => by dsimp [splitE]; ring)
          rw [hs0, hs1, ← Finset.mul_sum (a := (1 / 2 : ℝ)), ← Finset.mul_sum (a := (1 / 2 : ℝ))]; ring
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ w : Fin h0 → Fin 10, |empLaw M' h0 w - 1 / (Fintype.card (Fin h0 → Fin 10) : ℝ)|) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ w : Fin h1 → Fin 10, |empLaw M' h1 w - 1 / (Fintype.card (Fin h1 → Fin 10) : ℝ)|) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hcard0, hcard1]
          have hA : ∑ w0 : Fin h0 → Fin 10, ∑ _w1 : Fin h1 → Fin 10,
              (1 / (10 : ℝ) ^ h1) * |empLaw M' h0 w0 - 1 / (10 : ℝ) ^ h0| =
              ∑ w0 : Fin h0 → Fin 10, |empLaw M' h0 w0 - 1 / (10 : ℝ) ^ h0| := by
            apply Finset.sum_congr rfl; intro w0 _
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
          have hB : ∑ _w0 : Fin h0 → Fin 10, ∑ w1 : Fin h1 → Fin 10,
              (1 / (10 : ℝ) ^ h0) * |empLaw M' h1 w1 - 1 / (10 : ℝ) ^ h1| =
              ∑ w1 : Fin h1 → Fin 10, |empLaw M' h1 w1 - 1 / (10 : ℝ) ^ h1| := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
            rw [← mul_assoc, mul_one_div_cancel (by positivity : (10 : ℝ) ^ h0 ≠ 0), one_mul]
          rw [hA, hB]
  have hpart2b : tvDist idealLaw targetLaw ≤ 2 / (L : ℝ) := by
    let eAt (z : ℕ) (u : Fin h → Fin 10) : ℝ :=
      if ∀ j : Fin h0, D (z + j.val) = (evenU u j).val then (1 / (10 : ℝ) ^ h1) else 0
    let oAt (z : ℕ) (u : Fin h → Fin 10) : ℝ :=
      if ∀ j : Fin h1, D (z + j.val) = (oddU u j).val then (1 / (10 : ℝ) ^ h0) else 0
    have hsum_eAt (z : ℕ) : ∑ u : Fin h → Fin 10, eAt z u = 1 := by
      have := Fintype.sum_equiv splitE (fun u => eAt z u)
        (fun p => if ∀ j : Fin h0, D (z + j.val) = (p.1 j).val then (1 / (10 : ℝ) ^ h1) else 0)
        (fun _ => rfl)
      rw [this, Fintype.sum_prod_type]
      have hinner : ∑ w0 : Fin h0 → Fin 10, ∑ _w1 : Fin h1 → Fin 10,
          (if ∀ j : Fin h0, D (z + j.val) = (w0 j).val then (1 / (10 : ℝ) ^ h1) else 0) =
          ∑ w0 : Fin h0 → Fin 10,
          (10 : ℝ) ^ h1 * (if ∀ j : Fin h0, D (z + j.val) = (w0 j).val then 1 / (10 : ℝ) ^ h1 else 0) :=
        Finset.sum_congr rfl fun _ _ => by simp
      rw [hinner]
      have hterm : ∀ w0 : Fin h0 → Fin 10,
          (10 : ℝ) ^ h1 * (if ∀ j : Fin h0, D (z + j.val) = (w0 j).val then 1 / (10 : ℝ) ^ h1 else 0) =
          if w0 = (fun j : Fin h0 => ⟨D (z + j.val), bounded _⟩) then 1 else 0 := by
        intro w0
        by_cases ha : ∀ j : Fin h0, D (z + j.val) = (w0 j).val
        · have hb : w0 = (fun j : Fin h0 => ⟨D (z + j.val), bounded _⟩) := by
            funext j; exact Fin.ext (ha j).symm
          rw [if_pos ha, if_pos hb]; field_simp
        · have hb : w0 ≠ (fun j : Fin h0 => ⟨D (z + j.val), bounded _⟩) := by
            intro heq; apply ha; intro j; exact (congrArg Fin.val (congrFun heq j)).symm
          rw [if_neg ha, if_neg hb]; ring
      rw [Finset.sum_congr rfl fun w0 _ => hterm w0]; simp
    have hsum_oAt (z : ℕ) : ∑ u : Fin h → Fin 10, oAt z u = 1 := by
      have := Fintype.sum_equiv splitE (fun u => oAt z u)
        (fun p => if ∀ j : Fin h1, D (z + j.val) = (p.2 j).val then (1 / (10 : ℝ) ^ h0) else 0)
        (fun _ => rfl)
      rw [this, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∑ w1 : Fin h1 → Fin 10, ∑ _w0 : Fin h0 → Fin 10,
          (if ∀ j : Fin h1, D (z + j.val) = (w1 j).val then (1 / (10 : ℝ) ^ h0) else 0) =
          ∑ w1 : Fin h1 → Fin 10,
          (10 : ℝ) ^ h0 * (if ∀ j : Fin h1, D (z + j.val) = (w1 j).val then 1 / (10 : ℝ) ^ h0 else 0) :=
        Finset.sum_congr rfl fun _ _ => by simp
      rw [hinner]
      have hterm : ∀ w1 : Fin h1 → Fin 10,
          (10 : ℝ) ^ h0 * (if ∀ j : Fin h1, D (z + j.val) = (w1 j).val then 1 / (10 : ℝ) ^ h0 else 0) =
          if w1 = (fun j : Fin h1 => ⟨D (z + j.val), bounded _⟩) then 1 else 0 := by
        intro w1
        by_cases ha : ∀ j : Fin h1, D (z + j.val) = (w1 j).val
        · have hb : w1 = (fun j : Fin h1 => ⟨D (z + j.val), bounded _⟩) := by
            funext j; exact Fin.ext (ha j).symm
          rw [if_pos ha, if_pos hb]; field_simp
        · have hb : w1 ≠ (fun j : Fin h1 => ⟨D (z + j.val), bounded _⟩) := by
            intro heq; apply ha; intro j; exact (congrArg Fin.val (congrFun heq j)).symm
          rw [if_neg ha, if_neg hb]; ring
      rw [Finset.sum_congr rfl fun w1 _ => hterm w1]; simp
    have hideal_split (u : Fin h → Fin 10) :
        idealLaw u =
          (1 / (L : ℝ)) * ∑ z ∈ Finset.range M', eAt z u +
          (1 / (L : ℝ)) * ∑ z ∈ Finset.range (L / 2), oAt (z + 1) u := by
      dsimp [idealLaw]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun y => y % 2 = 0), mul_add]
      congr 1
      · congr 1
        apply Finset.sum_bij (fun y _ => y / 2)
        · intro y hy; have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          exact Finset.mem_range.mpr (by dsimp [M']; omega)
        · intro y₁ h1 y₂ h2 heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          omega
        · intro z hz
          have := Finset.mem_range.mp hz
          refine ⟨2 * z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M'] at this; omega),
            by omega⟩, by omega⟩
        · intro y hy
          have hye : y % 2 = 0 := (Finset.mem_filter.mp hy).2
          dsimp [idealAt, eAt, freeCnt, evenU]
          rw [if_pos hye]
          congr 1
          apply propext; constructor
          · intro hall j
            have := hall ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩ (by dsimp only; omega)
            rw [← copied (y / 2 + j.val), show 2 * (y / 2 + j.val) = y + 2 * j.val by omega]
            exact this
          · intro hall j hj
            have hje : j.val % 2 = 0 := by omega
            have hd := hall ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
            rw [← copied (y / 2 + j.val / 2), show 2 * (y / 2 + j.val / 2) = y + j.val by omega] at hd
            rw [hd]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
      · congr 1
        apply Finset.sum_bij (fun y _ => y / 2)
        · intro y hy
          have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          have := (Finset.mem_filter.mp hy).2
          exact Finset.mem_range.mpr (by omega)
        · intro y₁ h1 y₂ h2 heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          omega
        · intro z hz
          have := Finset.mem_range.mp hz
          refine ⟨2 * z + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro y hy
          have hyo : y % 2 ≠ 0 := (Finset.mem_filter.mp hy).2
          dsimp [idealAt, oAt, freeCnt, oddU]
          rw [if_neg hyo]
          congr 1
          apply propext; constructor
          · intro hall j
            have := hall ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩ (by dsimp only; omega)
            rw [← copied (y / 2 + 1 + j.val), show 2 * (y / 2 + 1 + j.val) = y + (2 * j.val + 1) by omega]
            exact this
          · intro hall j hj
            have hd := hall ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
            rw [← copied (y / 2 + 1 + j.val / 2),
              show 2 * (y / 2 + 1 + j.val / 2) = y + j.val by omega] at hd
            rw [hd]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    have htarg_split (u : Fin h → Fin 10) :
        targetLaw u =
          (1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', eAt z u +
          (1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', oAt z u := by
      dsimp [targetLaw, empLaw, eAt, oAt]
      have hM'r : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'pos.ne'
      have he : ∑ z ∈ Finset.range M', (if ∀ j : Fin h0, D (z + j.val) = (evenU u j).val
          then (1 / (10 : ℝ) ^ h1) else 0) =
          (((Finset.range M').filter fun z => ∀ j : Fin h0, D (z + j.val) = (evenU u j).val).card : ℝ) *
          (1 / (10 : ℝ) ^ h1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have ho : ∑ z ∈ Finset.range M', (if ∀ j : Fin h1, D (z + j.val) = (oddU u j).val
          then (1 / (10 : ℝ) ^ h0) else 0) =
          (((Finset.range M').filter fun z => ∀ j : Fin h1, D (z + j.val) = (oddU u j).val).card : ℝ) *
          (1 / (10 : ℝ) ^ h0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [he, ho]; ring
    have hsum_e_eq : ∑ u : Fin h → Fin 10, ∑ z ∈ Finset.range M', eAt z u = (M' : ℝ) := by
      rw [Finset.sum_comm]; simp [hsum_eAt]
    have hsum_o_eq : ∑ u : Fin h → Fin 10, ∑ z ∈ Finset.range M', oAt z u = (M' : ℝ) := by
      rw [Finset.sum_comm]; simp [hsum_oAt]
    have hshift_bd : ∑ u : Fin h → Fin 10,
        |∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u| ≤ 2 := by
      have heq (u : Fin h → Fin 10) :
          ∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u =
          (if L % 2 = 0 then oAt M' u else 0) - oAt 0 u := by
        by_cases hev : L % 2 = 0
        · rw [if_pos hev]
          have h1 : L / 2 = M' := by dsimp [M']; omega
          rw [h1]
          have := Finset.sum_range_succ' (fun z => oAt z u) M'
          have := Finset.sum_range_succ (fun z => oAt z u) M'
          linarith
        · rw [if_neg hev]
          have h1 : M' = L / 2 + 1 := by dsimp [M']; omega
          rw [h1, Finset.sum_range_succ']; ring
      simp_rw [heq]
      calc
        ∑ u, |(if L % 2 = 0 then oAt M' u else 0) - oAt 0 u|
          ≤ ∑ u, (oAt M' u + oAt 0 u) := Finset.sum_le_sum fun u _ => by
            have ha : 0 ≤ oAt M' u := by dsimp [oAt]; split <;> positivity
            have hb : 0 ≤ oAt 0 u := by dsimp [oAt]; split <;> positivity
            exact (abs_sub _ _).trans (by
              split
              · rw [abs_of_nonneg ha, abs_of_nonneg hb]
              · rw [abs_zero, abs_of_nonneg hb]; linarith)
        _ = 2 := by rw [Finset.sum_add_distrib, hsum_oAt, hsum_oAt]; norm_num
    have hcoeff : |1 / (L : ℝ) - 1 / (2 * (M' : ℝ))| * (M' : ℝ) ≤ 1 / (2 * (L : ℝ)) := by
      have hM'r : (0 : ℝ) < M' := by exact_mod_cast hM'pos
      have hsub : |(2 * (M' : ℝ) - (L : ℝ))| ≤ 1 := by
        have h1 : L ≤ 2 * M' := by dsimp [M']; omega
        have h2 : 2 * M' ≤ L + 1 := by dsimp [M']; omega
        have h1' : (L : ℝ) ≤ 2 * M' := by exact_mod_cast h1
        have h2' : 2 * (M' : ℝ) ≤ L + 1 := by exact_mod_cast h2
        rw [abs_of_nonneg (by linarith)]; linarith
      have : |1 / (L : ℝ) - 1 / (2 * (M' : ℝ))| * (M' : ℝ) =
          |2 * (M' : ℝ) - L| / (2 * (L : ℝ)) := by
        rw [show 1 / (L : ℝ) - 1 / (2 * (M' : ℝ)) = (2 * (M' : ℝ) - L) / (2 * (M' : ℝ) * L) by
          field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M' : ℝ) * L)]
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hsub (by positivity)
    unfold tvDist
    calc
      (1 / 2 : ℝ) * ∑ u, |idealLaw u - targetLaw u|
        ≤ (1 / 2 : ℝ) * ∑ u,
            (|1 / (L : ℝ) - 1 / (2 * (M' : ℝ))| * ∑ z ∈ Finset.range M', eAt z u +
             (1 / (L : ℝ)) * |∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u| +
             |1 / (L : ℝ) - 1 / (2 * (M' : ℝ))| * ∑ z ∈ Finset.range M', oAt z u) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro u _
          rw [hideal_split u, htarg_split u]
          have hre : ((1 / (L : ℝ)) * ∑ z ∈ Finset.range M', eAt z u +
              (1 / (L : ℝ)) * ∑ z ∈ Finset.range (L / 2), oAt (z + 1) u) -
              ((1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', eAt z u +
              (1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', oAt z u) =
              (1 / (L : ℝ) - 1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', eAt z u +
              (1 / (L : ℝ)) * (∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u) +
              (1 / (L : ℝ) - 1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', oAt z u := by ring
          rw [hre]
          have hnnE : 0 ≤ ∑ z ∈ Finset.range M', eAt z u :=
            Finset.sum_nonneg fun z _ => by dsimp [eAt]; split <;> positivity
          have hnnO : 0 ≤ ∑ z ∈ Finset.range M', oAt z u :=
            Finset.sum_nonneg fun z _ => by dsimp [oAt]; split <;> positivity
          have ha1 := abs_add_le
            ((1 / (L : ℝ) - 1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', eAt z u +
             (1 / (L : ℝ)) * (∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u))
            ((1 / (L : ℝ) - 1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', oAt z u)
          have ha2 := abs_add_le
            ((1 / (L : ℝ) - 1 / (2 * (M' : ℝ))) * ∑ z ∈ Finset.range M', eAt z u)
            ((1 / (L : ℝ)) * (∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u))
          rw [abs_mul, abs_of_nonneg hnnO] at ha1
          rw [abs_mul, abs_of_nonneg hnnE, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity)] at ha2
          linarith
      _ = (1 / 2 : ℝ) * (2 * (|1 / (L : ℝ) - 1 / (2 * (M' : ℝ))| * (M' : ℝ)) +
            (1 / (L : ℝ)) * ∑ u, |∑ z ∈ Finset.range (L / 2), oAt (z + 1) u - ∑ z ∈ Finset.range M', oAt z u|) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hsum_e_eq, hsum_o_eq]; ring
      _ ≤ (1 / 2 : ℝ) * (2 * (1 / (2 * (L : ℝ))) + (1 / (L : ℝ)) * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hshift_bd (by positivity))
      _ = 3 / (2 * (L : ℝ)) := by ring
      _ ≤ 2 / (L : ℝ) := by
          have : 3 / (2 * (L : ℝ)) = (3 / 2 : ℝ) / L := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hLr.le
  unfold tv at *
  dsimp only [h0, h1] at hpart2a
  linarith [tvDist_triangle (empLaw L h) idealLaw unifLaw,
    tvDist_triangle idealLaw targetLaw unifLaw, hpart1, hpart2a, hpart2b]

/-- Main quantitative TV-distance normality theorem (note 2663323):
for all `M ≥ 2` and `h ≥ 1`, `tv M h ≤ 800 * √(h / log₂ M)`. -/
theorem tv_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    tv M h ≤ 800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
  induction M using Nat.strong_induction_on generalizing h with
  | h M ih =>
    have hlogM_pos : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < M by omega))
    -- Base case: M < 2^20 or h ≥ log₂ M.
    by_cases hbase : M < 2 ^ 20
    · have hlog_le : Real.logb 2 (M : ℝ) ≤ 20 := by
        have hlt : (M : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by exact_mod_cast hbase.le
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
        simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
      have hsq : (1 / 20 : ℝ) ≤ (h : ℝ) / Real.logb 2 (M : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlogM_pos]
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        nlinarith
      have htv1 := tv_le_one (by omega : 0 < M) h
      have hrt : (1 / 5 : ℝ) ≤ Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      linarith
    by_cases hh_big : Real.logb 2 (M : ℝ) ≤ (h : ℝ)
    · have hge1 : 1 ≤ (h : ℝ) / Real.logb 2 (M : ℝ) := (one_le_div hlogM_pos).mpr hh_big
      have hrt : 1 ≤ Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      linarith [tv_le_one (by omega : 0 < M) h]
    push Not at hbase hh_big
    -- Choose `N` with `cut (N - 1) < M ≤ cut N`.
    obtain ⟨k, hlo, hhi⟩ := locate (M - 1)
    let N := k + 1
    let L := cut N
    let M' := (L + 1) / 2
    have hML : M ≤ L := by dsimp [L, N]; omega
    have hLM_gap : L - M ≤ (W k).length := by
      have : L = cut k + (W k).length := add k
      omega
    have hN_ge : 2 ^ 16 ≤ N := by
      by_contra! hlt
      have hlog : Nat.log 10 N ≤ 4 :=
        Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega : N < 10 ^ 5))
      have := cut_le_two_log10 N
      have hL_lt : L < 2 ^ 20 := by
        dsimp [L]; nlinarith
      omega
    have hL_ge : 2 ^ 20 ≤ L := hbase.trans hML
    have hN_le_L : N ≤ L := longer_tape N
    have hLr : (0 : ℝ) < L := by positivity
    have hlogL_ge : 20 ≤ Real.logb 2 (L : ℝ) := by
      have : (2 : ℝ) ^ (20 : ℕ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hlogM_ge : 20 ≤ Real.logb 2 (M : ℝ) := by
      have : (2 : ℝ) ^ (20 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hbase
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hlogML : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (L : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hML)
    have hratio : (N : ℝ) / (L : ℝ) ≤ 32 / Real.logb 2 (L : ℝ) := by
      rw [div_le_div_iff₀ hLr (by linarith)]
      exact cut_mul_log2_le hN_ge
    -- Notice `M' < M`!
    -- Wait: what if `L` is slightly larger than `2 * M`? Then `M' ≥ M`!
    -- Since `L - M ≤ (W k).length ≤ 2 * log₁₀ N + 5 ≤ M / 2`, we have `L ≤ 3 * M / 2`, so `M' < M`!
    have hgap_small : L - M ≤ 2 * Nat.log 10 L + 5 := by
      have h1 := term_len_le_two_log10_of_lt (p := k) (N := N) (by dsimp [N]; omega)
      have h2 := Nat.log_mono_right (b := 10) hN_le_L
      omega
    have hgap_half : 2 * (L - M) + 2 ≤ M := by
      have hlogL_div : 2 * Nat.log 10 L + 5 ≤ L / 100 := by
        have h6 : 6 ≤ Nat.log 10 L := Nat.le_log_of_pow_le (by decide) (by omega)
        have hpow : ∀ m : ℕ, 6 ≤ m → 100 * (2 * m + 5) ≤ 10 ^ m := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [pow_succ]; omega
        have h1 := hpow (Nat.log 10 L) h6
        have h2 := Nat.pow_log_le_self 10 (by omega : L ≠ 0)
        omega
      omega
    have hM'_lt : M' < M := by dsimp [M']; omega
    have hM'_ge : M / 2 ≤ M' := by dsimp [M']; omega
    have hM'_ge2 : 2 ≤ M' := by omega
    have hlogM'_ge : (9 / 10 : ℝ) * Real.logb 2 (M : ℝ) ≤ Real.logb 2 (M' : ℝ) := by
      have hhalf : (M : ℝ) / 2 ≤ (M' : ℝ) := by
        have : M ≤ 2 * M' := by dsimp [M']; omega
        have : (M : ℝ) ≤ 2 * (M' : ℝ) := by exact_mod_cast this
        linarith
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hhalf
      rw [Real.logb_div (by positivity) (by norm_num),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
      linarith
    have hlogM'_pos : 0 < Real.logb 2 (M' : ℝ) := by linarith
    -- Induction hypothesis on `(M', (h + 1) / 2)` and `(M', h / 2)`.
    have hrec0 : tv M' ((h + 1) / 2) ≤
        800 * Real.sqrt ((((h + 1) / 2 : ℕ) : ℝ) / Real.logb 2 (M' : ℝ)) :=
      ih M' hM'_lt hM'_ge2 (by omega)
    have hrec1 : tv M' (h / 2) ≤
        800 * Real.sqrt (((h / 2 : ℕ) : ℝ) / Real.logb 2 (M' : ℝ)) := by
      by_cases hh1 : h = 1
      · subst hh1; simp [tv_zero_right (by omega : 0 < M')]
      · exact ih M' hM'_lt hM'_ge2 (by omega)
    have hshrink :
        (1 / 2 : ℝ) * Real.sqrt ((((h + 1) / 2 : ℕ) : ℝ) / Real.logb 2 (M' : ℝ)) +
        (1 / 2 : ℝ) * Real.sqrt (((h / 2 : ℕ) : ℝ) / Real.logb 2 (M' : ℝ)) ≤
        (85 / 100 : ℝ) * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
      have hsum_h : (((h + 1) / 2 : ℕ) : ℝ) + ((h / 2 : ℕ) : ℝ) = (h : ℝ) := by
        exact_mod_cast (show (h + 1) / 2 + h / 2 = h by omega)
      have havg : (1 / 2 : ℝ) * Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) +
          (1 / 2 : ℝ) * Real.sqrt ((h / 2 : ℕ) : ℝ) ≤ (8 / 10 : ℝ) * Real.sqrt (h : ℝ) := by
        by_cases hh1 : h = 1
        · subst hh1; norm_num
        · have hge2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 2 ≤ h by omega)
          have hsq1 : (((h + 1) / 2 : ℕ) : ℝ) ≤ (h : ℝ) / 2 + 1 / 2 := by
            have : 2 * ((h + 1) / 2) ≤ h + 1 := by omega
            have : 2 * (((h + 1) / 2 : ℕ) : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hsq2 : ((h / 2 : ℕ) : ℝ) ≤ (h : ℝ) / 2 := by
            have : 2 * (h / 2) ≤ h := by omega
            have : 2 * ((h / 2 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
            linarith
          -- AM-QM: ((√a + √b) / 2)^2 ≤ (a + b) / 2 = h / 2!
          have hsq_le : ((1 / 2 : ℝ) * Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) +
              (1 / 2 : ℝ) * Real.sqrt ((h / 2 : ℕ) : ℝ)) ^ 2 ≤
              ((8 / 10 : ℝ) * Real.sqrt (h : ℝ)) ^ 2 := by
            have ha := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((h + 1) / 2 : ℕ))
            have hb := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (h / 2 : ℕ))
            have hc := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (h : ℝ))
            have ham := sq_nonneg (Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) - Real.sqrt ((h / 2 : ℕ) : ℝ))
            have h1 : ((1 / 2 : ℝ) * Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) +
                (1 / 2 : ℝ) * Real.sqrt ((h / 2 : ℕ) : ℝ)) ^ 2 +
                (1 / 4 : ℝ) * (Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) - Real.sqrt ((h / 2 : ℕ) : ℝ)) ^ 2 =
                (1 / 2 : ℝ) * ((Real.sqrt (((h + 1) / 2 : ℕ) : ℝ)) ^ 2 + (Real.sqrt ((h / 2 : ℕ) : ℝ)) ^ 2) := by ring
            have h2 : ((8 / 10 : ℝ) * Real.sqrt (h : ℝ)) ^ 2 = (64 / 100 : ℝ) * (Real.sqrt (h : ℝ)) ^ 2 := by ring
            linarith [ha, hb, hc, ham, h1, h2]
          exact le_of_sq_le_sq hsq_le (by positivity)
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
      have hden : Real.sqrt ((9 / 10 : ℝ) * Real.logb 2 (M : ℝ)) ≤ Real.sqrt (Real.logb 2 (M' : ℝ)) :=
        Real.sqrt_le_sqrt hlogM'_ge
      have hconst : (8 / 10 : ℝ) / Real.sqrt (9 / 10 : ℝ) ≤ (85 / 100 : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq : ((8 / 10 : ℝ)) ^ 2 ≤ ((85 / 100 : ℝ) * Real.sqrt (9 / 10 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      have hr1 : (1 / 2 : ℝ) * (Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) / Real.sqrt (Real.logb 2 (M' : ℝ))) +
          (1 / 2 : ℝ) * (Real.sqrt ((h / 2 : ℕ) : ℝ) / Real.sqrt (Real.logb 2 (M' : ℝ))) =
          ((1 / 2 : ℝ) * Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) +
           (1 / 2 : ℝ) * Real.sqrt ((h / 2 : ℕ) : ℝ)) / Real.sqrt (Real.logb 2 (M' : ℝ)) := by ring
      rw [hr1]
      calc
        ((1 / 2 : ℝ) * Real.sqrt (((h + 1) / 2 : ℕ) : ℝ) +
          (1 / 2 : ℝ) * Real.sqrt ((h / 2 : ℕ) : ℝ)) / Real.sqrt (Real.logb 2 (M' : ℝ))
          ≤ ((8 / 10 : ℝ) * Real.sqrt (h : ℝ)) / Real.sqrt ((9 / 10 : ℝ) * Real.logb 2 (M : ℝ)) :=
            div_le_div₀ (by positivity) havg (Real.sqrt_pos.mpr (by positivity)) hden
        _ = ((8 / 10 : ℝ) / Real.sqrt (9 / 10 : ℝ)) * (Real.sqrt (h : ℝ) / Real.sqrt (Real.logb 2 (M : ℝ))) := by
            rw [Real.sqrt_mul (by norm_num)]; ring
        _ ≤ (85 / 100 : ℝ) * (Real.sqrt (h : ℝ) / Real.sqrt (Real.logb 2 (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
    -- Bound each error term by a constant multiple of `√(h / log₂ M)`.
    set s := Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hlogM_le_sL : 1 / (L : ℝ) ≤ s / 4 := by
      have hsq : (4 / (L : ℝ)) ^ 2 ≤ (h : ℝ) / Real.logb 2 (M : ℝ) := by
        have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
        have hlog_le_L : Real.logb 2 (M : ℝ) ≤ L := by
          have : (M : ℝ) ≤ 2 ^ L := by
            calc (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
              _ ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
          simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
        rw [div_pow, div_le_div_iff₀ (by positivity) hlogM_pos]
        have h16L : (4 : ℝ) ^ 2 * Real.logb 2 (M : ℝ) ≤ (16 : ℝ) * (L : ℝ) := by
          have h4sq : (4 : ℝ) ^ 2 = 16 := by norm_num
          rw [h4sq]; exact mul_le_mul_of_nonneg_left hlog_le_L (by norm_num)
        have hL2 : (16 : ℝ) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
          have hLbig : (16 : ℝ) ≤ (L : ℝ) := by
            have : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL_ge
            norm_num at this; linarith
          rw [sq]; exact mul_le_mul_of_nonneg_right hLbig hLr.le
        have hL2h : (L : ℝ) ^ 2 ≤ (h : ℝ) * (L : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
        linarith
      have h4 : 4 / (L : ℝ) ≤ s := (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
      rw [show (4 : ℝ) / (L : ℝ) = 4 * (1 / (L : ℝ)) by ring] at h4
      linarith
    have herr_gap : ((L - M : ℕ) : ℝ) / (L : ℝ) ≤ s := by
      have hgl : ((L - M : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) := by
        have hnat : (L - M : ℕ) ≤ 2 * Nat.log 10 L + 5 := hgap_small
        have h1 : (2 : ℝ) ^ (2 * Nat.log 10 L + 5) ≤ (L : ℝ) := by
          have hpow10 : (10 : ℕ) ^ Nat.log 10 L ≤ L := Nat.pow_log_le_self 10 (by omega)
          have h2le10 : (2 : ℕ) ^ (2 * Nat.log 10 L + 5) ≤ 32 * 4 ^ Nat.log 10 L := by
            rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, show (2 : ℕ) ^ 5 = 32 by norm_num, mul_comm]
          have h6 : 6 ≤ Nat.log 10 L := Nat.le_log_of_pow_le (by decide) (by omega)
          have h4le_gen : ∀ m, 6 ≤ m → 32 * 4 ^ m ≤ 10 ^ m := by
            intro m hm; induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m _ ih => rw [pow_succ, pow_succ]; omega
          have h4le : 32 * 4 ^ Nat.log 10 L ≤ 10 ^ Nat.log 10 L := h4le_gen (Nat.log 10 L) h6
          exact_mod_cast (h2le10.trans h4le).trans hpow10
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
        have hnat' : ((L - M : ℕ) : ℝ) ≤ ((2 * Nat.log 10 L + 5 : ℕ) : ℝ) := by exact_mod_cast hnat
        exact hnat'.trans h2
      have hsq : (Real.logb 2 (L : ℝ) / (L : ℝ)) ^ 2 ≤ (h : ℝ) / Real.logb 2 (M : ℝ) := by
        have hcube : (Real.logb 2 (L : ℝ)) ^ 3 ≤ (L : ℝ) ^ 2 := by
          -- Wait: since `L ≥ 2^20`, `(log₂ L)^3 ≤ L^2` holds because `log₂ L ≤ L^(1/2)`!
          have hrt : Real.logb 2 (L : ℝ) ≤ (L : ℝ) ^ ((1 / 2 : ℝ)) := by
            have : Real.logb 2 (L : ℝ) ≤ Real.sqrt (L : ℝ) := by
              -- Use `x ≤ 2^x`: `log₂ (√L) ≤ √L / 2`!
              have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
                have := Real.log_two_gt_d9; linarith
              have hl : Real.logb 2 (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) / Real.log 2 := by
                unfold Real.logb
                rw [Real.log_sqrt (by positivity)]; ring
              have hlog_le : Real.log (Real.sqrt (L : ℝ)) ≤ Real.sqrt (L : ℝ) / 4 := by
                have hpos_r : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by positivity)
                have h1 := Real.log_le_sub_one_of_pos (div_pos hpos_r (by norm_num : (0 : ℝ) < 16))
                rw [Real.log_div hpos_r.ne' (by norm_num)] at h1
                have hlog16 : Real.log 16 ≤ 4 * (Real.log 2) := by
                  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
                have hge1024 : (1024 : ℝ) ≤ Real.sqrt (L : ℝ) := by
                  rw [Real.le_sqrt (by norm_num) (by positivity)]
                  have : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL_ge
                  norm_num at this ⊢; linarith
                linarith [Real.log_two_lt_d9]
              rw [hl]; rw [div_le_iff₀ (Real.log_pos (by norm_num))]
              have h2a : 2 * Real.log (Real.sqrt (L : ℝ)) ≤ Real.sqrt (L : ℝ) / 2 := by linarith
              have h2b : Real.sqrt (L : ℝ) / 2 ≤ Real.sqrt (L : ℝ) * Real.log 2 := by
                have := mul_le_mul_of_nonneg_left hln2 (Real.sqrt_nonneg (L : ℝ)); linarith
              linarith
            rwa [Real.sqrt_eq_rpow] at this
          have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.logb 2 (L : ℝ)) hrt 3
          have hrhs : ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 3 ≤ (L : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ L by omega))
            norm_num
          exact hpow.trans hrhs
        have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
        rw [div_pow, div_le_div_iff₀ (by positivity) hlogM_pos]
        calc (Real.logb 2 (L : ℝ)) ^ 2 * Real.logb 2 (M : ℝ)
            ≤ (Real.logb 2 (L : ℝ)) ^ 2 * Real.logb 2 (L : ℝ) :=
              mul_le_mul_of_nonneg_left hlogML (sq_nonneg _)
          _ = (Real.logb 2 (L : ℝ)) ^ 3 := by ring
          _ ≤ (L : ℝ) ^ 2 := hcube
          _ ≤ (h : ℝ) * (L : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      calc
        ((L - M : ℕ) : ℝ) / (L : ℝ) ≤ Real.logb 2 (L : ℝ) / (L : ℝ) :=
          div_le_div_of_nonneg_right hgl hLr.le
        _ ≤ s := (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    have herr_cross : ((h * N : ℕ) : ℝ) / (L : ℝ) ≤ 32 * s := by
      have h1 : ((h * N : ℕ) : ℝ) / (L : ℝ) ≤ 32 * ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
        rw [Nat.cast_mul, mul_div_assoc]
        calc
          (h : ℝ) * ((N : ℝ) / (L : ℝ)) ≤ (h : ℝ) * (32 / Real.logb 2 (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ ≤ (h : ℝ) * (32 / Real.logb 2 (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hlogM_pos hlogML) (by positivity)
          _ = 32 * ((h : ℝ) / Real.logb 2 (M : ℝ)) := by ring
      have hle1 : (h : ℝ) / Real.logb 2 (M : ℝ) ≤ 1 := (div_le_one hlogM_pos).mpr hh_big.le
      have hsq : (h : ℝ) / Real.logb 2 (M : ℝ) ≤ s := by
        have := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (h : ℝ) / Real.logb 2 (M : ℝ))
        rw [Real.le_sqrt (by positivity) (by positivity)]; linarith
      linarith
    have herr_kl : Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ)) ≤ 68 * s := by
      have h1 : 142 * (h : ℝ) * (N : ℝ) / (L : ℝ) ≤ (68 : ℝ) ^ 2 * ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
        rw [mul_div_assoc]
        calc
          142 * (h : ℝ) * ((N : ℝ) / (L : ℝ))
            ≤ 142 * (h : ℝ) * (32 / Real.logb 2 (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ ≤ 142 * (h : ℝ) * (32 / Real.logb 2 (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hlogM_pos hlogML) (by positivity)
          _ = 4544 * ((h : ℝ) / Real.logb 2 (M : ℝ)) := by ring
          _ ≤ (68 : ℝ) ^ 2 * ((h : ℝ) / Real.logb 2 (M : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc
        Real.sqrt (142 * (h : ℝ) * (N : ℝ) / (L : ℝ))
          ≤ Real.sqrt ((68 : ℝ) ^ 2 * ((h : ℝ) / Real.logb 2 (M : ℝ))) := Real.sqrt_le_sqrt h1
        _ = 68 * s := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hstep1 := tv_enlarge (by omega : 0 < M) hML h
    have hstep2 := tv_cut_step (N := N) (h := h) (by omega) hh
    dsimp only at hstep2
    dsimp only [L, M'] at hstep1 hrec0 hrec1 hshrink hlogM_le_sL herr_gap herr_cross herr_kl
    have h2L : (2 : ℝ) / (cut N : ℝ) ≤ s / 2 := by
      rw [show (2 : ℝ) / (cut N : ℝ) = 2 * (1 / (cut N : ℝ)) by ring]
      linarith [hlogM_le_sL]
    linarith [hstep1, hstep2, hrec0, hrec1, hshrink, herr_gap, herr_cross, herr_kl, h2L]

end
end Suffix303
#print axioms Suffix303.gibbs_ineq
#print axioms Suffix303.pinsker_ineq
#print axioms Suffix303.kl_subadditive
#print axioms Suffix303.sum_full_row_env_le
#print axioms Suffix303.cut_mul_log2_le
#print axioms Suffix303.tv_bound
