import TVNormality
/-!
# Quantitative KL-Divergence Normality & Entropy Rate for OEIS A303462

Strengthens `TVNormality.lean` (`tv M h ≤ 800 * √(h / log₂ M)`) to a direct
**Kullback-Leibler divergence** / **Shannon entropy redundancy** upper bound:

* `kl M h := klDiv (empLaw M h) unifLaw = h * log 10 - H(empLaw M h)`
* `klDiv_convex_sum`: convexity of `P ↦ klDiv P Q` on finite probability mixtures.
* `klDiv_prod_chain_rule` & `klDiv_joint_mixture_bound`: exact chain rule on `α × β`
  combined with conditional-fiber convexity.
* `klDiv_subset_drop` & `klDiv_subset_add`: exact perturbation bounds for `empLawOn S h`
  under removing/adding boundary positions (the drop bound uses monotonicity of `n ↦ n log n`
  on `ℕ` and has zero dependence on `h`).
* `kl_cut_step`: one-step KL recursion at `L = cut N` WITHOUT Pinsker or Cauchy-Schwarz,
  directly combining forced-digit recursion with row-KL subadditivity.
* `kl_bound`: for all `M ≥ 2` and `h ≥ 1`,
  `kl M h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)`.
* Corollaries:
  - `shannon_entropy_lower`: `shannonEnt (empLaw M h) ≥ h * log 10 - 25000 * h^2 / log₂ M`.
  - `missing_blocks_kl_bound`: the fraction of unseen `h`-digit blocks in `D[0, M)` is at most
    `25000 * h^2 / log₂ M` (quadratically sharper in `log₂ M` than `TVNormality` for fixed `h`).
  - `event_kl_bound`: binary KL data-processing inequality for arbitrary block events `E`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- KL divergence (redundancy) of the empirical length-`h` block distribution on `[0, M)`
against the uniform distribution on `Fin h → Fin 10`. -/
def kl (M h : ℕ) : ℝ := klDiv (empLaw M h) unifLaw

/-- Shannon entropy `- ∑ x, P x * log (P x)` of a finite distribution `P`. -/
def shannonEnt {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  - ∑ x : α, if P x = 0 then 0 else P x * Real.log (P x)

/-- Empirical length-`h` block distribution over an arbitrary finite set of positions `S`. -/
def empLawOn (S : Finset ℕ) (h : ℕ) (u : Fin h → Fin 10) : ℝ :=
  (((S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) / (S.card : ℝ)

theorem empLawOn_range (M h : ℕ) : empLawOn (Finset.range M) h = empLaw M h := by
  funext u; unfold empLawOn empLaw; rw [Finset.card_range]

theorem empLawOn_nonneg (S : Finset ℕ) (h : ℕ) (u : Fin h → Fin 10) :
    0 ≤ empLawOn S h u := by
  unfold empLawOn; positivity

theorem sum_empLawOn {S : Finset ℕ} (hS : S.Nonempty) (h : ℕ) :
    ∑ u : Fin h → Fin 10, empLawOn S h u = 1 := by
  unfold empLawOn
  rw [← Finset.sum_div]
  have htot : ∑ u : Fin h → Fin 10,
      (S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card = S.card := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := (Finset.univ : Finset (Fin h → Fin 10)))
      (f := fun y (j : Fin h) => ⟨D (y + j.val), bounded _⟩)
      (fun _ _ => Finset.mem_univ _)
    conv_rhs => rw [this]
    apply Finset.sum_congr rfl; intro u _
    congr 1; ext y; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
  have hSc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [show (∑ u : Fin h → Fin 10,
      ((S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ)) =
      (S.card : ℝ) by exact_mod_cast htot, div_self hSc]

/-! ## General KL divergence & Shannon entropy primitives -/

theorem klDiv_unif_eq_sub_shannonEnt {α : Type*} [Fintype α] [Nonempty α] (P : α → ℝ)
    (hsumP : ∑ x, P x = 1) :
    klDiv P unifLaw = Real.log (Fintype.card α : ℝ) - shannonEnt P := by
  rw [klDiv_unif_eq P hsumP]; unfold shannonEnt; ring

theorem shannonEnt_nonneg {α : Type*} [Fintype α] (P : α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hsumP : ∑ x, P x = 1) :
    0 ≤ shannonEnt P := by
  unfold shannonEnt
  rw [neg_nonneg]
  apply Finset.sum_nonpos; intro x _
  by_cases hpx : P x = 0
  · simp [hpx]
  · simp only [hpx, ↓reduceIte]
    have hpos : 0 < P x := lt_of_le_of_ne (hP x) (Ne.symm hpx)
    have hle1 : P x ≤ 1 := by
      have := Finset.single_le_sum (fun y _ => hP y) (Finset.mem_univ x)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)

theorem klDiv_unif_le_log_card {α : Type*} [Fintype α] [Nonempty α] (P : α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hsumP : ∑ x, P x = 1) :
    klDiv P unifLaw ≤ Real.log (Fintype.card α : ℝ) := by
  rw [klDiv_unif_eq_sub_shannonEnt P hsumP]
  linarith [shannonEnt_nonneg P hP hsumP]

theorem klDiv_unif_le_h_log10 {h : ℕ} (P : (Fin h → Fin 10) → ℝ)
    (hP : ∀ u, 0 ≤ P u) (hsumP : ∑ u, P u = 1) :
    klDiv P unifLaw ≤ (h : ℝ) * Real.log 10 := by
  have h1 := klDiv_unif_le_log_card P hP hsumP
  have hc : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
  rw [hc, Real.log_pow] at h1
  exact h1

theorem kl_zero_right {M : ℕ} (hM : 0 < M) : kl M 0 = 0 := by
  unfold kl
  have hle := klDiv_unif_le_h_log10 (empLaw M 0) (empLaw_nonneg M 0) (sum_empLaw hM 0)
  have hge : 0 ≤ klDiv (empLaw M 0) unifLaw :=
    gibbs_ineq _ _ (empLaw_nonneg M 0) (fun _ => by unfold unifLaw; positivity)
      (sum_empLaw hM 0) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
  simp only [Nat.cast_zero, zero_mul] at hle
  linarith

/-- Convexity of `P ↦ klDiv P Q` over any finite weighted mixture. -/
theorem klDiv_convex_sum {α ι : Type*} [Fintype α] (I : Finset ι) (w : ι → ℝ)
    (P : ι → α → ℝ) (Q : α → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsumw : ∑ i ∈ I, w i = 1)
    (hP : ∀ i ∈ I, ∀ x, 0 ≤ P i x) (hQ : ∀ x, 0 < Q x) :
    klDiv (fun x => ∑ i ∈ I, w i * P i x) Q ≤ ∑ i ∈ I, w i * klDiv (P i) Q := by
  unfold klDiv
  rw [Finset.sum_congr rfl fun i _ => Finset.mul_sum .., Finset.sum_comm]
  apply Finset.sum_le_sum; intro x _
  let Pbar := ∑ i ∈ I, w i * P i x
  change klTerm Pbar (Q x) ≤ ∑ i ∈ I, w i * klTerm (P i x) (Q x)
  by_cases hbar : Pbar = 0
  · simp only [klTerm, hbar, ↓reduceIte]
    have hzero : ∀ i ∈ I, w i * P i x = 0 := fun i hi => by
      have hnn : ∀ j ∈ I, 0 ≤ w j * P j x := fun j hj => mul_nonneg (hw j hj) (hP j hj x)
      exact le_antisymm (le_of_le_of_eq (Finset.single_le_sum hnn hi) hbar) (hnn i hi)
    have hterm0 : ∀ i ∈ I, w i * (if P i x = 0 then 0 else P i x * Real.log (P i x / Q x)) = 0 := by
      intro i hi
      rcases mul_eq_zero.mp (hzero i hi) with hwi | hpi
      · simp [hwi]
      · simp [hpi]
    rw [Finset.sum_eq_zero hterm0]
  · have hbar_pos : 0 < Pbar :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hP i hi x)) (Ne.symm hbar)
    have hstep : ∀ i ∈ I,
        w i * P i x - w i * Pbar ≤
        w i * klTerm (P i x) (Q x) - (w i * P i x) * Real.log (Pbar / Q x) := by
      intro i hi
      by_cases hpi : P i x = 0
      · simp only [klTerm, hpi, ↓reduceIte, mul_zero, zero_sub]
        have : 0 ≤ w i * Pbar := mul_nonneg (hw i hi) hbar_pos.le
        linarith
      · have hpi_pos : 0 < P i x := lt_of_le_of_ne (hP i hi x) (Ne.symm hpi)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hbar_pos hpi_pos)
        rw [Real.log_div hbar_pos.ne' hpi_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hw i hi) hpi_pos.le)
        have hsimp : w i * P i x * (Pbar / P i x - 1) = w i * Pbar - w i * P i x := by
          field_simp [hpi_pos.ne']
        rw [hsimp] at hmul
        simp only [klTerm, hpi, ↓reduceIte]
        rw [Real.log_div hpi_pos.ne' (hQ x).ne', Real.log_div hbar_pos.ne' (hQ x).ne']
        linarith
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumw, one_mul,
      ← Finset.sum_mul] at hsum
    have hPbar_def : ∑ i ∈ I, w i * P i x = Pbar := rfl
    rw [hPbar_def, sub_self] at hsum
    simp only [klTerm, hbar, ↓reduceIte]
    dsimp only [klTerm] at hsum
    linarith

/-- Exact chain rule for KL divergence on a product space `α × β` against a product law `Q₁ × Q₂`. -/
theorem klDiv_prod_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (Q₁ : α → ℝ) (Q₂ : β → ℝ)
    (hP : ∀ p, 0 ≤ P p) (hQ₁ : ∀ a, 0 < Q₁ a) (hQ₂ : ∀ b, 0 < Q₂ b) :
    let P₁ : α → ℝ := fun a => ∑ b : β, P (a, b)
    let Pcond : α → β → ℝ := fun a b => if P₁ a = 0 then 0 else P (a, b) / P₁ a
    klDiv P (fun p => Q₁ p.1 * Q₂ p.2) =
      klDiv P₁ Q₁ + ∑ a : α, P₁ a * klDiv (Pcond a) Q₂ := by
  intro P₁ Pcond
  unfold klDiv
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  by_cases ha : P₁ a = 0
  · have hzero : ∀ b : β, P (a, b) = 0 := fun b =>
      le_antisymm (le_of_le_of_eq (Finset.single_le_sum (fun b' _ => hP (a, b')) (Finset.mem_univ b)) ha)
        (hP (a, b))
    simp [klTerm, ha, hzero]
  · have ha_pos : 0 < P₁ a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun b _ => hP (a, b)) (Ne.symm ha)
    rw [Finset.mul_sum]
    have hsplit : ∀ b : β,
        klTerm (P (a, b)) (Q₁ a * Q₂ b) =
        P (a, b) * Real.log (P₁ a / Q₁ a) + P₁ a * klTerm (Pcond a b) (Q₂ b) := by
      intro b
      by_cases hab : P (a, b) = 0
      · simp [klTerm, Pcond, ha, hab]
      · have hab_pos : 0 < P (a, b) := lt_of_le_of_ne (hP (a, b)) (Ne.symm hab)
        have hcond_ne : Pcond a b ≠ 0 := by
          dsimp [Pcond]; rw [if_neg ha]; exact div_ne_zero hab ha
        simp only [klTerm, hab, hcond_ne, ↓reduceIte]
        dsimp [Pcond]; rw [if_neg ha]
        have hprod : P (a, b) / (Q₁ a * Q₂ b) = (P₁ a / Q₁ a) * ((P (a, b) / P₁ a) / Q₂ b) := by
          field_simp [ha_pos.ne', (hQ₁ a).ne', (hQ₂ b).ne']
        rw [hprod, Real.log_mul (div_pos ha_pos (hQ₁ a)).ne'
          (div_pos (div_pos hab_pos ha_pos) (hQ₂ b)).ne']
        have hcancel : P₁ a * (P (a, b) / P₁ a * Real.log (P (a, b) / P₁ a / Q₂ b)) =
            P (a, b) * Real.log (P (a, b) / P₁ a / Q₂ b) := by field_simp [ha_pos.ne']
        rw [hcancel]; ring
    rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [klTerm, ha, ↓reduceIte]
    rfl

/-- Combined chain-rule + conditional-fiber convexity bound for a mixture of fibers `i ∈ I`,
each having deterministic first coordinate `aOf i : α` and conditional second-coordinate law `R i`. -/
theorem klDiv_joint_mixture_bound {α β ι : Type*} [Fintype α] [Fintype β]
    (I : Finset ι) (w : ι → ℝ) (aOf : ι → α) (R : ι → β → ℝ)
    (Q₁ : α → ℝ) (Q₂ : β → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hR : ∀ i ∈ I, ∀ b, 0 ≤ R i b) (hsumR : ∀ i ∈ I, ∑ b : β, R i b = 1)
    (hQ₁ : ∀ a, 0 < Q₁ a) (hQ₂ : ∀ b, 0 < Q₂ b) :
    let J : α × β → ℝ := fun p => ∑ i ∈ I, if aOf i = p.1 then w i * R i p.2 else 0
    let J₁ : α → ℝ := fun a => ∑ i ∈ I, if aOf i = a then w i else 0
    klDiv J (fun p => Q₁ p.1 * Q₂ p.2) ≤ klDiv J₁ Q₁ + ∑ i ∈ I, w i * klDiv (R i) Q₂ := by
  intro J J₁
  have hJ_nn : ∀ p, 0 ≤ J p := fun p =>
    Finset.sum_nonneg fun i hi => by
      by_cases hia : aOf i = p.1
      · rw [if_pos hia]; exact mul_nonneg (hw i hi) (hR i hi p.2)
      · rw [if_neg hia]
  have hmarg : (fun a => ∑ b : β, J (a, b)) = J₁ := by
    funext a; dsimp [J, J₁]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    by_cases hia : aOf i = a
    · simp only [hia, ↓reduceIte, ← Finset.mul_sum, hsumR i hi, mul_one]
    · simp [hia]
  have hmarg_pt : ∀ a, (∑ b : β, J (a, b)) = J₁ a := fun a => congrFun hmarg a
  have hch := klDiv_prod_chain_rule J Q₁ Q₂ hJ_nn hQ₁ hQ₂
  dsimp only at hch
  simp_rw [hmarg_pt] at hch
  rw [hch]
  apply add_le_add le_rfl
  have hfib : ∑ i ∈ I, w i * klDiv (R i) Q₂ =
      ∑ a : α, ∑ i ∈ I.filter (fun i => aOf i = a), w i * klDiv (R i) Q₂ := by
    rw [Finset.sum_fiberwise_of_maps_to (g := aOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  apply Finset.sum_le_sum; intro a _
  let Ia := I.filter fun i => aOf i = a
  have hJ1_eq : J₁ a = ∑ i ∈ Ia, w i := by
    dsimp [J₁, Ia]; rw [← Finset.sum_filter]
  by_cases ha : J₁ a = 0
  · rw [ha, zero_mul]
    have hw0 : ∀ i ∈ Ia, w i = 0 := fun i hi => by
      have hnn : ∀ j ∈ Ia, 0 ≤ w j := fun j hj => hw j (Finset.mem_filter.mp hj).1
      exact le_antisymm (le_of_le_of_eq (Finset.single_le_sum hnn hi) (hJ1_eq ▸ ha)) (hnn i hi)
    rw [Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]]
  · have ha_pos : 0 < J₁ a :=
      lt_of_le_of_ne (by rw [hJ1_eq]; exact Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1)
        (Ne.symm ha)
    have hcond_eq : (fun b => if J₁ a = 0 then 0 else J (a, b) / J₁ a) =
        (fun b => ∑ i ∈ Ia, (w i / J₁ a) * R i b) := by
      funext b; rw [if_neg ha]; dsimp [J, Ia]
      rw [← Finset.sum_filter, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hcond_eq]
    have hcvx := klDiv_convex_sum Ia (fun i => w i / J₁ a) R Q₂
      (fun i hi => div_nonneg (hw i (Finset.mem_filter.mp hi).1) ha_pos.le)
      (by rw [← Finset.sum_div, ← hJ1_eq, div_self ha_pos.ne'])
      (fun i hi b => hR i (Finset.mem_filter.mp hi).1 b)
      hQ₂
    have hmul := mul_le_mul_of_nonneg_left hcvx ha_pos.le
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    field_simp [ha_pos.ne']

/-- Reindexing invariance of `klDiv · unifLaw` under any equivalence `e : α ≃ β`. -/
theorem klDiv_unif_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : α → ℝ) :
    klDiv P unifLaw = klDiv (fun b => P (e.symm b)) unifLaw := by
  unfold klDiv unifLaw
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun a => by simp)

/-! ## Boundary perturbation bounds for `empLawOn S h` -/

private def natXLogX (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) * Real.log (n : ℝ)

private theorem natXLogX_mono {a b : ℕ} (hab : a ≤ b) : natXLogX a ≤ natXLogX b := by
  unfold natXLogX
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte]
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (Nat.pos_of_ne_zero hb)
      exact mul_nonneg (by linarith) (Real.log_nonneg h1)
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.pos_of_ne_zero ha)
    have habr : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact mul_le_mul habr (Real.log_le_log (by linarith) habr) (Real.log_nonneg ha1) (by linarith)

private theorem klDiv_empLawOn_eq {S : Finset ℕ} (hS : S.Nonempty) (h : ℕ) :
    klDiv (empLawOn S h) unifLaw =
      (h : ℝ) * Real.log 10 - Real.log (S.card : ℝ) +
      (1 / (S.card : ℝ)) * ∑ u : Fin h → Fin 10,
        natXLogX (S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card := by
  have hMpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [klDiv_unif_eq _ (sum_empLawOn hS h)]
  have hcard : Real.log (Fintype.card (Fin h → Fin 10) : ℝ) = (h : ℝ) * Real.log 10 := by
    have : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
    rw [this, Real.log_pow]
  rw [hcard]
  have hterm : ∀ u : Fin h → Fin 10,
      (if empLawOn S h u = 0 then 0 else empLawOn S h u * Real.log (empLawOn S h u)) =
      (1 / (S.card : ℝ)) * natXLogX (S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card -
      empLawOn S h u * Real.log (S.card : ℝ) := by
    intro u
    let c := (S.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card
    have heq : empLawOn S h u = (c : ℝ) / (S.card : ℝ) := rfl
    by_cases hc : c = 0
    · have h0 : empLawOn S h u = 0 := by rw [heq, hc, Nat.cast_zero, zero_div]
      simp [h0, natXLogX, c, hc]
    · have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have hne : empLawOn S h u ≠ 0 := by rw [heq]; exact div_ne_zero hc_ne hMpos.ne'
      change (if empLawOn S h u = 0 then 0 else empLawOn S h u * Real.log (empLawOn S h u)) =
        (1 / (S.card : ℝ)) * natXLogX c - empLawOn S h u * Real.log (S.card : ℝ)
      simp only [hne, ↓reduceIte, natXLogX, hc]
      rw [heq, Real.log_div hc_ne hMpos.ne']
      ring
  rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_empLawOn hS h, one_mul]
  ring

/-- Dropping `Δ = |S₂| - |S₁|` positions from `S₂` increases `klDiv · unifLaw` by at most
`(Δ / |S₁|) * (log |S₂| + 1)`, with **zero** dependence on `h`! -/
theorem klDiv_subset_drop {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (hS₁ : S₁.Nonempty) (h : ℕ) :
    klDiv (empLawOn S₁ h) unifLaw ≤
      klDiv (empLawOn S₂ h) unifLaw +
      (((S₂.card - S₁.card : ℕ) : ℝ) / (S₁.card : ℝ)) * (Real.log (S₂.card : ℝ) + 1) := by
  have hS₂ : S₂.Nonempty := hS₁.mono hsub
  have hle : S₁.card ≤ S₂.card := Finset.card_le_card hsub
  have hM₁ : (0 : ℝ) < S₁.card := by exact_mod_cast hS₁.card_pos
  have hM₂ : (0 : ℝ) < S₂.card := by exact_mod_cast hS₂.card_pos
  have hΔ : ((S₂.card - S₁.card : ℕ) : ℝ) = (S₂.card : ℝ) - (S₁.card : ℝ) := Nat.cast_sub hle
  let A := ∑ u : Fin h → Fin 10,
    natXLogX (S₁.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card
  let B := ∑ u : Fin h → Fin 10,
    natXLogX (S₂.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card
  have hAB : A ≤ B := Finset.sum_le_sum fun u _ =>
    natXLogX_mono (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  have h1 := klDiv_empLawOn_eq hS₁ h
  have h2 := klDiv_empLawOn_eq hS₂ h
  have hK2_le : klDiv (empLawOn S₂ h) unifLaw ≤ (h : ℝ) * Real.log 10 :=
    klDiv_unif_le_h_log10 _ (empLawOn_nonneg S₂ h) (sum_empLawOn hS₂ h)
  have hB_eq : B / (S₂.card : ℝ) =
      klDiv (empLawOn S₂ h) unifLaw + Real.log (S₂.card : ℝ) - (h : ℝ) * Real.log 10 := by
    dsimp [B]; rw [h2]; ring
  have hA_le : (1 / (S₁.card : ℝ)) * A ≤ ((S₂.card : ℝ) / (S₁.card : ℝ)) * (B / (S₂.card : ℝ)) := by
    have : ((S₂.card : ℝ) / (S₁.card : ℝ)) * (B / (S₂.card : ℝ)) = (1 / (S₁.card : ℝ)) * B := by
      field_simp [hM₁.ne', hM₂.ne']
    rw [this]; exact mul_le_mul_of_nonneg_left hAB (by positivity)
  have hlog_ratio : Real.log (S₂.card : ℝ) - Real.log (S₁.card : ℝ) ≤
      ((S₂.card : ℝ) - (S₁.card : ℝ)) / (S₁.card : ℝ) := by
    rw [← Real.log_div hM₂.ne' hM₁.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hM₂ hM₁)
    have hsub1 : (S₂.card : ℝ) / (S₁.card : ℝ) - 1 = ((S₂.card : ℝ) - (S₁.card : ℝ)) / (S₁.card : ℝ) := by
      field_simp [hM₁.ne']
    linarith
  have hleR : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr hle
  have hneg : (((S₂.card : ℝ) - (S₁.card : ℝ)) / (S₁.card : ℝ)) *
      (klDiv (empLawOn S₂ h) unifLaw - (h : ℝ) * Real.log 10) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hleR) hM₁.le) (by linarith)
  have hid : (h : ℝ) * Real.log 10 - Real.log (S₁.card : ℝ) +
      ((S₂.card : ℝ) / (S₁.card : ℝ)) *
        (klDiv (empLawOn S₂ h) unifLaw + Real.log (S₂.card : ℝ) - (h : ℝ) * Real.log 10) =
      klDiv (empLawOn S₂ h) unifLaw +
      (((S₂.card : ℝ) - (S₁.card : ℝ)) / (S₁.card : ℝ)) *
        (klDiv (empLawOn S₂ h) unifLaw - (h : ℝ) * Real.log 10) +
      (((S₂.card : ℝ) - (S₁.card : ℝ)) / (S₁.card : ℝ)) * Real.log (S₂.card : ℝ) +
      (Real.log (S₂.card : ℝ) - Real.log (S₁.card : ℝ)) := by
    field_simp [hM₁.ne']; ring
  rw [hΔ]; rw [h1]; dsimp [A] at hA_le
  rw [hB_eq] at hA_le
  linarith

/-- Adding `Δ = |S₂| - |S₁|` positions to `S₁` increases `klDiv · unifLaw` by at most
`(Δ / |S₂|) * (h * log 10)`. -/
theorem klDiv_subset_add {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (hS₁ : S₁.Nonempty) (h : ℕ) :
    klDiv (empLawOn S₂ h) unifLaw ≤
      klDiv (empLawOn S₁ h) unifLaw +
      (((S₂.card - S₁.card : ℕ) : ℝ) / (S₂.card : ℝ)) * ((h : ℝ) * Real.log 10) := by
  by_cases heq : S₁ = S₂
  · subst heq; simp
  · have hS₂ : S₂.Nonempty := hS₁.mono hsub
    have hdiff_ne : (S₂ \ S₁).Nonempty := Finset.sdiff_nonempty.mpr (fun h21 => heq (Finset.Subset.antisymm hsub h21))
    have hcard_diff : (S₂ \ S₁).card = S₂.card - S₁.card := Finset.card_sdiff_of_subset hsub
    have hle : S₁.card ≤ S₂.card := Finset.card_le_card hsub
    have hM₂ : (0 : ℝ) < S₂.card := by exact_mod_cast hS₂.card_pos
    let w : Fin 2 → ℝ := fun i =>
      if i = 0 then (S₁.card : ℝ) / (S₂.card : ℝ)
      else ((S₂ \ S₁).card : ℝ) / (S₂.card : ℝ)
    let P : Fin 2 → (Fin h → Fin 10) → ℝ := fun i =>
      if i = 0 then empLawOn S₁ h else empLawOn (S₂ \ S₁) h
    have hsumw : ∑ i : Fin 2, w i = 1 := by
      rw [Fin.sum_univ_two]; dsimp [w]
      have htot : (S₁.card : ℝ) + ((S₂ \ S₁).card : ℝ) = (S₂.card : ℝ) := by
        exact_mod_cast (by rw [hcard_diff]; omega : S₁.card + (S₂ \ S₁).card = S₂.card)
      rw [← add_div, htot, div_self hM₂.ne']
    have hmix : empLawOn S₂ h = fun u => ∑ i : Fin 2, w i * P i u := by
      funext u; rw [Fin.sum_univ_two]; dsimp [w, P, empLawOn]
      have hdisj : Disjoint (S₁.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val)
          ((S₂ \ S₁).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) :=
        Finset.disjoint_filter_filter Finset.disjoint_sdiff
      have hunion : (S₁.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) ∪
          ((S₂ \ S₁).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) =
          (S₂.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) := by
        rw [← Finset.filter_union, Finset.union_sdiff_of_subset hsub]
      have hc : (((S₂.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) =
          (((S₁.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) +
          ((((S₂ \ S₁).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj])
      have hM₁ : (S₁.card : ℝ) ≠ 0 := by exact_mod_cast hS₁.card_pos.ne'
      have hMd : ((S₂ \ S₁).card : ℝ) ≠ 0 := by exact_mod_cast hdiff_ne.card_pos.ne'
      rw [hc]; field_simp [hM₂.ne', hM₁, hMd]
    rw [hmix]
    have hcvx := klDiv_convex_sum Finset.univ w P unifLaw
      (fun i _ => by dsimp [w]; split <;> positivity)
      hsumw
      (fun i _ u => by dsimp [P]; split <;> exact empLawOn_nonneg _ h u)
      (fun _ => by unfold unifLaw; positivity)
    rw [Fin.sum_univ_two] at hcvx
    dsimp [w, P] at hcvx
    have hK1_nn : 0 ≤ klDiv (empLawOn S₁ h) unifLaw :=
      gibbs_ineq _ _ (empLawOn_nonneg S₁ h) (fun _ => by unfold unifLaw; positivity)
        (sum_empLawOn hS₁ h) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have hK1_le : (S₁.card : ℝ) / (S₂.card : ℝ) * klDiv (empLawOn S₁ h) unifLaw ≤
        klDiv (empLawOn S₁ h) unifLaw := by
      have hrat : (S₁.card : ℝ) / (S₂.card : ℝ) ≤ 1 := (div_le_one hM₂).mpr (by exact_mod_cast hle)
      calc (S₁.card : ℝ) / (S₂.card : ℝ) * klDiv (empLawOn S₁ h) unifLaw
          ≤ 1 * klDiv (empLawOn S₁ h) unifLaw := mul_le_mul_of_nonneg_right hrat hK1_nn
        _ = klDiv (empLawOn S₁ h) unifLaw := one_mul _
    have hKd_le : klDiv (empLawOn (S₂ \ S₁) h) unifLaw ≤ (h : ℝ) * Real.log 10 :=
      klDiv_unif_le_h_log10 _ (empLawOn_nonneg _ h) (sum_empLawOn hdiff_ne h)
    have hKd_mul := mul_le_mul_of_nonneg_left hKd_le
      (div_nonneg (Nat.cast_nonneg (S₂ \ S₁).card) hM₂.le)
    dsimp [w, P]
    rw [hcard_diff] at hKd_mul hcvx ⊢
    linarith only [hcvx, hK1_le, hKd_mul]

/-- Enlarging `[0, M)` to `[0, L)`: direct corollary of `klDiv_subset_drop`. -/
theorem kl_enlarge {M L : ℕ} (hM : 0 < M) (hML : M ≤ L) (h : ℕ) :
    kl M h ≤ kl L h + (((L - M : ℕ) : ℝ) / (M : ℝ)) * (Real.log (L : ℝ) + 1) := by
  have hsub : Finset.range M ⊆ Finset.range L := Finset.range_mono hML
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM⟩
  have hdrop := klDiv_subset_drop hsub hne h
  simpa only [empLawOn_range, Finset.card_range, kl] using hdrop

/-! ## One-step KL recursion at a full term boundary `L = cut N` -/

set_option maxHeartbeats 2400000 in
/-- One-step KL recursion at `L = cut N` (`N ≥ 2`, `h ≥ 1`), avoiding Pinsker completely. -/
theorem kl_cut_step {N h : ℕ} (hN : 2 ≤ N) (hh : 1 ≤ h) :
    let L := cut N
    let M' := (L + 1) / 2
    kl L h ≤
      (1 / 2 : ℝ) * kl M' ((h + 1) / 2) + (1 / 2 : ℝ) * kl M' (h / 2) +
      287 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) +
      (4 * (h : ℝ) + Real.log (L : ℝ) + 1) / (L : ℝ) := by
  intro L M'
  have hL_ge2 : 2 ≤ L := le_trans hN (longer_tape N)
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hM'pos : 0 < M' := by dsimp [M']; omega
  have hL2pos : 0 < L / 2 := by omega
  have hM'r : (0 : ℝ) < M' := by exact_mod_cast hM'pos
  have hL2r : (0 : ℝ) < (L / 2 : ℕ) := by exact_mod_cast hL2pos
  -- Partition `range L` into even positions `Eeven` (size `M'`) and odd positions `Eodd` (size `L / 2`).
  let Eeven : Finset ℕ := (Finset.range L).filter fun y => y % 2 = 0
  let Eodd : Finset ℕ := (Finset.range L).filter fun y => y % 2 ≠ 0
  have hEeven_card : Eeven.card = M' := by
    have hbij : Eeven.card = (Finset.range M').card := by
      apply Finset.card_bij (fun y _ => y / 2)
      · intro y hy; have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        exact Finset.mem_range.mpr (by dsimp [M']; omega)
      · intro y₁ h1 y₂ h2 heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      · intro z hz; have := Finset.mem_range.mp hz
        exact ⟨2 * z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M'] at this; omega), by omega⟩, by omega⟩
    simpa only [Finset.card_range] using hbij
  have hEodd_card : Eodd.card = L / 2 := by
    have hbij : Eodd.card = (Finset.range (L / 2)).card := by
      apply Finset.card_bij (fun y _ => y / 2)
      · intro y hy
        have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have := (Finset.mem_filter.mp hy).2
        exact Finset.mem_range.mpr (by omega)
      · intro y₁ h1 y₂ h2 heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      · intro z hz; have := Finset.mem_range.mp hz
        exact ⟨2 * z + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    simpa only [Finset.card_range] using hbij
  have hEeven_ne : Eeven.Nonempty := Finset.card_pos.mp (by omega)
  have hEodd_ne : Eodd.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 1: Convexity split `empLaw L h = (M'/L) * empEven + ((L/2)/L) * empOdd`.
  have hparity_cvx : kl L h ≤
      ((M' : ℝ) / (L : ℝ)) * klDiv (empLawOn Eeven h) unifLaw +
      (((L / 2 : ℕ) : ℝ) / (L : ℝ)) * klDiv (empLawOn Eodd h) unifLaw := by
    let w : Fin 2 → ℝ := fun i =>
      if i = 0 then (M' : ℝ) / (L : ℝ) else ((L / 2 : ℕ) : ℝ) / (L : ℝ)
    let P : Fin 2 → (Fin h → Fin 10) → ℝ := fun i =>
      if i = 0 then empLawOn Eeven h else empLawOn Eodd h
    have hsumw : ∑ i : Fin 2, w i = 1 := by
      rw [Fin.sum_univ_two]; dsimp [w]
      have hML : (M' : ℝ) + ((L / 2 : ℕ) : ℝ) = (L : ℝ) := by
        exact_mod_cast (by dsimp [M']; omega : M' + L / 2 = L)
      rw [← add_div, hML, div_self hLr.ne']
    have hmix : empLaw L h = fun u => ∑ i : Fin 2, w i * P i u := by
      funext u; rw [Fin.sum_univ_two]; dsimp [w, P, empLaw, empLawOn]
      rw [hEeven_card, hEodd_card]
      have hdisj : Disjoint (Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val)
          (Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) :=
        Finset.disjoint_filter_filter (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)
      have hunion : (Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) ∪
          (Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) =
          (Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter, Eeven, Eodd]
        by_cases hy : y % 2 = 0 <;> tauto
      have hc : ((((Finset.range L).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) =
          (((Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) +
          (((Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj])
      rw [hc]; field_simp [hLr.ne', hM'r.ne', hL2r.ne']
    unfold kl; rw [hmix]
    have hcvx := klDiv_convex_sum Finset.univ w P unifLaw
      (fun i _ => by dsimp [w]; split <;> positivity)
      hsumw
      (fun i _ u => by dsimp [P]; split <;> exact empLawOn_nonneg _ h u)
      (fun _ => by unfold unifLaw; positivity)
    rw [Fin.sum_univ_two] at hcvx
    dsimp [w, P] at hcvx
    simpa only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self] using hcvx
  -- Step 2: Bijection `range L ↔ allPos = Σ p < N, range (W p).length` and split into `crossPos ∪ intPos`.
  let allPos : Finset (Σ _p : ℕ, ℕ) := (Finset.range N).sigma fun p => Finset.range (W p).length
  let intPos := allPos.filter fun po => po.2 + h ≤ (W po.1).length
  let crossPos := allPos.filter fun po => (W po.1).length < po.2 + h
  have hbij_pos : ∀ y ∈ Finset.range L, ∃! po ∈ allPos, cut po.1 + po.2 = y := by
    intro y hy
    obtain ⟨p, hlo, hhi⟩ := locate y
    have hpN : p < N := by
      by_contra! hge; have := mono.monotone hge; have := Finset.mem_range.mp hy; omega
    rw [add] at hhi
    have hlt : y - cut p < (W p).length := by omega
    refine ⟨⟨p, y - cut p⟩, ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hpN,
      Finset.mem_range.mpr hlt⟩, by dsimp only; omega⟩, ?_⟩
    rintro ⟨p', o'⟩ ⟨hm', heq⟩
    dsimp only at heq
    have hp'_lt := Finset.mem_range.mp (Finset.mem_sigma.mp hm').1
    have ho'_lt := Finset.mem_range.mp (Finset.mem_sigma.mp hm').2
    dsimp only at hp'_lt ho'_lt
    have hp_eq : p' = p := by
      rcases lt_trichotomy p' p with hl | hl | hl
      · have := mono.monotone (show p' + 1 ≤ p by omega); rw [add] at this; omega
      · exact hl
      · have := mono.monotone (show p + 1 ≤ p' by omega); rw [add] at this; omega
    subst hp_eq
    exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  have hcross_card : crossPos.card ≤ h * N := by
    calc crossPos.card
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
          calc ((Finset.range (W p).length).filter fun o => (W p).length < o + h).card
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
  -- Define rows, interior offsets, and row KL `rowKL (ρ, o)`.
  let rows := (Finset.range N).image fullRowOf
  let rowOffs' := rows.sigma fun ρ => (Finset.range ρ.1).filter fun o => o + h ≤ ρ.1
  let rowKL (ro : Σ _ρ : ShortSig, ℕ) : ℝ :=
    let ρ := ro.1; let o := ro.2; let f := fullFreeCount ρ
    let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image fun p (k : Fin f) =>
      ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
    let P : (Fin f → Fin 10) → ℝ := fun g => if g ∈ S then 1 / (S.card : ℝ) else 0
    let blk : Finset (Fin f) := Finset.univ.filter fun k =>
      o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
    klDiv (marg P blk) unifLaw
  -- Step 3: Row-KL sum bound `∑ ro ∈ rowOffs', b_ρ * rowKL ro ≤ 284 * h * N` (via `kl_subadditive`).
  have hkl_sum_nat :
      ∑ ro ∈ rowOffs', ((rowTerms N ro.1).card : ℝ) * rowKL ro ≤ 284 * (h : ℝ) * (N : ℝ) := by
    have hper_row (ρ : ShortSig) (hρ : ρ ∈ rows) :
        ((rowTerms N ρ).card : ℝ) *
        ∑ o ∈ (Finset.range ρ.1).filter (fun o => o + h ≤ ρ.1), rowKL ⟨ρ, o⟩ ≤
        (h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) := by
      let f := fullFreeCount ρ
      let enc (p : ℕ) (k : Fin f) : Fin 10 := ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
      let S : Finset (Fin f → Fin 10) := (rowTerms N ρ).image enc
      let P : (Fin f → Fin 10) → ℝ := fun g => if g ∈ S then 1 / (S.card : ℝ) else 0
      let blkOf (o : ℕ) : Finset (Fin f) := Finset.univ.filter fun k =>
        o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
      obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp hρ
      have hne : (rowTerms N ρ).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
      have henc_inj : Set.InjOn enc (rowTerms N ρ) := by
        intro p₁ h1 p₂ h2 heq
        have hl1 : (W p₁).length = ρ.1 := congrArg Prod.fst (Finset.mem_filter.mp h1).2
        have hl2 : (W p₂).length = ρ.1 := congrArg Prod.fst (Finset.mem_filter.mp h2).2
        have hp1 : cut p₁ % 2 = ρ.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp h1).2
        have hp2 : cut p₂ % 2 = ρ.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp h2).2
        apply same_word_index
        apply List.ext_getElem (hl1.trans hl2.symm)
        intro j hj1 hj2
        rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
        by_cases hf : (ρ.2.1.val + j) % 2 = 0
        · have m1 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h1).2
          have m2 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h2).2
          have hget (p : ℕ) (hpl : (W p).length = ρ.1) (hpp : cut p % 2 = ρ.2.1.val)
              (hmp : (fullRowOf p).2.2.getD j 0 = ρ.2.2.getD j 0) :
              (W p).getD j 0 = ρ.2.2.getD j 0 := by
            rw [← hmp]; dsimp [fullRowOf]
            conv_rhs =>
              rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega),
                List.getElem_map, List.getElem_range, if_pos (by omega)]
          exact (hget p₁ hl1 hp1 m1).trans (hget p₂ hl2 hp2 m2).symm
        · have hodd : (ρ.2.1.val + j) % 2 = 1 := by omega
          have hdiv_lt : j / 2 < f := by
            have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) hodd
            dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
          have := congrArg Fin.val (congrFun heq ⟨j / 2, hdiv_lt⟩)
          dsimp [enc] at this
          rwa [eq_freePos_of_odd hodd] at this
      have hScard : S.card = (rowTerms N ρ).card := Finset.card_image_of_injOn henc_inj
      have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (hScard ▸ hne.card_pos)
      have hP_nn : ∀ g, 0 ≤ P g := fun g => by dsimp [P]; split <;> positivity
      have hsumP : ∑ g, P g = 1 := by
        dsimp [P]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]; field_simp
      have hkl_le : klDiv P unifLaw ≤ ((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ) := by
        have heq : klDiv P unifLaw = Real.log (((10 ^ f : ℕ) : ℝ) / (S.card : ℝ)) := by
          unfold klDiv unifLaw
          have hcard : (Fintype.card (Fin f → Fin 10) : ℝ) = ((10 ^ f : ℕ) : ℝ) := by simp
          rw [hcard]
          have hterm : ∀ g : Fin f → Fin 10,
              klTerm (P g) (1 / ((10 ^ f : ℕ) : ℝ)) =
              if g ∈ S then (1 / (S.card : ℝ)) * Real.log (((10 ^ f : ℕ) : ℝ) / (S.card : ℝ))
              else 0 := by
            intro g; by_cases hg : g ∈ S
            · have hpne : P g ≠ 0 := by dsimp [P]; rw [if_pos hg]; positivity
              simp only [klTerm, hpne, ↓reduceIte, hg]
              dsimp [P]; rw [if_pos hg]
              congr 1; congr 1; field_simp
            · have hp0 : P g = 0 := by dsimp [P]; rw [if_neg hg]
              simp only [klTerm, hp0, ↓reduceIte, hg]
          rw [Finset.sum_congr rfl fun g _ => hterm g, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
          field_simp
        rw [heq, hScard]
        have hbpos : (0 : ℝ) < (rowTerms N ρ).card := by exact_mod_cast hne.card_pos
        linarith [Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (10 ^ f : ℕ)) hbpos)]
      let offs := (Finset.range ρ.1).filter fun o => o + h ≤ ρ.1
      have hsum_offs : ∑ o ∈ offs, rowKL ⟨ρ, o⟩ ≤
          (h : ℝ) * ((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ) := by
        calc ∑ o ∈ offs, rowKL ⟨ρ, o⟩
            = ∑ c ∈ Finset.range h, ∑ o ∈ offs.filter (fun o => o % h = c), rowKL ⟨ρ, o⟩ := by
              rw [Finset.sum_fiberwise_of_maps_to (g := fun o => o % h) (t := Finset.range h)
                (fun o _ => Finset.mem_range.mpr (Nat.mod_lt o hh))]
          _ ≤ ∑ _c ∈ Finset.range h, klDiv P unifLaw := Finset.sum_le_sum fun c _ => by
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
      have hbpos : (0 : ℝ) < (rowTerms N ρ).card := by exact_mod_cast hne.card_pos
      calc ((rowTerms N ρ).card : ℝ) * ∑ o ∈ offs, rowKL ⟨ρ, o⟩
          ≤ ((rowTerms N ρ).card : ℝ) * ((h : ℝ) * ((10 ^ f : ℕ) : ℝ) / ((rowTerms N ρ).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_offs hbpos.le
        _ = (h : ℝ) * ((10 ^ f : ℕ) : ℝ) := by field_simp [hbpos.ne']
    calc ∑ ro ∈ rowOffs', ((rowTerms N ro.1).card : ℝ) * rowKL ro
        = ∑ ρ ∈ rows, ((rowTerms N ρ).card : ℝ) *
            ∑ o ∈ (Finset.range ρ.1).filter (fun o => o + h ≤ ρ.1), rowKL ⟨ρ, o⟩ := by
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun ρ _ => by dsimp only; rw [← Finset.mul_sum]
      _ ≤ ∑ ρ ∈ rows, (h : ℝ) * ((10 ^ fullFreeCount ρ : ℕ) : ℝ) := Finset.sum_le_sum hper_row
      _ = (h : ℝ) * ∑ ρ ∈ rows, ((10 ^ fullFreeCount ρ : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (h : ℝ) * ((284 * N : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast sum_full_row_env_le N
      _ = 284 * (h : ℝ) * (N : ℝ) := by push_cast; ring
  -- Step 4: Bound `empEven` and `empOdd` via `klDiv_joint_mixture_bound`!
  let h0 := (h + 1) / 2
  let h1 := h / 2
  let evenU (u : Fin h → Fin 10) : Fin h0 → Fin 10 :=
    fun j => u ⟨2 * j.val, by have := j.isLt; dsimp [h0]; omega⟩
  let oddU (u : Fin h → Fin 10) : Fin h1 → Fin 10 :=
    fun j => u ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1]; omega⟩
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
  let splitO : (Fin h → Fin 10) ≃ (Fin h1 → Fin 10) × (Fin h0 → Fin 10) :=
    splitE.trans (Equiv.prodComm _ _)
  -- Helper: row forced digits & free-block marginal identification.
  have hrow_kl_eq (ro : Σ _ρ : ShortSig, ℕ) (hro : ro ∈ rowOffs') :
      let ρ := ro.1; let o := ro.2; let f := fullFreeCount ρ
      let enc (p : ℕ) (k : Fin f) : Fin 10 := ⟨(W p).getD (freePos ρ.2.1.val k.val) 0, word_bound _ _⟩
      let S := (rowTerms N ρ).image enc
      let P : (Fin f → Fin 10) → ℝ := fun g => if g ∈ S then 1 / (S.card : ℝ) else 0
      let blk : Finset (Fin f) := Finset.univ.filter fun k =>
        o ≤ freePos ρ.2.1.val k.val ∧ freePos ρ.2.1.val k.val < o + h
      (∀ p ∈ rowTerms N ρ, ∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 →
        D (cut p + o + j.val) = ρ.2.2.getD (o + j.val) 0) ∧
      ((ρ.2.1.val + o) % 2 = 0 →
        klDiv (fun w1 : Fin h1 → Fin 10 =>
          (((rowTerms N ρ).filter fun p => ∀ j : Fin h1, D (cut p + o + (2 * j.val + 1)) = (w1 j).val).card : ℝ) /
          ((rowTerms N ρ).card : ℝ)) unifLaw = rowKL ro) ∧
      ((ρ.2.1.val + o) % 2 = 1 →
        klDiv (fun w0 : Fin h0 → Fin 10 =>
          (((rowTerms N ρ).filter fun p => ∀ j : Fin h0, D (cut p + o + 2 * j.val) = (w0 j).val).card : ℝ) /
          ((rowTerms N ρ).card : ℝ)) unifLaw = rowKL ro) := by
    intro ρ o f enc S P blk
    have hρ : ρ ∈ rows := (Finset.mem_sigma.mp hro).1
    have hrom : o + h ≤ ρ.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hro).2).2
    obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp hρ
    have hne : (rowTerms N ρ).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
    have hpar_eq : ∀ p ∈ rowTerms N ρ, cut p % 2 = ρ.2.1.val := fun p hp =>
      congrArg (fun z : ShortSig => z.2.1.val) (Finset.mem_filter.mp hp).2
    have hlen_eq : ∀ p ∈ rowTerms N ρ, (W p).length = ρ.1 := fun p hp =>
      congrArg Prod.fst (Finset.mem_filter.mp hp).2
    have hfor_eq : ∀ p ∈ rowTerms N ρ, ∀ j : Fin h, (ρ.2.1.val + o + j.val) % 2 = 0 →
        D (cut p + o + j.val) = ρ.2.2.getD (o + j.val) 0 := by
      intro p hp j he
      have hlen := hlen_eq p hp; have hpar := hpar_eq p hp
      rw [Nat.add_assoc, digit p (o + j.val) (by have := j.isLt; omega)]
      have hmap := congrArg (fun z : ShortSig => z.2.2.getD (o + j.val) 0) (Finset.mem_filter.mp hp).2
      rw [← hmap]; dsimp [fullRowOf]
      conv_rhs => rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; have := j.isLt; omega),
        List.getElem_map, List.getElem_range, if_pos (by omega)]
    have henc_inj : Set.InjOn enc (rowTerms N ρ) := by
      intro p₁ h1 p₂ h2 heq
      have hl1 := hlen_eq p₁ h1; have hl2 := hlen_eq p₂ h2
      have hp1 := hpar_eq p₁ h1; have hp2 := hpar_eq p₂ h2
      apply same_word_index
      apply List.ext_getElem (hl1.trans hl2.symm)
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
      by_cases hf : (ρ.2.1.val + j) % 2 = 0
      · have m1 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h1).2
        have m2 := congrArg (fun z : ShortSig => z.2.2.getD j 0) (Finset.mem_filter.mp h2).2
        have hget (p : ℕ) (hpl : (W p).length = ρ.1) (hpp : cut p % 2 = ρ.2.1.val)
            (hmp : (fullRowOf p).2.2.getD j 0 = ρ.2.2.getD j 0) :
            (W p).getD j 0 = ρ.2.2.getD j 0 := by
          rw [← hmp]; dsimp [fullRowOf]
          conv_rhs =>
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega),
              List.getElem_map, List.getElem_range, if_pos (by omega)]
        exact (hget p₁ hl1 hp1 m1).trans (hget p₂ hl2 hp2 m2).symm
      · have hodd : (ρ.2.1.val + j) % 2 = 1 := by omega
        have hdiv_lt : j / 2 < f := by
          have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val) (by omega) hodd
          dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
        have := congrArg Fin.val (congrFun heq ⟨j / 2, hdiv_lt⟩)
        dsimp [enc] at this
        rwa [eq_freePos_of_odd hodd] at this
    have hScard : S.card = (rowTerms N ρ).card := Finset.card_image_of_injOn henc_inj
    refine ⟨hfor_eq, ?_, ?_⟩
    · intro heven
      let eBlk : Fin h1 ≃ ↥blk :=
        { toFun := fun j =>
            have hodd : (ρ.2.1.val + (o + (2 * j.val + 1))) % 2 = 1 := by omega
            have hlt : (o + (2 * j.val + 1)) / 2 < f := by
              have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val)
                (by have := j.isLt; dsimp [h1] at *; omega) hodd
              dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
            ⟨⟨(o + (2 * j.val + 1)) / 2, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [eq_freePos_of_odd hodd]; have := j.isLt; dsimp [h1] at *; omega⟩⟩
          invFun := fun k => ⟨(freePos ρ.2.1.val k.val.val - o) / 2, by
            have := (Finset.mem_filter.mp k.property).2
            have := freePos_parity ρ.2.1.val k.val.val
            dsimp [h1]; omega⟩
          left_inv := fun j => by
            apply Fin.ext; dsimp only
            have hodd : (ρ.2.1.val + (o + (2 * j.val + 1))) % 2 = 1 := by omega
            rw [eq_freePos_of_odd hodd]; omega
          right_inv := fun k => by
            apply Subtype.ext; apply Fin.ext; dsimp only
            have hk := (Finset.mem_filter.mp k.property).2
            have hfp := freePos_parity ρ.2.1.val k.val.val
            have h1eq : o + (2 * ((freePos ρ.2.1.val k.val.val - o) / 2) + 1) =
                freePos ρ.2.1.val k.val.val := by omega
            rw [h1eq]; unfold freePos; omega }
      let eFun : (Fin h1 → Fin 10) ≃ (↥blk → Fin 10) := Equiv.arrowCongr eBlk (Equiv.refl _)
      rw [klDiv_unif_equiv eFun]
      dsimp [rowKL]
      congr 1; funext w
      have hmarg_eq : marg P blk w =
          ((S.filter fun g => ∀ k : ↥blk, g k.val = w k).card : ℝ) / (S.card : ℝ) := by
        unfold marg; dsimp [P]
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ.filter fun g => (∀ k : ↥blk, g k.val = w k) ∧ g ∈ S) =
            S.filter (fun g => ∀ k : ↥blk, g k.val = w k) by ext g; simp [and_comm]]
        ring
      rw [hmarg_eq, hScard]; congr 1; exact_mod_cast (Finset.card_bij (fun p _ => enc p)
        (fun p hp => by
          have hm := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, fun k => ?_⟩
          have hj := hm.2 (eBlk.symm k)
          have hplen := hlen_eq p hm.1
          have hfp := freePos_parity ρ.2.1.val k.val.val
          have hk := (Finset.mem_filter.mp k.property).2
          have hpos : o + (2 * (eBlk.symm k).val + 1) = freePos ρ.2.1.val k.val.val := by
            dsimp [eBlk]; omega
          rw [Nat.add_assoc, hpos, digit p _ (by omega)] at hj
          dsimp [enc]; apply Fin.ext; dsimp only; rw [hj]; dsimp [eFun]; simp)
        (fun p₁ h1 p₂ h2 heq => henc_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq)
        (fun g hg => by
          have hgf := Finset.mem_filter.mp hg
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgf.1
          refine ⟨p, Finset.mem_filter.mpr ⟨hp, fun j => ?_⟩, rfl⟩
          have hplen := hlen_eq p hp
          have hodd : (ρ.2.1.val + (o + (2 * j.val + 1))) % 2 = 1 := by omega
          have hk := congrArg Fin.val (hgf.2 (eBlk j))
          dsimp [enc, eBlk] at hk
          rw [Nat.add_assoc, digit p (o + (2 * j.val + 1)) (by have := j.isLt; dsimp [h1] at *; omega),
            ← eq_freePos_of_odd hodd, hk]
          dsimp [eFun, eBlk]; simp))
    · intro hodd_o
      let eBlk : Fin h0 ≃ ↥blk :=
        { toFun := fun j =>
            have hodd : (ρ.2.1.val + (o + 2 * j.val)) % 2 = 1 := by omega
            have hlt : (o + 2 * j.val) / 2 < f := by
              have := div_two_lt_free_count (t := ρ.1) (par := ρ.2.1.val)
                (by have := j.isLt; dsimp [h0] at *; omega) hodd
              dsimp [f, fullFreeCount]; rwa [Nat.mod_eq_of_lt ρ.2.1.isLt] at this
            ⟨⟨(o + 2 * j.val) / 2, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [eq_freePos_of_odd hodd]; have := j.isLt; dsimp [h0] at *; omega⟩⟩
          invFun := fun k => ⟨(freePos ρ.2.1.val k.val.val - o) / 2, by
            have := (Finset.mem_filter.mp k.property).2
            have := freePos_parity ρ.2.1.val k.val.val
            dsimp [h0]; omega⟩
          left_inv := fun j => by
            apply Fin.ext; dsimp only
            have hodd : (ρ.2.1.val + (o + 2 * j.val)) % 2 = 1 := by omega
            rw [eq_freePos_of_odd hodd]; omega
          right_inv := fun k => by
            apply Subtype.ext; apply Fin.ext; dsimp only
            have hk := (Finset.mem_filter.mp k.property).2
            have hfp := freePos_parity ρ.2.1.val k.val.val
            have h1eq : o + 2 * ((freePos ρ.2.1.val k.val.val - o) / 2) =
                freePos ρ.2.1.val k.val.val := by omega
            rw [h1eq]; unfold freePos; omega }
      let eFun : (Fin h0 → Fin 10) ≃ (↥blk → Fin 10) := Equiv.arrowCongr eBlk (Equiv.refl _)
      rw [klDiv_unif_equiv eFun]
      dsimp [rowKL]
      congr 1; funext w
      have hmarg_eq : marg P blk w =
          ((S.filter fun g => ∀ k : ↥blk, g k.val = w k).card : ℝ) / (S.card : ℝ) := by
        unfold marg; dsimp [P]
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ.filter fun g => (∀ k : ↥blk, g k.val = w k) ∧ g ∈ S) =
            S.filter (fun g => ∀ k : ↥blk, g k.val = w k) by ext g; simp [and_comm]]
        ring
      rw [hmarg_eq, hScard]; congr 1; exact_mod_cast (Finset.card_bij (fun p _ => enc p)
        (fun p hp => by
          have hm := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, fun k => ?_⟩
          have hj := hm.2 (eBlk.symm k)
          have hplen := hlen_eq p hm.1
          have hfp := freePos_parity ρ.2.1.val k.val.val
          have hk := (Finset.mem_filter.mp k.property).2
          have hpos : o + 2 * (eBlk.symm k).val = freePos ρ.2.1.val k.val.val := by
            dsimp [eBlk]; omega
          rw [Nat.add_assoc, hpos, digit p _ (by omega)] at hj
          dsimp [enc]; apply Fin.ext; dsimp only; rw [hj]; dsimp [eFun]; simp)
        (fun p₁ h1 p₂ h2 heq => henc_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq)
        (fun g hg => by
          have hgf := Finset.mem_filter.mp hg
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgf.1
          refine ⟨p, Finset.mem_filter.mpr ⟨hp, fun j => ?_⟩, rfl⟩
          have hplen := hlen_eq p hp
          have hodd : (ρ.2.1.val + (o + 2 * j.val)) % 2 = 1 := by omega
          have hk := congrArg Fin.val (hgf.2 (eBlk j))
          dsimp [enc, eBlk] at hk
          rw [Nat.add_assoc, digit p (o + 2 * j.val) (by have := j.isLt; dsimp [h0] at *; omega),
            ← eq_freePos_of_odd hodd, hk]
          dsimp [eFun, eBlk]; simp))
  -- Split `rowOffs'` and `crossPos` by parity `0` vs `1`.
  let rowOffsEven := rowOffs'.filter fun ro => (ro.1.2.1.val + ro.2) % 2 = 0
  let rowOffsOdd := rowOffs'.filter fun ro => (ro.1.2.1.val + ro.2) % 2 = 1
  let crossEven := crossPos.filter fun po => (cut po.1 + po.2) % 2 = 0
  let crossOdd := crossPos.filter fun po => (cut po.1 + po.2) % 2 ≠ 0
  -- Bound `klDiv (empLawOn Eeven h) unifLaw`:
  have hEven_bd : klDiv (empLawOn Eeven h) unifLaw ≤
      kl M' h0 +
      ((crossEven.card : ℝ) / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10) +
      (1 / (M' : ℝ)) * ∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro := by
    rw [klDiv_unif_equiv splitE]
    have hcard_prod : (unifLaw : (Fin h0 → Fin 10) × (Fin h1 → Fin 10) → ℝ) =
        fun p => (unifLaw p.1 : ℝ) * (unifLaw p.2 : ℝ) := by
      funext p; unfold unifLaw; simp [Fintype.card_prod]; ring
    rw [hcard_prod]
    let Idx := Finset.disjSum crossEven rowOffsEven
    let wI : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → ℝ := Sum.elim
      (fun _ => 1 / (M' : ℝ))
      (fun ro => ((rowTerms N ro.1).card : ℝ) / (M' : ℝ))
    let aOf' : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → (Fin h0 → Fin 10) := Sum.elim
      (fun po j => ⟨D (cut po.1 + po.2 + 2 * j.val), bounded _⟩)
      (fun ro j => ⟨ro.1.2.2.getD (ro.2 + 2 * j.val) 0 % 10, Nat.mod_lt _ (by decide)⟩)
    let RI : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → (Fin h1 → Fin 10) → ℝ := Sum.elim
      (fun po w1 => if ∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val then 1 else 0)
      (fun ro w1 => (((rowTerms N ro.1).filter fun p =>
        ∀ j : Fin h1, D (cut p + ro.2 + (2 * j.val + 1)) = (w1 j).val).card : ℝ) /
        ((rowTerms N ro.1).card : ℝ))
    have hRI_nn : ∀ i ∈ Idx, ∀ w1, 0 ≤ RI i w1 := by
      intro i _ w1; cases i <;> dsimp [RI]
      · split <;> norm_num
      · positivity
    have hRI_sum : ∀ i ∈ Idx, ∑ w1 : Fin h1 → Fin 10, RI i w1 = 1 := by
      intro i hi; cases i with
      | inl po =>
        dsimp [RI]
        have h1 : ∀ w1 : Fin h1 → Fin 10,
            (if ∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val then (1 : ℝ) else 0) =
            if w1 = (fun j : Fin h1 => ⟨D (cut po.1 + po.2 + (2 * j.val + 1)), bounded _⟩) then 1 else 0 := by
          intro w1; by_cases h1 : ∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val
          · have h2 : w1 = fun j => ⟨D (cut po.1 + po.2 + (2 * j.val + 1)), bounded _⟩ :=
              funext fun j => Fin.ext (h1 j).symm
            rw [if_pos h1, if_pos h2]
          · have h2 : w1 ≠ fun j => ⟨D (cut po.1 + po.2 + (2 * j.val + 1)), bounded _⟩ :=
              fun heq => h1 fun j => (congrArg Fin.val (congrFun heq j)).symm
            rw [if_neg h1, if_neg h2]
        rw [Finset.sum_congr rfl fun w1 _ => h1 w1]; simp
      | inr ro =>
        dsimp [RI]
        have hro_mem : ro ∈ rowOffsEven := by
          rcases Finset.mem_disjSum.mp hi with ⟨_, _, h⟩ | ⟨_, hb, h⟩
          · cases h
          · cases h; exact hb
        have hro := (Finset.mem_filter.mp hro_mem).1
        obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro).1
        have hne : (rowTerms N ro.1).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
        rw [← Finset.sum_div]
        have htot : ∑ w1 : Fin h1 → Fin 10,
            ((rowTerms N ro.1).filter fun p => ∀ j : Fin h1, D (cut p + ro.2 + (2 * j.val + 1)) = (w1 j).val).card =
            (rowTerms N ro.1).card := by
          have := Finset.card_eq_sum_card_fiberwise
            (s := rowTerms N ro.1) (t := (Finset.univ : Finset (Fin h1 → Fin 10)))
            (f := fun p (j : Fin h1) => (⟨D (cut p + ro.2 + (2 * j.val + 1)), bounded _⟩ : Fin 10))
            (fun _ _ => Finset.mem_univ _)
          conv_rhs => rw [this]
          apply Finset.sum_congr rfl; intro w1 _
          congr 1; ext p; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
        have hne0 : ((rowTerms N ro.1).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
        rw [show (∑ w1 : Fin h1 → Fin 10,
            (((rowTerms N ro.1).filter fun p => ∀ j : Fin h1, D (cut p + ro.2 + (2 * j.val + 1)) = (w1 j).val).card : ℝ)) =
            ((rowTerms N ro.1).card : ℝ) by exact_mod_cast htot, div_self hne0]
    have hJ_eq : (fun p : (Fin h0 → Fin 10) × (Fin h1 → Fin 10) =>
        empLawOn Eeven h (splitE.symm p)) =
        (fun p => ∑ i ∈ Idx, if aOf' i = p.1 then wI i * RI i p.2 else 0) := by
      funext ⟨w0, w1⟩
      rw [Finset.sum_disjSum]
      have hu_eq : ∀ y : ℕ,
          (∀ j : Fin h, D (y + j.val) = (splitE.symm (w0, w1) j).val) ↔
          (∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val) ∧
          (∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val) := by
        intro y; constructor
        · intro hall; refine ⟨fun j => ?_, fun j => ?_⟩
          · have := hall ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩
            dsimp [splitE] at this; rw [dif_pos (by omega)] at this
            rw [this]; congr 1; exact congrArg w0 (Fin.ext (by dsimp only; omega))
          · have := hall ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩
            dsimp [splitE] at this; rw [dif_neg (by omega)] at this
            rw [this]; congr 1; exact congrArg w1 (Fin.ext (by dsimp only; omega))
        · rintro ⟨h0a, h1a⟩ j; dsimp [splitE]
          by_cases hj : j.val % 2 = 0
          · rw [dif_pos hj]; have := h0a ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
            rwa [show 2 * (j.val / 2) = j.val by omega] at this
          · rw [dif_neg hj]; have := h1a ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
            rwa [show 2 * (j.val / 2) + 1 = j.val by omega] at this
      -- Rewrite LHS as `(1 / M') * ∑ po ∈ allPos_even, indicator(w0, w1)`.
      let empP (y : ℕ) : ℝ :=
        if (∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val) ∧
           (∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val) then 1 else 0
      have hlhs : empLawOn Eeven h (splitE.symm (w0, w1)) =
          (1 / (M' : ℝ)) * ∑ po ∈ allPos.filter (fun po => (cut po.1 + po.2) % 2 = 0),
            empP (cut po.1 + po.2) := by
        unfold empLawOn; rw [hEeven_card, div_eq_inv_mul, one_div]; congr 1
        have hsum_e : ((Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitE.symm (w0, w1) j).val).card : ℝ) =
            ∑ y ∈ Eeven, empP y := by
          dsimp [empP]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; congr 1; ext y; simp only [Finset.mem_filter, hu_eq]
        rw [hsum_e]
        symm; apply Finset.sum_bij (fun po _ => cut po.1 + po.2)
        · intro po hpo
          have hm := Finset.mem_filter.mp hpo
          have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hm.1).1
          have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp hm.1).2
          have hcut := mono.monotone (show po.1 + 1 ≤ N by omega); rw [add] at hcut
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
        · intro a ha b hb heq
          have ha' := (Finset.mem_filter.mp ha).1; have hb' := (Finset.mem_filter.mp hb).1
          have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp ha').1
          have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp ha').2
          have hcut := mono.monotone (show a.1 + 1 ≤ N by omega); rw [add] at hcut
          obtain ⟨po₀, _, huniq⟩ := hbij_pos (cut a.1 + a.2) (Finset.mem_range.mpr (by omega))
          exact (huniq a ⟨ha', rfl⟩).trans (huniq b ⟨hb', heq.symm⟩).symm
        · intro y hy
          have hmf := Finset.mem_filter.mp hy
          obtain ⟨po, ⟨hpo, heq⟩, _⟩ := hbij_pos y hmf.1
          exact ⟨po, Finset.mem_filter.mpr ⟨hpo, heq ▸ hmf.2⟩, heq⟩
        · intro _ _; rfl
      rw [hlhs]
      -- Split `allPos_even` into `crossEven` and `intEven`, and fiber `intEven` over `rowOffsEven`.
      have hpart : ∑ po ∈ allPos.filter (fun po => (cut po.1 + po.2) % 2 = 0), empP (cut po.1 + po.2) =
          ∑ po ∈ crossEven, empP (cut po.1 + po.2) +
          ∑ ro ∈ rowOffsEven, ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (allPos.filter fun po => (cut po.1 + po.2) % 2 = 0)
          (fun po => (W po.1).length < po.2 + h)]
        congr 1
        · congr 1; ext po; simp only [crossEven, crossPos, Finset.mem_filter]; tauto
        · rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun po : Σ _p : ℕ, ℕ => (⟨fullRowOf po.1, po.2⟩ : Σ _ρ : ShortSig, ℕ))
            (t := rowOffsEven)
            (fun po hpo => by
              have h1 := Finset.mem_filter.mp hpo
              have h2 := Finset.mem_filter.mp h1.1
              have h3 := Finset.mem_sigma.mp h2.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ h3.1,
                Finset.mem_filter.mpr ⟨h3.2, by dsimp [fullRowOf]; omega⟩⟩, ?_⟩
              dsimp [fullRowOf]; omega)]
          apply Finset.sum_congr rfl; intro ro hro
          apply Finset.sum_bij (fun po _ => po.1)
          · intro po hpo
            have hf := Finset.mem_filter.mp hpo
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1,
              congrArg Sigma.fst hf.2⟩
          · intro a ha b hb heq
            have h1 := congrArg Sigma.snd (Finset.mem_filter.mp ha).2
            have h2 := congrArg Sigma.snd (Finset.mem_filter.mp hb).2
            exact Sigma.ext heq (heq_of_eq (h1.trans h2.symm))
          · intro p hp
            have hmp := Finset.mem_filter.mp hp
            have hro' := (Finset.mem_filter.mp hro).1
            have hev := (Finset.mem_filter.mp hro).2
            have hrm := Finset.mem_filter.mp (Finset.mem_sigma.mp hro').2
            have hplen : (W p).length = ro.1.1 := congrArg Prod.fst hmp.2
            have hpar : cut p % 2 = ro.1.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) hmp.2
            refine ⟨⟨p, ro.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨hmp.1, Finset.mem_range.mpr (by rw [hplen]; exact Finset.mem_range.mp hrm.1)⟩,
               by dsimp only; omega⟩, by dsimp only; rw [hplen]; omega⟩, Sigma.ext hmp.2 (heq_of_eq rfl)⟩, rfl⟩
          · intro po hpo; rw [congrArg Sigma.snd (Finset.mem_filter.mp hpo).2]
      rw [hpart, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro po _
        dsimp [empP, aOf', wI, RI]
        by_cases ha : (fun j : Fin h0 => (⟨D (cut po.1 + po.2 + 2 * j.val), bounded _⟩ : Fin 10)) = w0
        · have h0a : ∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val :=
            fun j => congrArg Fin.val (congrFun ha j)
          by_cases h1a : ∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val
          · simp only [ha, ↓reduceIte]; rw [if_pos ⟨h0a, h1a⟩, if_pos h1a, mul_one]
          · simp only [ha, ↓reduceIte]; rw [if_neg (fun h => h1a h.2), if_neg h1a, mul_zero]
        · have h0n : ¬∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val :=
            fun h => ha (funext fun j => Fin.ext (h j))
          simp only [ha, ↓reduceIte]; rw [if_neg (fun h => h0n h.1), mul_zero]
      · apply Finset.sum_congr rfl; intro ro hro
        have hro' := (Finset.mem_filter.mp hro).1
        have hev := (Finset.mem_filter.mp hro).2
        obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro').1
        have hne : (rowTerms N ro.1).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
        have hfor := (hrow_kl_eq ro hro').1
        have hrow_a : ∀ p ∈ rowTerms N ro.1,
            (∀ j : Fin h0, D (cut p + ro.2 + 2 * j.val) = (w0 j).val) ↔ aOf' (.inr ro) = w0 := by
          intro p hp; dsimp [aOf']; constructor
          · intro hall; funext j; apply Fin.ext; dsimp only
            have hf := hfor p hp ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩ (by dsimp only; omega)
            rw [← hf, Nat.mod_eq_of_lt (bounded _)]; exact hall j
          · intro heq j
            have hf := hfor p hp ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩ (by dsimp only; omega)
            have hlt10 : ro.1.2.2.getD (ro.2 + 2 * j.val) 0 < 10 := by rw [← hf]; exact bounded _
            have := congrArg Fin.val (congrFun heq j); dsimp only at this
            rw [Nat.mod_eq_of_lt hlt10] at this; exact hf.trans this
        dsimp [wI, RI]
        by_cases ha : aOf' (.inr ro) = w0
        · rw [if_pos ha]
          have hcard_eq : ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) =
              (((rowTerms N ro.1).filter fun p =>
                ∀ j : Fin h1, D (cut p + ro.2 + (2 * j.val + 1)) = (w1 j).val).card : ℝ) := by
            dsimp [empP]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext p; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hp, _, h1a⟩ => ⟨hp, h1a⟩, fun ⟨hp, h1a⟩ => ⟨hp, (hrow_a p hp).mpr ha, h1a⟩⟩
          rw [hcard_eq]
          have hne0 : ((rowTerms N ro.1).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
          field_simp [hM'r.ne', hne0]
        · rw [if_neg ha]
          have h0sum : ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by dsimp [empP]; rw [if_neg fun h => ha ((hrow_a p hp).mp h.1)]
          rw [h0sum, mul_zero]
    -- Also show `J₁ = empLaw M' h0`!
    have hJ1_eq : (fun w0 : Fin h0 → Fin 10 =>
        ∑ i ∈ Idx, if aOf' i = w0 then wI i else 0) = empLaw M' h0 := by
      funext w0
      have hm1 : (∑ i ∈ Idx, if aOf' i = w0 then wI i else 0) =
          ∑ w1 : Fin h1 → Fin 10, empLawOn Eeven h (splitE.symm (w0, w1)) := by
        have hJ_pt : ∀ p, _ = _ := fun p => congrFun hJ_eq p
        simp_rw [hJ_pt]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i hi
        by_cases hia : aOf' i = w0
        · simp only [hia, ↓reduceIte, ← Finset.mul_sum, hRI_sum i hi, mul_one]
        · simp [hia]
      rw [hm1]
      unfold empLawOn empLaw; rw [hEeven_card, ← Finset.sum_div]; congr 1
      have hsum_nat : ∑ w1 : Fin h1 → Fin 10,
          (Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitE.symm (w0, w1) j).val).card =
          ((Finset.range M').filter fun z => ∀ j : Fin h0, D (z + j.val) = (w0 j).val).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Eeven.filter fun y => ∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val)
          (t := (Finset.univ : Finset (Fin h1 → Fin 10)))
          (f := fun y (j : Fin h1) => ⟨D (y + (2 * j.val + 1)), bounded _⟩)
          (fun _ _ => Finset.mem_univ _)
        have hmatch : ∑ w1 : Fin h1 → Fin 10,
            (Eeven.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitE.symm (w0, w1) j).val).card =
            (Eeven.filter fun y => ∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val).card := by
          rw [hfib]
          apply Finset.sum_congr rfl; intro w1 _
          congr 1; ext y; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
          constructor
          · rintro ⟨hy, hall⟩; refine ⟨⟨hy, fun j => ?_⟩, fun j => ?_⟩
            · have := hall ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩
              dsimp [splitE] at this; rw [dif_pos (by omega)] at this
              rw [this]; congr 1; exact congrArg w0 (Fin.ext (by dsimp only; omega))
            · have := hall ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩
              dsimp [splitE] at this; rw [dif_neg (by omega)] at this
              rw [this]; congr 1; exact congrArg w1 (Fin.ext (by dsimp only; omega))
          · rintro ⟨⟨hy, h0a⟩, h1a⟩; refine ⟨hy, fun j => ?_⟩
            dsimp [splitE]; by_cases hj : j.val % 2 = 0
            · rw [dif_pos hj]; have := h0a ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
              rwa [show 2 * (j.val / 2) = j.val by omega] at this
            · rw [dif_neg hj]; have := h1a ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
              rwa [show 2 * (j.val / 2) + 1 = j.val by omega] at this
        rw [hmatch]
        apply Finset.card_bij (fun y _ => y / 2)
        · intro y hy
          have h1 := Finset.mem_filter.mp hy
          have hyr := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
          have hye := (Finset.mem_filter.mp h1.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M']; omega), fun j => ?_⟩
          rw [← copied (y / 2 + j.val), show 2 * (y / 2 + j.val) = y + 2 * j.val by omega]
          exact h1.2 j
        · intro y₁ h1 y₂ h2 heq
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
        · intro z hz
          have h1 := Finset.mem_filter.mp hz
          have hzr := Finset.mem_range.mp h1.1
          refine ⟨2 * z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by dsimp [M'] at hzr; omega), by omega⟩, fun j => ?_⟩, by omega⟩
          rw [show 2 * z + 2 * j.val = 2 * (z + j.val) by omega, copied]
          exact h1.2 j
      exact_mod_cast hsum_nat
    have hbd := klDiv_joint_mixture_bound Idx wI aOf' RI unifLaw unifLaw
      (fun i _ => by cases i <;> dsimp [wI] <;> positivity)
      hRI_nn hRI_sum
      (fun _ => by unfold unifLaw; positivity)
      (fun _ => by unfold unifLaw; positivity)
    dsimp only at hbd
    have hbd' : klDiv (fun p => empLawOn Eeven h (splitE.symm p)) (fun p => unifLaw p.1 * unifLaw p.2) ≤
        klDiv (empLaw M' h0) unifLaw + ∑ i ∈ Idx, wI i * klDiv (RI i) unifLaw := by
      refine le_trans (le_of_eq ?_) (hbd.trans (le_of_eq ?_))
      · congr 1; rw [hJ_eq]; funext p; apply Finset.sum_congr rfl; intro i _; by_cases h : aOf' i = p.1 <;> simp [h]
      · congr 2; rw [← hJ1_eq]; funext a; apply Finset.sum_congr rfl; intro i _; by_cases h : aOf' i = a <;> simp [h]
    refine hbd'.trans ?_
    rw [Finset.sum_disjSum]
    have hcross_le : ∑ po ∈ crossEven, wI (.inl po) * klDiv (RI (.inl po)) unifLaw ≤
        ((crossEven.card : ℝ) / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10) := by
      calc ∑ po ∈ crossEven, wI (.inl po) * klDiv (RI (.inl po)) unifLaw
          ≤ ∑ _po ∈ crossEven, (1 / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10) :=
            Finset.sum_le_sum fun po hpo =>
              mul_le_mul_of_nonneg_left
                (klDiv_unif_le_h_log10 _ (hRI_nn (.inl po) (Finset.mem_disjSum.mpr (.inl ⟨po, hpo, rfl⟩)))
                  (hRI_sum (.inl po) (Finset.mem_disjSum.mpr (.inl ⟨po, hpo, rfl⟩)))) (by dsimp [wI]; positivity)
        _ = ((crossEven.card : ℝ) / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hrows_eq : ∑ ro ∈ rowOffsEven, wI (.inr ro) * klDiv (RI (.inr ro)) unifLaw =
        (1 / (M' : ℝ)) * ∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ro hro
      have hro' := (Finset.mem_filter.mp hro).1
      have hev := (Finset.mem_filter.mp hro).2
      dsimp [wI, RI]; rw [(hrow_kl_eq ro hro').2.1 hev]; ring
    rw [hrows_eq]; unfold kl; linarith
  -- Bound `klDiv (empLawOn Eodd h) unifLaw` analogously (forced = `oddU : Fin h1 → Fin 10` on `{1..L/2}`):
  let SoddForced : Finset ℕ := (Finset.range (L / 2)).image (· + 1)
  have hSodd_card : SoddForced.card = L / 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hSodd_ne : SoddForced.Nonempty := Finset.card_pos.mp (by omega)
  have hOdd_bd : klDiv (empLawOn Eodd h) unifLaw ≤
      klDiv (empLawOn SoddForced h1) unifLaw +
      ((crossOdd.card : ℝ) / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10) +
      (1 / ((L / 2 : ℕ) : ℝ)) * ∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro := by
    rw [klDiv_unif_equiv splitO]
    have hcard_prod : (unifLaw : (Fin h1 → Fin 10) × (Fin h0 → Fin 10) → ℝ) =
        fun p => (unifLaw p.1 : ℝ) * (unifLaw p.2 : ℝ) := by
      funext p; unfold unifLaw; simp [Fintype.card_prod]; ring
    rw [hcard_prod]
    let Idx := Finset.disjSum crossOdd rowOffsOdd
    let wI : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → ℝ := Sum.elim
      (fun _ => 1 / ((L / 2 : ℕ) : ℝ))
      (fun ro => ((rowTerms N ro.1).card : ℝ) / ((L / 2 : ℕ) : ℝ))
    let aOf' : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → (Fin h1 → Fin 10) := Sum.elim
      (fun po j => ⟨D (cut po.1 + po.2 + (2 * j.val + 1)), bounded _⟩)
      (fun ro j => ⟨ro.1.2.2.getD (ro.2 + (2 * j.val + 1)) 0 % 10, Nat.mod_lt _ (by decide)⟩)
    let RI : (Σ _p : ℕ, ℕ) ⊕ (Σ _ρ : ShortSig, ℕ) → (Fin h0 → Fin 10) → ℝ := Sum.elim
      (fun po w0 => if ∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val then 1 else 0)
      (fun ro w0 => (((rowTerms N ro.1).filter fun p =>
        ∀ j : Fin h0, D (cut p + ro.2 + 2 * j.val) = (w0 j).val).card : ℝ) /
        ((rowTerms N ro.1).card : ℝ))
    have hRI_nn : ∀ i ∈ Idx, ∀ w0, 0 ≤ RI i w0 := by
      intro i _ w0; cases i <;> dsimp [RI]
      · split <;> norm_num
      · positivity
    have hRI_sum : ∀ i ∈ Idx, ∑ w0 : Fin h0 → Fin 10, RI i w0 = 1 := by
      intro i hi; cases i with
      | inl po =>
        dsimp [RI]
        have h1 : ∀ w0 : Fin h0 → Fin 10,
            (if ∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val then (1 : ℝ) else 0) =
            if w0 = (fun j : Fin h0 => ⟨D (cut po.1 + po.2 + 2 * j.val), bounded _⟩) then 1 else 0 := by
          intro w0; by_cases h1 : ∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val
          · have h2 : w0 = fun j => ⟨D (cut po.1 + po.2 + 2 * j.val), bounded _⟩ :=
              funext fun j => Fin.ext (h1 j).symm
            rw [if_pos h1, if_pos h2]
          · have h2 : w0 ≠ fun j => ⟨D (cut po.1 + po.2 + 2 * j.val), bounded _⟩ :=
              fun heq => h1 fun j => (congrArg Fin.val (congrFun heq j)).symm
            rw [if_neg h1, if_neg h2]
        rw [Finset.sum_congr rfl fun w0 _ => h1 w0]; simp
      | inr ro =>
        dsimp [RI]
        have hro_mem : ro ∈ rowOffsOdd := by
          rcases Finset.mem_disjSum.mp hi with ⟨_, _, h⟩ | ⟨_, hb, h⟩
          · cases h
          · cases h; exact hb
        have hro := (Finset.mem_filter.mp hro_mem).1
        obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro).1
        have hne : (rowTerms N ro.1).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
        rw [← Finset.sum_div]
        have htot : ∑ w0 : Fin h0 → Fin 10,
            ((rowTerms N ro.1).filter fun p => ∀ j : Fin h0, D (cut p + ro.2 + 2 * j.val) = (w0 j).val).card =
            (rowTerms N ro.1).card := by
          have := Finset.card_eq_sum_card_fiberwise
            (s := rowTerms N ro.1) (t := (Finset.univ : Finset (Fin h0 → Fin 10)))
            (f := fun p (j : Fin h0) => (⟨D (cut p + ro.2 + 2 * j.val), bounded _⟩ : Fin 10))
            (fun _ _ => Finset.mem_univ _)
          conv_rhs => rw [this]
          apply Finset.sum_congr rfl; intro w0 _
          congr 1; ext p; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
        have hne0 : ((rowTerms N ro.1).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
        rw [show (∑ w0 : Fin h0 → Fin 10,
            (((rowTerms N ro.1).filter fun p => ∀ j : Fin h0, D (cut p + ro.2 + 2 * j.val) = (w0 j).val).card : ℝ)) =
            ((rowTerms N ro.1).card : ℝ) by exact_mod_cast htot, div_self hne0]
    have hJ_eq : (fun p : (Fin h1 → Fin 10) × (Fin h0 → Fin 10) =>
        empLawOn Eodd h (splitO.symm p)) =
        (fun p => ∑ i ∈ Idx, if aOf' i = p.1 then wI i * RI i p.2 else 0) := by
      funext ⟨w1, w0⟩
      rw [Finset.sum_disjSum]
      have hu_eq : ∀ y : ℕ,
          (∀ j : Fin h, D (y + j.val) = (splitO.symm (w1, w0) j).val) ↔
          (∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val) ∧
          (∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val) := by
        intro y; constructor
        · intro hall; refine ⟨fun j => ?_, fun j => ?_⟩
          · have := hall ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩
            dsimp [splitO, splitE] at this; rw [dif_neg (by omega)] at this
            rw [this]; congr 1; exact congrArg w1 (Fin.ext (by dsimp only; omega))
          · have := hall ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩
            dsimp [splitO, splitE] at this; rw [dif_pos (by omega)] at this
            rw [this]; congr 1; exact congrArg w0 (Fin.ext (by dsimp only; omega))
        · rintro ⟨h1a, h0a⟩ j; dsimp [splitO, splitE]
          by_cases hj : j.val % 2 = 0
          · rw [dif_pos hj]; have := h0a ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
            rwa [show 2 * (j.val / 2) = j.val by omega] at this
          · rw [dif_neg hj]; have := h1a ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
            rwa [show 2 * (j.val / 2) + 1 = j.val by omega] at this
      let empP (y : ℕ) : ℝ :=
        if (∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val) ∧
           (∀ j : Fin h0, D (y + 2 * j.val) = (w0 j).val) then 1 else 0
      have hlhs : empLawOn Eodd h (splitO.symm (w1, w0)) =
          (1 / ((L / 2 : ℕ) : ℝ)) * ∑ po ∈ allPos.filter (fun po => (cut po.1 + po.2) % 2 ≠ 0),
            empP (cut po.1 + po.2) := by
        unfold empLawOn; rw [hEodd_card, div_eq_inv_mul, one_div]; congr 1
        have hsum_e : ((Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitO.symm (w1, w0) j).val).card : ℝ) =
            ∑ y ∈ Eodd, empP y := by
          dsimp [empP]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; congr 1; ext y; simp only [Finset.mem_filter, hu_eq]
        rw [hsum_e]
        symm; apply Finset.sum_bij (fun po _ => cut po.1 + po.2)
        · intro po hpo
          have hm := Finset.mem_filter.mp hpo
          have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hm.1).1
          have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp hm.1).2
          have hcut := mono.monotone (show po.1 + 1 ≤ N by omega); rw [add] at hcut
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
        · intro a ha b hb heq
          have ha' := (Finset.mem_filter.mp ha).1; have hb' := (Finset.mem_filter.mp hb).1
          have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp ha').1
          have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp ha').2
          have hcut := mono.monotone (show a.1 + 1 ≤ N by omega); rw [add] at hcut
          obtain ⟨po₀, _, huniq⟩ := hbij_pos (cut a.1 + a.2) (Finset.mem_range.mpr (by omega))
          exact (huniq a ⟨ha', rfl⟩).trans (huniq b ⟨hb', heq.symm⟩).symm
        · intro y hy
          have hmf := Finset.mem_filter.mp hy
          obtain ⟨po, ⟨hpo, heq⟩, _⟩ := hbij_pos y hmf.1
          exact ⟨po, Finset.mem_filter.mpr ⟨hpo, heq ▸ hmf.2⟩, heq⟩
        · intro _ _; rfl
      rw [hlhs]
      have hpart : ∑ po ∈ allPos.filter (fun po => (cut po.1 + po.2) % 2 ≠ 0), empP (cut po.1 + po.2) =
          ∑ po ∈ crossOdd, empP (cut po.1 + po.2) +
          ∑ ro ∈ rowOffsOdd, ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (allPos.filter fun po => (cut po.1 + po.2) % 2 ≠ 0)
          (fun po => (W po.1).length < po.2 + h)]
        congr 1
        · congr 1; ext po; simp only [crossOdd, crossPos, Finset.mem_filter]; tauto
        · rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun po : Σ _p : ℕ, ℕ => (⟨fullRowOf po.1, po.2⟩ : Σ _ρ : ShortSig, ℕ))
            (t := rowOffsOdd)
            (fun po hpo => by
              have h1 := Finset.mem_filter.mp hpo
              have h2 := Finset.mem_filter.mp h1.1
              have h3 := Finset.mem_sigma.mp h2.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ h3.1,
                Finset.mem_filter.mpr ⟨h3.2, by dsimp [fullRowOf]; omega⟩⟩, ?_⟩
              dsimp [fullRowOf]; omega)]
          apply Finset.sum_congr rfl; intro ro hro
          apply Finset.sum_bij (fun po _ => po.1)
          · intro po hpo
            have hf := Finset.mem_filter.mp hpo
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1,
              congrArg Sigma.fst hf.2⟩
          · intro a ha b hb heq
            have h1 := congrArg Sigma.snd (Finset.mem_filter.mp ha).2
            have h2 := congrArg Sigma.snd (Finset.mem_filter.mp hb).2
            exact Sigma.ext heq (heq_of_eq (h1.trans h2.symm))
          · intro p hp
            have hmp := Finset.mem_filter.mp hp
            have hro' := (Finset.mem_filter.mp hro).1
            have hodd_o := (Finset.mem_filter.mp hro).2
            have hrm := Finset.mem_filter.mp (Finset.mem_sigma.mp hro').2
            have hplen : (W p).length = ro.1.1 := congrArg Prod.fst hmp.2
            have hpar : cut p % 2 = ro.1.2.1.val := congrArg (fun z : ShortSig => z.2.1.val) hmp.2
            refine ⟨⟨p, ro.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨hmp.1, Finset.mem_range.mpr (by rw [hplen]; exact Finset.mem_range.mp hrm.1)⟩,
               by dsimp only; omega⟩, by dsimp only; rw [hplen]; omega⟩, Sigma.ext hmp.2 (heq_of_eq rfl)⟩, rfl⟩
          · intro po hpo; rw [congrArg Sigma.snd (Finset.mem_filter.mp hpo).2]
      rw [hpart, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro po _
        dsimp [empP, aOf', wI, RI]
        by_cases ha : (fun j : Fin h1 => (⟨D (cut po.1 + po.2 + (2 * j.val + 1)), bounded _⟩ : Fin 10)) = w1
        · have h1a : ∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val :=
            fun j => congrArg Fin.val (congrFun ha j)
          by_cases h0a : ∀ j : Fin h0, D (cut po.1 + po.2 + 2 * j.val) = (w0 j).val
          · simp only [ha, ↓reduceIte]; rw [if_pos ⟨h1a, h0a⟩, if_pos h0a, mul_one]
          · simp only [ha, ↓reduceIte]; rw [if_neg (fun h => h0a h.2), if_neg h0a, mul_zero]
        · have h1n : ¬∀ j : Fin h1, D (cut po.1 + po.2 + (2 * j.val + 1)) = (w1 j).val :=
            fun h => ha (funext fun j => Fin.ext (h j))
          simp only [ha, ↓reduceIte]; rw [if_neg (fun h => h1n h.1), mul_zero]
      · apply Finset.sum_congr rfl; intro ro hro
        have hro' := (Finset.mem_filter.mp hro).1
        have hodd_o := (Finset.mem_filter.mp hro).2
        obtain ⟨p₀, hp₀N, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hro').1
        have hne : (rowTerms N ro.1).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀N, hp₀e⟩⟩
        have hfor := (hrow_kl_eq ro hro').1
        have hrow_a : ∀ p ∈ rowTerms N ro.1,
            (∀ j : Fin h1, D (cut p + ro.2 + (2 * j.val + 1)) = (w1 j).val) ↔ aOf' (.inr ro) = w1 := by
          intro p hp; dsimp [aOf']; constructor
          · intro hall; funext j; apply Fin.ext; dsimp only
            have hf := hfor p hp ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩ (by dsimp only; omega)
            rw [← hf, Nat.mod_eq_of_lt (bounded _)]; exact hall j
          · intro heq j
            have hf := hfor p hp ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩ (by dsimp only; omega)
            have hlt10 : ro.1.2.2.getD (ro.2 + (2 * j.val + 1)) 0 < 10 := by rw [← hf]; exact bounded _
            have := congrArg Fin.val (congrFun heq j); dsimp only at this
            rw [Nat.mod_eq_of_lt hlt10] at this; exact hf.trans this
        dsimp [wI, RI]
        by_cases ha : aOf' (.inr ro) = w1
        · rw [if_pos ha]
          have hcard_eq : ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) =
              (((rowTerms N ro.1).filter fun p =>
                ∀ j : Fin h0, D (cut p + ro.2 + 2 * j.val) = (w0 j).val).card : ℝ) := by
            dsimp [empP]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext p; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hp, _, h0a⟩ => ⟨hp, h0a⟩, fun ⟨hp, h0a⟩ => ⟨hp, (hrow_a p hp).mpr ha, h0a⟩⟩
          rw [hcard_eq]
          have hne0 : ((rowTerms N ro.1).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
          field_simp [hL2r.ne', hne0]
        · rw [if_neg ha]
          have h0sum : ∑ p ∈ rowTerms N ro.1, empP (cut p + ro.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by dsimp [empP]; rw [if_neg fun h => ha ((hrow_a p hp).mp h.1)]
          rw [h0sum, mul_zero]
    have hJ1_eq : (fun w1 : Fin h1 → Fin 10 =>
        ∑ i ∈ Idx, if aOf' i = w1 then wI i else 0) = empLawOn SoddForced h1 := by
      funext w1
      have hm1 : (∑ i ∈ Idx, if aOf' i = w1 then wI i else 0) =
          ∑ w0 : Fin h0 → Fin 10, empLawOn Eodd h (splitO.symm (w1, w0)) := by
        have hJ_pt : ∀ p, _ = _ := fun p => congrFun hJ_eq p
        simp_rw [hJ_pt]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i hi
        by_cases hia : aOf' i = w1
        · simp only [hia, ↓reduceIte, ← Finset.mul_sum, hRI_sum i hi, mul_one]
        · simp [hia]
      rw [hm1]
      unfold empLawOn; rw [hEodd_card, hSodd_card, ← Finset.sum_div]; congr 1
      have hsum_nat : ∑ w0 : Fin h0 → Fin 10,
          (Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitO.symm (w1, w0) j).val).card =
          (SoddForced.filter fun z => ∀ j : Fin h1, D (z + j.val) = (w1 j).val).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Eodd.filter fun y => ∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val)
          (t := (Finset.univ : Finset (Fin h0 → Fin 10)))
          (f := fun y (j : Fin h0) => ⟨D (y + 2 * j.val), bounded _⟩)
          (fun _ _ => Finset.mem_univ _)
        have hmatch : ∑ w0 : Fin h0 → Fin 10,
            (Eodd.filter fun y => ∀ j : Fin h, D (y + j.val) = (splitO.symm (w1, w0) j).val).card =
            (Eodd.filter fun y => ∀ j : Fin h1, D (y + (2 * j.val + 1)) = (w1 j).val).card := by
          rw [hfib]
          apply Finset.sum_congr rfl; intro w0 _
          congr 1; ext y; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
          constructor
          · rintro ⟨hy, hall⟩; refine ⟨⟨hy, fun j => ?_⟩, fun j => ?_⟩
            · have := hall ⟨2 * j.val + 1, by have := j.isLt; dsimp [h1] at *; omega⟩
              dsimp [splitO, splitE] at this; rw [dif_neg (by omega)] at this
              rw [this]; congr 1; exact congrArg w1 (Fin.ext (by dsimp only; omega))
            · have := hall ⟨2 * j.val, by have := j.isLt; dsimp [h0] at *; omega⟩
              dsimp [splitO, splitE] at this; rw [dif_pos (by omega)] at this
              rw [this]; congr 1; exact congrArg w0 (Fin.ext (by dsimp only; omega))
          · rintro ⟨⟨hy, h1a⟩, h0a⟩; refine ⟨hy, fun j => ?_⟩
            dsimp [splitO, splitE]; by_cases hj : j.val % 2 = 0
            · rw [dif_pos hj]; have := h0a ⟨j.val / 2, by have := j.isLt; dsimp [h0]; omega⟩
              rwa [show 2 * (j.val / 2) = j.val by omega] at this
            · rw [dif_neg hj]; have := h1a ⟨j.val / 2, by have := j.isLt; dsimp [h1]; omega⟩
              rwa [show 2 * (j.val / 2) + 1 = j.val by omega] at this
        rw [hmatch]
        apply Finset.card_bij (fun y _ => y / 2 + 1)
        · intro y hy
          have h1 := Finset.mem_filter.mp hy
          have hyr := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
          have hyo := (Finset.mem_filter.mp h1.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y / 2, Finset.mem_range.mpr (by omega), rfl⟩,
            fun j => ?_⟩
          rw [← copied (y / 2 + 1 + j.val), show 2 * (y / 2 + 1 + j.val) = y + (2 * j.val + 1) by omega]
          exact h1.2 j
        · intro y₁ h1 y₂ h2 heq
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
        · intro z hz
          have h1 := Finset.mem_filter.mp hz
          obtain ⟨z0, hz0r, rfl⟩ := Finset.mem_image.mp h1.1
          have hz0 := Finset.mem_range.mp hz0r
          refine ⟨2 * z0 + 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega⟩, fun j => ?_⟩, by omega⟩
          rw [show 2 * z0 + 1 + (2 * j.val + 1) = 2 * (z0 + 1 + j.val) by omega, copied]
          exact h1.2 j
      exact_mod_cast hsum_nat
    have hbd := klDiv_joint_mixture_bound Idx wI aOf' RI unifLaw unifLaw
      (fun i _ => by cases i <;> dsimp [wI] <;> positivity)
      hRI_nn hRI_sum
      (fun _ => by unfold unifLaw; positivity)
      (fun _ => by unfold unifLaw; positivity)
    dsimp only at hbd
    have hbd' : klDiv (fun p => empLawOn Eodd h (splitO.symm p)) (fun p => unifLaw p.1 * unifLaw p.2) ≤
        klDiv (empLawOn SoddForced h1) unifLaw + ∑ i ∈ Idx, wI i * klDiv (RI i) unifLaw := by
      refine le_trans (le_of_eq ?_) (hbd.trans (le_of_eq ?_))
      · congr 1; rw [hJ_eq]; funext p; apply Finset.sum_congr rfl; intro i _; by_cases h : aOf' i = p.1 <;> simp [h]
      · congr 2; rw [← hJ1_eq]; funext a; apply Finset.sum_congr rfl; intro i _; by_cases h : aOf' i = a <;> simp [h]
    refine hbd'.trans ?_
    rw [Finset.sum_disjSum]
    have hcross_le : ∑ po ∈ crossOdd, wI (.inl po) * klDiv (RI (.inl po)) unifLaw ≤
        ((crossOdd.card : ℝ) / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10) := by
      calc ∑ po ∈ crossOdd, wI (.inl po) * klDiv (RI (.inl po)) unifLaw
          ≤ ∑ _po ∈ crossOdd, (1 / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10) :=
            Finset.sum_le_sum fun po hpo =>
              mul_le_mul_of_nonneg_left
                (klDiv_unif_le_h_log10 _ (hRI_nn (.inl po) (Finset.mem_disjSum.mpr (.inl ⟨po, hpo, rfl⟩)))
                  (hRI_sum (.inl po) (Finset.mem_disjSum.mpr (.inl ⟨po, hpo, rfl⟩)))) (by dsimp [wI]; positivity)
        _ = ((crossOdd.card : ℝ) / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hrows_eq : ∑ ro ∈ rowOffsOdd, wI (.inr ro) * klDiv (RI (.inr ro)) unifLaw =
        (1 / ((L / 2 : ℕ) : ℝ)) * ∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ro hro
      have hro' := (Finset.mem_filter.mp hro).1
      have hodd_o := (Finset.mem_filter.mp hro).2
      dsimp [wI, RI]; rw [(hrow_kl_eq ro hro').2.2 hodd_o]; ring
    rw [hrows_eq]; linarith
  -- Step 5: Relate `empLawOn SoddForced h1` to `kl M' h1` via `range (L / 2 + 1)`.
  have hSodd_to_M' :
      ((L / 2 : ℕ) : ℝ) / (L : ℝ) * klDiv (empLawOn SoddForced h1) unifLaw ≤
      (1 / 2 : ℝ) * kl M' h1 + (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10) / (L : ℝ) := by
    let Sbig := Finset.range (L / 2 + 1)
    have hsub1 : SoddForced ⊆ Sbig := by
      intro z hz; obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz0; omega)
    have hsub2 : Finset.range M' ⊆ Sbig := Finset.range_mono (by dsimp [M']; omega)
    have hdrop := klDiv_subset_drop hsub1 hSodd_ne h1
    have hadd := klDiv_subset_add hsub2 ⟨0, Finset.mem_range.mpr hM'pos⟩ h1
    have hSbig_card : Sbig.card = L / 2 + 1 := Finset.card_range _
    rw [hSbig_card, hSodd_card] at hdrop
    rw [hSbig_card, Finset.card_range, empLawOn_range M' h1] at hadd
    have hdiff1 : L / 2 + 1 - L / 2 = 1 := by omega
    have hdiff2 : L / 2 + 1 - M' ≤ 1 := by dsimp [M']; omega
    rw [hdiff1, Nat.cast_one] at hdrop
    have hlog_le : Real.log ((L / 2 + 1 : ℕ) : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : L / 2 + 1 ≤ L))
    have hdrop' : klDiv (empLawOn SoddForced h1) unifLaw ≤
        klDiv (empLawOn Sbig h1) unifLaw + (1 / ((L / 2 : ℕ) : ℝ)) * (Real.log (L : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left (by linarith : Real.log ((L / 2 + 1 : ℕ) : ℝ) + 1 ≤ Real.log (L : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ 1 / ((L / 2 : ℕ) : ℝ))
      linarith
    have hadd' : klDiv (empLawOn Sbig h1) unifLaw ≤
        kl M' h1 + (1 / ((L / 2 : ℕ) : ℝ)) * ((h1 : ℝ) * Real.log 10) := by
      have hnum : ((L / 2 + 1 - M' : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hdiff2
      have hden : ((L / 2 : ℕ) : ℝ) ≤ ((L / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L / 2 ≤ L / 2 + 1)
      have hrat : ((L / 2 + 1 - M' : ℕ) : ℝ) / ((L / 2 + 1 : ℕ) : ℝ) ≤ 1 / ((L / 2 : ℕ) : ℝ) :=
        div_le_div₀ (by norm_num) hnum hL2r hden
      have := mul_le_mul_of_nonneg_right hrat (by positivity : 0 ≤ (h1 : ℝ) * Real.log 10)
      unfold kl; linarith
    have hcomb : klDiv (empLawOn SoddForced h1) unifLaw ≤
        kl M' h1 + (1 / ((L / 2 : ℕ) : ℝ)) * (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hL2r.le hLr.le)
    have hkl_nn : 0 ≤ kl M' h1 :=
      gibbs_ineq _ _ (empLaw_nonneg M' h1) (fun _ => by unfold unifLaw; positivity)
        (sum_empLaw hM'pos h1) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have hhalf : ((L / 2 : ℕ) : ℝ) / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLr (by norm_num)]
      have : (2 * (L / 2) : ℕ) ≤ L := by omega
      have : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hterm1 : ((L / 2 : ℕ) : ℝ) / (L : ℝ) * kl M' h1 ≤ (1 / 2 : ℝ) * kl M' h1 :=
      mul_le_mul_of_nonneg_right hhalf hkl_nn
    have hterm2 : ((L / 2 : ℕ) : ℝ) / (L : ℝ) *
        ((1 / ((L / 2 : ℕ) : ℝ)) * (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10)) =
        (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10) / (L : ℝ) := by
      field_simp [hL2r.ne', hLr.ne']
    have hmul_eq : ((L / 2 : ℕ) : ℝ) / (L : ℝ) *
        (kl M' h1 + (1 / ((L / 2 : ℕ) : ℝ)) * (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10)) =
        ((L / 2 : ℕ) : ℝ) / (L : ℝ) * kl M' h1 +
        ((L / 2 : ℕ) : ℝ) / (L : ℝ) *
          ((1 / ((L / 2 : ℕ) : ℝ)) * (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10)) := by ring
    exact hmul.trans (by rw [hmul_eq]; exact add_le_add hterm1 hterm2.le)
  -- Step 6: Combine `hEven_bd`, `hOdd_bd`, `hSodd_to_M'`, and `hkl_sum_nat`!
  have hlog10_lt3 : Real.log 10 ≤ 3 := by
    have h10 : (10 : ℝ) ≤ Real.exp 3 := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      norm_num at h3; linarith
    calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
      _ = 3 := Real.log_exp 3
  have hEven_mul := mul_le_mul_of_nonneg_left hEven_bd (div_nonneg hM'r.le hLr.le)
  have hOdd_mul := mul_le_mul_of_nonneg_left hOdd_bd (div_nonneg hL2r.le hLr.le)
  have hEven_kl0 : ((M' : ℝ) / (L : ℝ)) * kl M' h0 ≤
      (1 / 2 : ℝ) * kl M' h0 + ((h0 : ℝ) * Real.log 10) / (L : ℝ) := by
    have hM'le : (M' : ℝ) / (L : ℝ) ≤ 1 / 2 + 1 / (L : ℝ) := by
      have hnat : 2 * M' ≤ L + 2 := by dsimp [M']; omega
      have hreal : 2 * (M' : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hnat
      rw [show (1 / 2 : ℝ) + 1 / (L : ℝ) = ((L : ℝ) + 2) / (2 * (L : ℝ)) by field_simp [hLr.ne']]
      rw [div_le_div_iff₀ hLr (by positivity)]
      have := mul_le_mul_of_nonneg_right hreal hLr.le
      linarith only [this]
    have hkl0_nn : 0 ≤ kl M' h0 :=
      gibbs_ineq _ _ (empLaw_nonneg M' h0) (fun _ => by unfold unifLaw; positivity)
        (sum_empLaw hM'pos h0) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
    have hkl0_le : kl M' h0 ≤ (h0 : ℝ) * Real.log 10 :=
      klDiv_unif_le_h_log10 _ (empLaw_nonneg M' h0) (sum_empLaw hM'pos h0)
    have h1 := mul_le_mul_of_nonneg_right hM'le hkl0_nn
    have h2 := mul_le_mul_of_nonneg_left hkl0_le (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
    have hrew : (1 / 2 + 1 / (L : ℝ)) * kl M' h0 = (1 / 2 : ℝ) * kl M' h0 + (1 / (L : ℝ)) * kl M' h0 := by ring
    simp only [one_div_mul_eq_div] at h2 hrew
    linarith only [h1, h2, hrew]
  have hcross_tot :
      ((M' : ℝ) / (L : ℝ)) * (((crossEven.card : ℝ) / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10)) +
      (((L / 2 : ℕ) : ℝ) / (L : ℝ)) * (((crossOdd.card : ℝ) / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10)) ≤
      3 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) := by
    have hsimp1 : ((M' : ℝ) / (L : ℝ)) * (((crossEven.card : ℝ) / (M' : ℝ)) * ((h1 : ℝ) * Real.log 10)) =
        ((crossEven.card : ℝ) * ((h1 : ℝ) * Real.log 10)) / (L : ℝ) := by
      generalize (crossEven.card : ℝ) = c; generalize ((h1 : ℝ) * Real.log 10) = t
      field_simp [hM'r.ne', hLr.ne']
    have hsimp2 : (((L / 2 : ℕ) : ℝ) / (L : ℝ)) * (((crossOdd.card : ℝ) / ((L / 2 : ℕ) : ℝ)) * ((h0 : ℝ) * Real.log 10)) =
        ((crossOdd.card : ℝ) * ((h0 : ℝ) * Real.log 10)) / (L : ℝ) := by
      generalize (crossOdd.card : ℝ) = c; generalize ((h0 : ℝ) * Real.log 10) = t
      field_simp [hL2r.ne', hLr.ne']
    rw [hsimp1, hsimp2, ← add_div]
    apply div_le_div_of_nonneg_right _ hLr.le
    have hh0 : (h0 : ℝ) ≤ h := by exact_mod_cast (by dsimp [h0]; omega : h0 ≤ h)
    have hh1 : (h1 : ℝ) ≤ h := by exact_mod_cast (by dsimp [h1]; omega : h1 ≤ h)
    have hdisj : Disjoint crossEven crossOdd :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : crossEven ∪ crossOdd = crossPos := by
      ext po; simp only [Finset.mem_union, crossEven, crossOdd, Finset.mem_filter]
      by_cases hpar : (cut po.1 + po.2) % 2 = 0 <;> tauto
    have hcard_sum : (crossEven.card : ℝ) + (crossOdd.card : ℝ) ≤ (h : ℝ) * (N : ℝ) := by
      have : crossEven.card + crossOdd.card = crossPos.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact_mod_cast (this.le.trans hcross_card)
    have h1l : (crossEven.card : ℝ) * ((h1 : ℝ) * Real.log 10) ≤ (crossEven.card : ℝ) * ((h : ℝ) * 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hh1 hlog10_lt3 (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)
    have h2l : (crossOdd.card : ℝ) * ((h0 : ℝ) * Real.log 10) ≤ (crossOdd.card : ℝ) * ((h : ℝ) * 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hh0 hlog10_lt3 (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)
    calc (crossEven.card : ℝ) * ((h1 : ℝ) * Real.log 10) +
          (crossOdd.card : ℝ) * ((h0 : ℝ) * Real.log 10)
        ≤ ((crossEven.card : ℝ) + (crossOdd.card : ℝ)) * ((h : ℝ) * 3) := by linarith
      _ ≤ ((h : ℝ) * (N : ℝ)) * ((h : ℝ) * 3) := mul_le_mul_of_nonneg_right hcard_sum (by positivity)
      _ = 3 * (h : ℝ) ^ 2 * (N : ℝ) := by ring
  have hrow_tot :
      ((M' : ℝ) / (L : ℝ)) * ((1 / (M' : ℝ)) * ∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro) +
      (((L / 2 : ℕ) : ℝ) / (L : ℝ)) * ((1 / ((L / 2 : ℕ) : ℝ)) * ∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro) ≤
      284 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) := by
    have hsimp1 : ((M' : ℝ) / (L : ℝ)) * ((1 / (M' : ℝ)) * ∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro) =
        (∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro) / (L : ℝ) := by
      generalize ∑ ro ∈ rowOffsEven, ((rowTerms N ro.1).card : ℝ) * rowKL ro = S
      field_simp [hM'r.ne', hLr.ne']
    have hsimp2 : (((L / 2 : ℕ) : ℝ) / (L : ℝ)) * ((1 / ((L / 2 : ℕ) : ℝ)) * ∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro) =
        (∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro) / (L : ℝ) := by
      generalize ∑ ro ∈ rowOffsOdd, ((rowTerms N ro.1).card : ℝ) * rowKL ro = S
      field_simp [hL2r.ne', hLr.ne']
    rw [hsimp1, hsimp2, ← add_div]
    apply div_le_div_of_nonneg_right _ hLr.le
    have hdisj : Disjoint rowOffsEven rowOffsOdd :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : rowOffsEven ∪ rowOffsOdd = rowOffs' := by
      ext ro; simp only [Finset.mem_union, rowOffsEven, rowOffsOdd, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : (ro.1.2.1.val + ro.2) % 2 = 0
        · left; exact ⟨h, hp⟩
        · right; exact ⟨h, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    calc ∑ ro ∈ rowOffs', ((rowTerms N ro.1).card : ℝ) * rowKL ro
        ≤ 284 * (h : ℝ) * (N : ℝ) := hkl_sum_nat
      _ ≤ 284 * (h : ℝ) * (N : ℝ) * (h : ℝ) := le_mul_of_one_le_right (by positivity) hh1
      _ = 284 * (h : ℝ) ^ 2 * (N : ℝ) := by ring
  have htail_le :
      ((h0 : ℝ) * Real.log 10) / (L : ℝ) + (Real.log (L : ℝ) + 1 + (h1 : ℝ) * Real.log 10) / (L : ℝ) ≤
      (4 * (h : ℝ) + Real.log (L : ℝ) + 1) / (L : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hLr.le
    have hsum_h : (h0 : ℝ) + (h1 : ℝ) = (h : ℝ) := by exact_mod_cast (by dsimp [h0, h1]; omega : h0 + h1 = h)
    have h3h : ((h0 : ℝ) + (h1 : ℝ)) * Real.log 10 ≤ 3 * (h : ℝ) := by
      rw [hsum_h, mul_comm (3 : ℝ)]; exact mul_le_mul_of_nonneg_left hlog10_lt3 (Nat.cast_nonneg h)
    rw [add_mul] at h3h
    have h1h : (0 : ℝ) ≤ (h : ℝ) := by positivity
    linarith only [h3h, h1h]
  have h287 : 3 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) + 284 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) =
      287 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) := by ring
  dsimp only [h0, h1] at hEven_kl0 hSodd_to_M'
  rw [mul_add, mul_add] at hEven_mul hOdd_mul
  linarith only [hparity_cvx, hEven_mul, hOdd_mul, hEven_kl0, hSodd_to_M', hcross_tot, hrow_tot, htail_le, h287]

/-! ## Main quantitative KL normality theorem & corollaries -/

/-- Main quantitative KL-divergence normality theorem:
for all `M ≥ 2` and `h ≥ 1`, `kl M h ≤ 25000 * h^2 / log₂ M`. -/
theorem kl_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    kl M h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  induction M using Nat.strong_induction_on generalizing h with
  | h M ih =>
    have hlogM_pos : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < M))
    have hlog10_lt3 : Real.log 10 ≤ 3 := by
      have h10 : (10 : ℝ) ≤ Real.exp 3 := by
        have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h3
        norm_num at h3; linarith
      calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
        _ = 3 := Real.log_exp 3
    have htriv : kl M h ≤ 3 * (h : ℝ) := by
      have h1 := klDiv_unif_le_h_log10 (empLaw M h) (empLaw_nonneg M h) (sum_empLaw (by omega) h)
      have h2 := mul_le_mul_of_nonneg_left hlog10_lt3 (Nat.cast_nonneg h)
      unfold kl; linarith
    -- Base case: `M < 2^20` (so `log₂ M ≤ 20`, hence `3 * h ≤ 25000 * h^2 / 20`).
    by_cases hbase : 2 ^ 20 ≤ M
    swap
    · have hlog_le : Real.logb 2 (M : ℝ) ≤ 20 := by
        have hMlt : (M : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by exact_mod_cast (by omega : M ≤ 2 ^ 20)
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hMlt
        simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
      have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have hh_sq : (h : ℝ) ≤ (h : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hh1
      have hdiv_ge : (1250 : ℝ) * (h : ℝ) ^ 2 ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
        rw [le_div_iff₀ hlogM_pos]
        have := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1250 * (h : ℝ) ^ 2)
        linarith
      linarith
    -- Locate `k` with `cut k ≤ M - 1 < cut (k + 1)` and set `N := k + 1`, `L := cut N`, `M' := (L + 1) / 2`.
    obtain ⟨k, hlo, hhi⟩ := locate (M - 1)
    let N := k + 1
    let L := cut N
    let M' := (L + 1) / 2
    have hML : M ≤ L := by dsimp [L, N]; omega
    have hLM_gap : L - M ≤ (W k).length := by dsimp [L, N]; rw [add]; omega
    have hN_ge : 2 ^ 16 ≤ N := by
      by_contra! hNlt
      have hcut_le : L ≤ cut (2 ^ 16) := mono.monotone (by omega)
      have hbound := cut_le_two_log10 (2 ^ 16)
      have hlog16 : Nat.log 10 (2 ^ 16) ≤ 5 := by
        apply Nat.lt_succ_iff.mp
        exact Nat.log_lt_of_lt_pow (by decide) (by norm_num)
      omega
    have hL_ge : 2 ^ 20 ≤ L := hbase.trans hML
    have hN_le_L : N ≤ L := longer_tape N
    have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hlogL_ge : (20 : ℝ) ≤ Real.logb 2 (L : ℝ) := by
      have : (2 : ℝ) ^ (20 : ℕ) ≤ L := by exact_mod_cast hL_ge
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hlogM_ge : (20 : ℝ) ≤ Real.logb 2 (M : ℝ) := by
      have : (2 : ℝ) ^ (20 : ℕ) ≤ M := by exact_mod_cast hbase
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hlogML : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (L : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by exact_mod_cast hML)
    have hratio : (N : ℝ) / (L : ℝ) ≤ 32 / Real.logb 2 (L : ℝ) := by
      rw [div_le_div_iff₀ hLr (by linarith)]
      exact cut_mul_log2_le hN_ge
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
    have hrec0 : kl M' ((h + 1) / 2) ≤
        25000 * ((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ) :=
      ih M' hM'_lt hM'_ge2 (by omega)
    have hrec1 : kl M' (h / 2) ≤
        25000 * (((h / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ) := by
      by_cases hh1 : h = 1
      · subst hh1; simp [kl_zero_right (by omega : 0 < M')]
      · exact ih M' hM'_lt hM'_ge2 (by omega)
    -- Contraction: `(1/2) * (a^2 + b^2) / log₂ M' ≤ (5/9) * h^2 / log₂ M` since `a + b = h ⇒ a^2 + b^2 ≤ h^2`!
    have hshrink :
        (1 / 2 : ℝ) * (25000 * ((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ)) +
        (1 / 2 : ℝ) * (25000 * (((h / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ)) ≤
        (5 / 9 : ℝ) * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
      have hsq_sum : ((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 + (((h / 2 : ℕ) : ℝ)) ^ 2 ≤ (h : ℝ) ^ 2 := by
        have hsum : ((((h + 1) / 2 : ℕ) : ℝ)) + (((h / 2 : ℕ) : ℝ)) = (h : ℝ) := by
          exact_mod_cast (by omega : (h + 1) / 2 + h / 2 = h)
        have hprod_nn : 0 ≤ 2 * ((((h + 1) / 2 : ℕ) : ℝ)) * (((h / 2 : ℕ) : ℝ)) := by positivity
        have hsq_id : ((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 + (((h / 2 : ℕ) : ℝ)) ^ 2 +
            2 * ((((h + 1) / 2 : ℕ) : ℝ)) * (((h / 2 : ℕ) : ℝ)) =
            (((((h + 1) / 2 : ℕ) : ℝ)) + (((h / 2 : ℕ) : ℝ))) ^ 2 := by ring
        rw [hsum] at hsq_id
        linarith only [hsq_id, hprod_nn]
      have hden_inv : 1 / Real.logb 2 (M' : ℝ) ≤ (10 / 9 : ℝ) * (1 / Real.logb 2 (M : ℝ)) := by
        rw [show (10 / 9 : ℝ) * (1 / Real.logb 2 (M : ℝ)) = 1 / ((9 / 10 : ℝ) * Real.logb 2 (M : ℝ)) by
          field_simp [hlogM_pos.ne']]
        exact one_div_le_one_div_of_le (by positivity) hlogM'_ge
      calc (1 / 2 : ℝ) * (25000 * ((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ)) +
            (1 / 2 : ℝ) * (25000 * (((h / 2 : ℕ) : ℝ)) ^ 2 / Real.logb 2 (M' : ℝ))
          = (1 / 2 : ℝ) * 25000 * (((((h + 1) / 2 : ℕ) : ℝ)) ^ 2 + (((h / 2 : ℕ) : ℝ)) ^ 2) *
            (1 / Real.logb 2 (M' : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * 25000 * (h : ℝ) ^ 2 * ((10 / 9 : ℝ) * (1 / Real.logb 2 (M : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_sum (by norm_num)) hden_inv (by positivity) (by positivity)
        _ = (5 / 9 : ℝ) * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
    -- Elementary bound `log₂ L ≤ √L` and `(log₂ L)^3 ≤ L`:
    have hlogL_cube : (Real.logb 2 (L : ℝ)) ^ 3 ≤ (L : ℝ) := by
      have hlogL_le_rt : Real.logb 2 (L : ℝ) ≤ Real.sqrt (L : ℝ) / 8 := by
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hpos_r : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLr
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos_r (by norm_num : (0 : ℝ) < 64))
        rw [Real.log_div hpos_r.ne' (by norm_num)] at h1
        have hlog64 : Real.log 64 ≤ 6 * Real.log 2 := by
          rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hge1024 : (1024 : ℝ) ≤ Real.sqrt (L : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hLr.le]
          have : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL_ge
          norm_num at this ⊢; linarith
        have hlog_le : Real.log (Real.sqrt (L : ℝ)) ≤ Real.sqrt (L : ℝ) / 32 := by
          linarith [Real.log_two_lt_d9]
        have hl : Real.logb 2 (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) / Real.log 2 := by
          unfold Real.logb; rw [Real.log_sqrt hLr.le]; ring
        rw [hl, div_le_iff₀ (Real.log_pos (by norm_num))]
        have h2a : 2 * Real.log (Real.sqrt (L : ℝ)) ≤ Real.sqrt (L : ℝ) / 16 := by linarith
        have h2b : Real.sqrt (L : ℝ) / 16 ≤ (Real.sqrt (L : ℝ) / 8) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_left hln2 (by positivity : (0 : ℝ) ≤ Real.sqrt (L : ℝ) / 8)
          linarith
        linarith
      -- Actually `(√L / 8)^3 ≤ L` only holds for `L ≤ 262144`! Instead use `(L^(1/3))^3 = L`:
      -- Better: `Real.logb 2 L ≤ L ^ (1 / 3 : ℝ)`! Wait: `L ≥ 2^20`, `L^(1/3) ≥ 2^(20/3) > 100`, while `log₂ L`!
      -- Use `log(L^(1/3)) = (1/3) log L` and `log(x / 64) ≤ x / 64 - 1`:
      have hrt3 : Real.logb 2 (L : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
        set r := (L : ℝ) ^ (1 / 3 : ℝ)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hLr _
        have hr_ge : (64 : ℝ) ≤ r := by
          have h1 : (64 : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) := by
            have : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL_ge
            norm_num at this ⊢; linarith
          have h2 : (64 : ℝ) = ((64 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h2]; exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hr_pos (by norm_num : (0 : ℝ) < 16))
        rw [Real.log_div hr_pos.ne' (by norm_num)] at h1
        have hlog16 : Real.log 16 ≤ 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hlogr : Real.log r ≤ r / 6 := by linarith [Real.log_two_lt_d9]
        have hl : Real.logb 2 (L : ℝ) = 3 * Real.log r / Real.log 2 := by
          unfold Real.logb
          have hr3 : Real.log r = (1 / 3 : ℝ) * Real.log (L : ℝ) := by
            dsimp [r]; rw [Real.log_rpow hLr]
          rw [hr3]; ring
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        rw [hl, div_le_iff₀ (Real.log_pos (by norm_num))]
        have h2a : 3 * Real.log r ≤ r / 2 := by linarith
        have h2b : r / 2 ≤ r * Real.log 2 := by
          have := mul_le_mul_of_nonneg_left hln2 hr_pos.le; linarith
        linarith
      have hpow3 := pow_le_pow_left₀ (by linarith) hrt3 3
      have hrhs : ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (L : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLr.le]; norm_num
      linarith
    have hlog_le_log2 : Real.log (L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
      unfold Real.logb
      have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      exact le_div_iff₀ (Real.log_pos (by norm_num)) |>.mpr
        (mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))) hln2)
    have hgap_le_log2 : ((L - M : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * Nat.log 10 L + 5) ≤ (L : ℝ) := by
        have hpow10 : (10 : ℕ) ^ Nat.log 10 L ≤ L := Nat.pow_log_le_self 10 (by omega)
        have h2le10 : (2 : ℕ) ^ (2 * Nat.log 10 L + 5) ≤ 32 * 4 ^ Nat.log 10 L := by
          rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, show (2 : ℕ) ^ 5 = 32 by norm_num, mul_comm]
        have h6 : 6 ≤ Nat.log 10 L := Nat.le_log_of_pow_le (by decide) (by omega)
        have h4le_gen : ∀ m, 6 ≤ m → 32 * 4 ^ m ≤ 10 ^ m := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m _ ih => rw [pow_succ, pow_succ]; omega
        exact_mod_cast (h2le10.trans (h4le_gen (Nat.log 10 L) h6)).trans hpow10
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
      exact (by exact_mod_cast hgap_small : ((L - M : ℕ) : ℝ) ≤ ((2 * Nat.log 10 L + 5 : ℕ) : ℝ)).trans h2
    -- Error bounds:
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hh_sq : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ hh1
    have hh_le_sq : (h : ℝ) ≤ (h : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hh1
    have herr_main : 287 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ) ≤
        9184 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      calc 287 * (h : ℝ) ^ 2 * (N : ℝ) / (L : ℝ)
          = 287 * (h : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ)) := by ring
        _ ≤ 287 * (h : ℝ) ^ 2 * (32 / Real.logb 2 (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ 287 * (h : ℝ) ^ 2 * (32 / Real.logb 2 (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hlogM_pos hlogML) (by positivity)
        _ = 9184 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    have herr_gap : (((L - M : ℕ) : ℝ) / (M : ℝ)) * (Real.log (L : ℝ) + 1) ≤
        4 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      have hL_le_2M : (L : ℝ) ≤ 2 * (M : ℝ) := by
        have : L ≤ 2 * M := by omega
        exact_mod_cast this
      have h1 : (((L - M : ℕ) : ℝ) / (M : ℝ)) * (Real.log (L : ℝ) + 1) ≤
          (Real.logb 2 (L : ℝ) / ((L : ℝ) / 2)) * (2 * Real.logb 2 (L : ℝ)) := by
        apply mul_le_mul
        · exact div_le_div₀ (by linarith) hgap_le_log2 (by positivity) (by linarith)
        · linarith
        · positivity
        · positivity
      have h2 : (Real.logb 2 (L : ℝ) / ((L : ℝ) / 2)) * (2 * Real.logb 2 (L : ℝ)) =
          4 * (Real.logb 2 (L : ℝ)) ^ 2 / (L : ℝ) := by field_simp [hLr.ne']; ring
      have h3 : 4 * (Real.logb 2 (L : ℝ)) ^ 2 / (L : ℝ) ≤ 4 / Real.logb 2 (L : ℝ) := by
        rw [div_le_div_iff₀ hLr (by linarith)]
        have : 4 * (Real.logb 2 (L : ℝ)) ^ 2 * Real.logb 2 (L : ℝ) = 4 * (Real.logb 2 (L : ℝ)) ^ 3 := by ring
        linarith
      have h4 : 4 / Real.logb 2 (L : ℝ) ≤ 4 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
        calc 4 / Real.logb 2 (L : ℝ)
            ≤ 4 / Real.logb 2 (M : ℝ) := div_le_div_of_nonneg_left (by norm_num) hlogM_pos hlogML
          _ ≤ 4 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hlogM_pos.le
      linarith
    have herr_tail : (4 * (h : ℝ) + Real.log (L : ℝ) + 1) / (L : ℝ) ≤
        6 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      have h1 : 4 * (h : ℝ) + Real.log (L : ℝ) + 1 ≤ 6 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := by
        have hlg1 : (1 : ℝ) ≤ Real.logb 2 (L : ℝ) := by linarith
        have hlg2 : Real.logb 2 (L : ℝ) ≤ (Real.logb 2 (L : ℝ)) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hlg1
        have hlg2_1 : (1 : ℝ) ≤ (Real.logb 2 (L : ℝ)) ^ 2 := by linarith
        have h_1 : 4 * (h : ℝ) ≤ 4 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := by
          calc 4 * (h : ℝ) ≤ 4 * (h : ℝ) ^ 2 := by linarith
            _ ≤ 4 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := le_mul_of_one_le_right (by positivity) hlg2_1
        have h_2 : Real.log (L : ℝ) + 1 ≤ 2 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := by
          calc Real.log (L : ℝ) + 1 ≤ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := by linarith
            _ ≤ 2 * (Real.logb 2 (L : ℝ)) ^ 2 * (h : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hh_sq
            _ = 2 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 := by ring
        linarith
      calc (4 * (h : ℝ) + Real.log (L : ℝ) + 1) / (L : ℝ)
          ≤ 6 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 / (L : ℝ) := div_le_div_of_nonneg_right h1 hLr.le
        _ ≤ 6 * (h : ℝ) ^ 2 / Real.logb 2 (L : ℝ) := by
            rw [div_le_div_iff₀ hLr (by linarith)]
            have : 6 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 2 * Real.logb 2 (L : ℝ) =
                6 * (h : ℝ) ^ 2 * (Real.logb 2 (L : ℝ)) ^ 3 := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hlogL_cube (by positivity)
        _ ≤ 6 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogM_pos hlogML
    have hstep1 := kl_enlarge (by omega : 0 < M) hML h
    have hstep2 := kl_cut_step (N := N) (h := h) (by omega) hh
    dsimp only at hstep2
    dsimp only [L, M'] at hstep1 hrec0 hrec1 hshrink herr_main herr_gap herr_tail
    have hcoeff : (5 / 9 : ℝ) * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) +
        9184 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) +
        4 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) +
        6 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) ≤
        25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      have hpos : (0 : ℝ) ≤ (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by positivity
      have hrew : (5 / 9 : ℝ) * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) +
          9184 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) +
          4 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) +
          6 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) =
          (5 / 9 * 25000 + 9184 + 4 + 6 : ℝ) * ((h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
      rw [hrew, show 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) =
        (25000 : ℝ) * ((h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos
    have hrec_comb : (1 / 2 : ℝ) * kl ((cut N + 1) / 2) ((h + 1) / 2) +
        (1 / 2 : ℝ) * kl ((cut N + 1) / 2) (h / 2) ≤
        (5 / 9 : ℝ) * (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hrec0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hb := mul_le_mul_of_nonneg_left hrec1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [ha, hb, hshrink]
    linarith only [hstep1, hstep2, hrec_comb, herr_main, herr_gap, herr_tail, hcoeff]

/-! ## Quantitative Shannon entropy rate, unseen-block fraction, and rare-event KL bounds -/

/-- Quantitative lower bound on the length-`h` Shannon entropy of `D[0, M)`:
`H(empLaw M h) ≥ h * log 10 - 25000 * h^2 / log₂ M`. -/
theorem shannon_entropy_lower {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    (h : ℝ) * Real.log 10 - 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) ≤
      shannonEnt (empLaw M h) := by
  have h1 := kl_bound hM hh
  unfold kl at h1
  rw [klDiv_unif_eq_sub_shannonEnt _ (sum_empLaw (by omega) h)] at h1
  have hc : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
  rw [hc, Real.log_pow] at h1
  linarith

/-- Binary KL data-processing inequality for any block event `E ⊆ Fin h → Fin 10`. -/
theorem event_kl_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (E : Finset (Fin h → Fin 10)) :
    let p := ∑ u ∈ E, empLaw M h u
    let q := (E.card : ℝ) / (10 : ℝ) ^ h
    klTerm p q + klTerm (1 - p) (1 - q) ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  intro p q
  have hP := empLaw_nonneg M h
  have hsumP := sum_empLaw (by omega : 0 < M) h
  have hQ : ∀ u : Fin h → Fin 10, 0 < unifLaw u := fun _ => by unfold unifLaw; positivity
  have hsumQ : ∑ u : Fin h → Fin 10, unifLaw u = 1 := by unfold unifLaw; simp
  have hq_eq : ∑ u ∈ E, unifLaw u = q := by
    unfold unifLaw; simp [Finset.sum_const, nsmul_eq_mul, q, div_eq_mul_inv]
  have h1 : klTerm p q ≤ ∑ u ∈ E, klTerm (empLaw M h u) (unifLaw u) := by
    by_cases hp : p = 0
    · simp only [klTerm, hp, ↓reduceIte]
      have h0 : ∀ u ∈ E, empLaw M h u = 0 := fun u hu =>
        le_antisymm (le_of_le_of_eq (Finset.single_le_sum (fun v _ => hP v) hu) hp) (hP u)
      rw [Finset.sum_eq_zero fun u hu => by simp only [h0 u hu, ↓reduceIte]]
    · have hp_pos : 0 < p := lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hP u) (Ne.symm hp)
      have := log_sum_ineq E (empLaw M h) unifLaw (fun u _ => hP u) (fun u _ => hQ u) hp_pos
      rw [hq_eq] at this; simpa [klTerm, hp] using this
  have h2 : klTerm (1 - p) (1 - q) ≤ ∑ u ∈ Eᶜ, klTerm (empLaw M h u) (unifLaw u) := by
    have hp_c : ∑ u ∈ Eᶜ, empLaw M h u = 1 - p := by
      have := Finset.sum_add_sum_compl E (empLaw M h); linarith
    have hq_c : ∑ u ∈ Eᶜ, unifLaw u = 1 - q := by
      have := Finset.sum_add_sum_compl E (unifLaw : (Fin h → Fin 10) → ℝ); linarith
    by_cases h1p : 1 - p = 0
    · simp only [klTerm, h1p, ↓reduceIte]
      have h0 : ∀ u ∈ Eᶜ, empLaw M h u = 0 := fun u hu =>
        le_antisymm (le_of_le_of_eq (Finset.single_le_sum (fun v _ => hP v) hu) (by linarith)) (hP u)
      rw [Finset.sum_eq_zero fun u hu => by simp only [h0 u hu, ↓reduceIte]]
    · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith [Finset.sum_nonneg fun u (_ : u ∈ Eᶜ) => hP u]) (Ne.symm h1p)
      have := log_sum_ineq Eᶜ (empLaw M h) unifLaw (fun u _ => hP u) (fun u _ => hQ u) (by linarith)
      rw [hp_c, hq_c] at this; simpa [klTerm, h1p] using this
  have hkl : klTerm p q + klTerm (1 - p) (1 - q) ≤ kl M h := by
    unfold kl klDiv; rw [← Finset.sum_add_sum_compl E]; linarith
  exact hkl.trans (kl_bound hM hh)

/-- Quadratically sharper unseen-block fraction bound:
the fraction of `h`-digit blocks missing from `D[0, M)` is at most `25000 * h^2 / log₂ M`
(improving `O(√(h / log₂ M))` from `TVNormality` to `O(h^2 / log₂ M)` for fixed `h`). -/
theorem missing_blocks_kl_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    let missing : Finset (Fin h → Fin 10) := Finset.univ.filter fun u =>
      ¬∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val
    (missing.card : ℝ) / (10 : ℝ) ^ h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  intro missing
  let q := (missing.card : ℝ) / (10 : ℝ) ^ h
  have hp0 : ∑ u ∈ missing, empLaw M h u = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    have hno := (Finset.mem_filter.mp hu).2
    unfold empLaw
    have hemp : (Finset.range M).filter (fun y => ∀ j : Fin h, D (y + j.val) = (u j).val) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro y hy
      have hm := Finset.mem_filter.mp hy
      exact hno ⟨y, Finset.mem_range.mp hm.1, hm.2⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have hq_lt1 : q < 1 := by
    have hex : (fun j : Fin h => (⟨D (0 + j.val), bounded _⟩ : Fin 10)) ∉ missing := by
      simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact ⟨0, by omega, fun _ => rfl⟩
    have hlt : missing.card < (Finset.univ : Finset (Fin h → Fin 10)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun h => hex (h ▸ Finset.mem_univ _)⟩)
    have hlt' : (missing.card : ℝ) < (10 : ℝ) ^ h := by
      have hltR : (missing.card : ℝ) < ((Finset.univ : Finset (Fin h → Fin 10)).card : ℝ) := by
        exact_mod_cast hlt
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hltR
    exact (div_lt_one (by positivity)).mpr hlt'
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hkl := event_kl_bound hM hh missing
  dsimp only at hkl
  rw [hp0] at hkl
  simp only [klTerm, ↓reduceIte, sub_zero, one_ne_zero, one_mul, zero_add] at hkl
  -- `q ≤ -log (1 - q) = log (1 / (1 - q))` since `log (1 - q) ≤ (1 - q) - 1 = -q`!
  have hlog : Real.log (1 - q) ≤ -q := by
    have := Real.log_le_sub_one_of_pos h1q_pos; linarith
  have hinv : Real.log (1 / (1 - q)) = -Real.log (1 - q) := by
    rw [one_div, Real.log_inv]
  change q ≤ _
  linarith

end
end Suffix303
#print axioms Suffix303.klDiv_convex_sum
#print axioms Suffix303.klDiv_prod_chain_rule
#print axioms Suffix303.klDiv_joint_mixture_bound
#print axioms Suffix303.klDiv_subset_drop
#print axioms Suffix303.klDiv_subset_add
#print axioms Suffix303.kl_cut_step
#print axioms Suffix303.kl_bound
#print axioms Suffix303.shannon_entropy_lower
#print axioms Suffix303.event_kl_bound
#print axioms Suffix303.missing_blocks_kl_bound
