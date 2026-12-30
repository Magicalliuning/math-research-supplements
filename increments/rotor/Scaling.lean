import Optimal

/-!
Quadratic scaling laws, exact doubling/superadditivity gaps, the energy
deficit inequality `E_n - n ≤ n² q(0)`, the exact defect identity relating
`E_n - n² q(0)` to the cumulative origin discrepancy and `P(n) - M(n)`, and a
least-action barrier for the eastern wing of the all-south A402155 walk.

Liuning Peng (@Magicalliuning), 29 December 2026, with Antigravity (Gemini).
Builds on Optimal.lean / Scalar.lean / WorkCheck.lean (by @Magicalliuning with
OpenAI Codex, Apache-2.0) and Ho2ru's variational framework (Left to Solve board
notes 2743439, 2743559, 2744316). Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorCycles

lemma grad_scale (k : ℤ) (u : Pt → ℤ) (e : Edge) :
    grad (fun p => k * u p) e = k * grad u e := by
  rcases e with ⟨b, x, y⟩
  cases b <;> simp [grad] <;> ring

lemma grad_add (u v : Pt → ℤ) (e : Edge) :
    grad (fun p => u p + v p) e = grad u e + grad v e := by
  rcases e with ⟨b, x, y⟩
  cases b <;> simp [grad] <;> ring

lemma inBox_scale {R : ℤ} {u : Pt → ℤ} (k : ℤ) (hu : InBox R u) :
    InBox R (fun p => k * u p) := by
  intro p hp
  simp [hu p hp]

lemma inBox_add {R : ℤ} {u v : Pt → ℤ} (hu : InBox R u) (hv : InBox R v) :
    InBox R (fun p => u p + v p) := by
  intro p hp
  simp [hu p hp, hv p hp]

lemma compact_scale {u : Pt → ℤ} (k : ℤ) (hu : Compact u) :
    Compact (fun p => k * u p) := by
  obtain ⟨R, hR⟩ := hu
  exact ⟨R, inBox_scale k hR⟩

lemma compact_add {u v : Pt → ℤ} (hu : Compact u) (hv : Compact v) :
    Compact (fun p => u p + v p) := by
  obtain ⟨Ru, hRu⟩ := hu
  obtain ⟨Rv, hRv⟩ := hv
  exact ⟨max Ru Rv, inBox_add (in_larger hRu (le_max_left _ _)) (in_larger hRv (le_max_right _ _))⟩

theorem dirichlet_scale (k : ℤ) {u : Pt → ℤ} (hu : Compact u) :
    dirichlet (fun p => k * u p) = k ^ 2 * dirichlet u := by
  obtain ⟨R, hR⟩ := hu
  rw [dirichlet_eq (inBox_scale k hR), dirichlet_eq hR, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [grad_scale]
  ring

theorem objective_scale (k n : ℕ) {u : Pt → ℤ} (hu : Compact u) :
    objective (k * n) (fun p => (k : ℤ) * u p) = (k : ℤ) ^ 2 * objective n u := by
  unfold objective
  rw [dirichlet_scale (k : ℤ) hu]
  push_cast
  ring

/-- Super-homogeneous quadratic growth of the optimal Dirichlet value `V(n) = E n - n`. -/
theorem super_quadratic (k n : ℕ) :
    (k : ℤ) ^ 2 * (E n - n) ≤ E (k * n) - (k * n) := by
  obtain ⟨u, hu⟩ := exists_best n
  calc
    (k : ℤ) ^ 2 * (E n - n)
        = (k : ℤ) ^ 2 * objective n u := by rw [attained hu]
    _ = objective (k * n) (fun p => (k : ℤ) * u p) := (objective_scale k n hu.1).symm
    _ ≤ E (k * n) - (k * n) := weak (k * n) (compact_scale (k : ℤ) hu.1)

theorem doubling_energy (n : ℕ) :
    4 * (E n - n) ≤ E (2 * n) - 2 * n := by
  simpa using super_quadratic 2 n

/-- Exact integer formula for the scaling gap `V(k*n) - k^2 * V(n)`. -/
theorem scale_gap_exact {k n : ℕ} {R : ℤ} {u : Pt → ℤ}
    (hu : best n u) (b : Fits R (k * n)) (hR : InBox R u) :
    (E (k * n) - (k * n)) - (k : ℤ) ^ 2 * (E n - n) =
      ∑ e ∈ edges R,
        (flow (k * n) e - (k : ℤ) * grad u e) *
        (flow (k * n) e - (k : ℤ) * grad u e - 1) := by
  have hs := cost_split b (inBox_scale (k : ℤ) hR)
  rw [objective_scale k n ⟨R, hR⟩, attained hu] at hs
  have hloss :
      ∑ e ∈ edges R, loss (k * n) (fun p => (k : ℤ) * u p) e =
      ∑ e ∈ edges R,
        (flow (k * n) e - (k : ℤ) * grad u e) *
        (flow (k * n) e - (k : ℤ) * grad u e - 1) := by
    apply sum_congr rfl
    intro e _
    simp only [loss, grad_scale, pow_two]
    ring
  rw [hloss] at hs
  push_cast at hs ⊢
  linarith only [hs]

theorem doubling_gap_exact {n : ℕ} {R : ℤ} {u : Pt → ℤ}
    (hu : best n u) (b : Fits R (2 * n)) (hR : InBox R u) :
    (E (2 * n) - 2 * n) - 4 * (E n - n) =
      ∑ e ∈ edges R,
        (flow (2 * n) e - 2 * grad u e) *
        (flow (2 * n) e - 2 * grad u e - 1) := by
  simpa using scale_gap_exact (k := 2) hu b hR

/-- Exact two-scale pairing identity for `u` optimal at `a` and `v` optimal at `b`. -/
theorem super_add_gap_exact {a b : ℕ} {R : ℤ} {u v : Pt → ℤ}
    (hu : best a u) (hv : best b v) (hab : Fits R (a + b))
    (huR : InBox R u) (hvR : InBox R v) :
    (E (a + b) - (a + b)) - (E a - a) - (E b - b) -
      2 * ((a : ℤ) * v (0, 1) + (b : ℤ) * u (0, 1) -
        ∑ e ∈ edges R, grad u e * grad v e) =
      ∑ e ∈ edges R,
        (flow (a + b) e - grad u e - grad v e) *
        (flow (a + b) e - grad u e - grad v e - 1) := by
  have hs := cost_split hab (inBox_add huR hvR)
  have hd :
      dirichlet (fun p => u p + v p) =
        dirichlet u + dirichlet v + 2 * ∑ e ∈ edges R, grad u e * grad v e := by
    rw [dirichlet_eq (inBox_add huR hvR), dirichlet_eq huR, dirichlet_eq hvR, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [grad_add]
    ring
  have hobj :
      objective (a + b) (fun p => u p + v p) =
        objective a u + objective b v +
          2 * ((a : ℤ) * v (0, 1) + (b : ℤ) * u (0, 1) -
            ∑ e ∈ edges R, grad u e * grad v e) := by
    unfold objective
    rw [hd]
    push_cast
    ring
  rw [hobj, attained hu, attained hv] at hs
  have hloss :
      ∑ e ∈ edges R, loss (a + b) (fun p => u p + v p) e =
      ∑ e ∈ edges R,
        (flow (a + b) e - grad u e - grad v e) *
        (flow (a + b) e - grad u e - grad v e - 1) := by
    apply sum_congr rfl
    intro e _
    simp only [loss, grad_add, pow_two]
    ring
  rw [hloss] at hs
  push_cast at hs ⊢
  linarith only [hs]

theorem super_add_ge {a b : ℕ} {R : ℤ} {u v : Pt → ℤ}
    (hu : best a u) (hv : best b v) (huR : InBox R u) (hvR : InBox R v) :
    (E a - a) + (E b - b) +
      2 * ((a : ℤ) * v (0, 1) + (b : ℤ) * u (0, 1) -
        ∑ e ∈ edges R, grad u e * grad v e) ≤ E (a + b) - (a + b) := by
  obtain ⟨T, hT⟩ := large (a + b)
  let S := max R T
  have huS := in_larger huR (le_max_left R T)
  have hvS := in_larger hvR (le_max_left R T)
  have hS := hT S (le_max_right R T)
  have gap := super_add_gap_exact hu hv hS huS hvS
  have hcross : ∑ e ∈ edges S, grad u e * grad v e = ∑ e ∈ edges R, grad u e * grad v e := by
    symm
    apply sum_subset
    · intro e he
      rcases e with ⟨dir, x, y⟩
      cases dir <;> simp [edges, hedges, vedges] at he ⊢ <;> omega
    · intro e _ hne
      rw [grad_outside huR hne, zero_mul]
  rw [hcross] at gap
  have hnn :
      0 ≤ ∑ e ∈ edges S,
        (flow (a + b) e - grad u e - grad v e) *
        (flow (a + b) e - grad u e - grad v e - 1) := by
    apply sum_nonneg
    intro e _
    have h := loss_nonneg (a + b) (fun p => u p + v p) e
    simp only [loss, grad_add, pow_two] at h
    linarith only [h]
  linarith only [gap, hnn]

private lemma sum_id_range_real (N : ℕ) :
    2 * ∑ j ∈ range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_sqrt_le_mul_sqrt (N : ℕ) :
    ∑ j ∈ range N, Real.sqrt (j : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
  calc
    ∑ j ∈ range N, Real.sqrt (j : ℝ)
        ≤ ∑ _j ∈ range N, Real.sqrt (N : ℝ) := by
          apply sum_le_sum
          intro j hj
          exact Real.sqrt_le_sqrt (by exact_mod_cast (mem_range.mp hj).le)
    _ = (N : ℝ) * Real.sqrt (N : ℝ) := by simp

/-- Given any square-root origin discrepancy envelope (e.g. `RotorEnergy.envelope`
in `Envelope.lean` / merged PR #399846 with `C = √4840`), the optimal Dirichlet
value satisfies `E n - n ≤ n² * q 0` for every `n : ℕ`. -/
theorem energy_upper_q0
    (h_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |(c N 0 : ℝ) - (N : ℝ) * q 0| ≤ C * Real.sqrt (N : ℝ))
    (n : ℕ) :
    (E n : ℝ) - (n : ℝ) ≤ (n : ℝ) ^ 2 * q 0 := by
  obtain ⟨C, hC, hbound⟩ := h_env
  have hupper (N : ℕ) :
      (E N : ℝ) - (N : ℝ) ≤
        (N : ℝ) ^ 2 * q 0 - (N : ℝ) * q 0 + 2 * C * (N : ℝ) * Real.sqrt (N : ℝ) := by
    have hint : (E N : ℝ) - (N : ℝ) =
        2 * ∑ j ∈ range N, (c j 0 : ℝ) - 2 * ∑ j ∈ range N, (posMark (a (j + 1)) : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (integral N)
      push_cast at h
      linarith only [h]
    have hpm : 0 ≤ ∑ j ∈ range N, (posMark (a (j + 1)) : ℝ) := by
      apply sum_nonneg
      intro j _
      unfold posMark
      split_ifs <;> norm_num
    have hcs : ∑ j ∈ range N, (c j 0 : ℝ) ≤
        (∑ j ∈ range N, (j : ℝ)) * q 0 + C * ∑ j ∈ range N, Real.sqrt (j : ℝ) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have hj := (abs_le.mp (hbound j)).2
      linarith only [hj]
    have hsqrt := mul_le_mul_of_nonneg_left (sum_sqrt_le_mul_sqrt N) hC
    have hid := sum_id_range_real N
    have hqid : 2 * (∑ j ∈ range N, (j : ℝ)) * q 0 = ((N : ℝ) ^ 2 - (N : ℝ)) * q 0 := by
      rw [hid]; ring
    linarith only [hint, hpm, hcs, hsqrt, hqid]
  by_cases hn : n = 0
  · subst hn
    have h0 := integral 0
    simp at h0
    simp [h0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_contra! hgt
  set δ : ℝ := ((E n : ℝ) - (n : ℝ)) - (n : ℝ) ^ 2 * q 0 with hδ_def
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      δ ≤ (-(n : ℝ) * q 0) / (k : ℝ) +
        (2 * C * (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_sq : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq := super_quadratic k n
    have hsqR : (k : ℝ) ^ 2 * ((E n : ℝ) - (n : ℝ)) ≤ (E (k * n) : ℝ) - ((k * n : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast at hsqR
    have hu := hupper (k * n)
    push_cast at hu
    have hmul : (k : ℝ) ^ 2 * δ ≤
        (k : ℝ) * (-(n : ℝ) * q 0) +
          (k : ℝ) * Real.sqrt (k : ℝ) * (2 * C * (n : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [Real.sqrt_mul hk_pos.le] at hu
      rw [hδ_def]
      nlinarith only [hsqR, hu]
    have hdiv := (div_le_div_iff_of_pos_right hk_sq).mpr hmul
    have hlhs : (k : ℝ) ^ 2 * δ / (k : ℝ) ^ 2 = δ := by field_simp
    have hrhs :
        ((k : ℝ) * (-(n : ℝ) * q 0) +
          (k : ℝ) * Real.sqrt (k : ℝ) * (2 * C * (n : ℝ) * Real.sqrt (n : ℝ))) / (k : ℝ) ^ 2 =
        (-(n : ℝ) * q 0) / (k : ℝ) +
          (2 * C * (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (k : ℝ) := by
      have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have hsub : (2 * C * (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (k : ℝ) =
          (k : ℝ) * Real.sqrt (k : ℝ) * (2 * C * (n : ℝ) * Real.sqrt (n : ℝ)) / (k : ℝ) ^ 2 := by
        field_simp
        rw [show Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) from hsqk]
      rw [hsub]
      field_simp
    rwa [hlhs, hrhs] at hdiv
  set A : ℝ := |(n : ℝ) * q 0|
  set B : ℝ := 2 * C * (n : ℝ) * Real.sqrt (n : ℝ)
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((2 * (A + B) / δ) ^ 2)
  let k : ℕ := max 1 k0
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsk_gt : 2 * (A + B) / δ < Real.sqrt (k : ℝ) := by
    have hle : ((2 * (A + B) / δ) ^ 2) < (k : ℝ) :=
      lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right 1 k0)
    have hnonneg : 0 ≤ 2 * (A + B) / δ := by positivity
    calc
      2 * (A + B) / δ = Real.sqrt ((2 * (A + B) / δ) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hle
  have hsk_ge_one : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hk_ge_sk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    nlinarith only [hsk_ge_one, Real.sq_sqrt hk_pos.le]
  have h1 : (-(n : ℝ) * q 0) / (k : ℝ) ≤ A / Real.sqrt (k : ℝ) := by
    calc
      (-(n : ℝ) * q 0) / (k : ℝ) ≤ A / (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hk_pos.le
        have := neg_le_abs ((n : ℝ) * q 0)
        linarith only [this]
      _ ≤ A / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_left hA (by positivity) hk_ge_sk
  have h2 := hstep k hk1
  have h3 : (A + B) / Real.sqrt (k : ℝ) < δ / 2 := by
    have hm : 2 * (A + B) < Real.sqrt (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hsk_gt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hm]
  have h4 : A / Real.sqrt (k : ℝ) + B / Real.sqrt (k : ℝ) = (A + B) / Real.sqrt (k : ℝ) := by
    ring
  linarith only [h1, h2, h3, h4, hδ]

/-- Ho2ru's energy deficit `D(n) = n² q(0) - (E n - n)`. -/
def energyDeficit (n : ℕ) : ℝ := (n : ℝ) ^ 2 * q 0 - ((E n : ℝ) - (n : ℝ))

theorem energyDeficit_nonneg
    (h_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |(c N 0 : ℝ) - (N : ℝ) * q 0| ≤ C * Real.sqrt (N : ℝ))
    (n : ℕ) : 0 ≤ energyDeficit n := by
  unfold energyDeficit
  linarith only [energy_upper_q0 h_env n]

theorem energyDeficit_scale_le (k n : ℕ) :
    energyDeficit (k * n) ≤ (k : ℝ) ^ 2 * energyDeficit n := by
  have hsq : (k : ℝ) ^ 2 * ((E n : ℝ) - (n : ℝ)) ≤ (E (k * n) : ℝ) - ((k * n : ℕ) : ℝ) := by
    exact_mod_cast super_quadratic k n
  unfold energyDeficit
  push_cast at hsq ⊢
  nlinarith only [hsq]

def posCount (N : ℕ) : ℕ := ((Icc 1 N).filter (fun n => 0 < a n)).card
def negCount (N : ℕ) : ℕ := ((Icc 1 N).filter (fun n => a n < 0)).card

private lemma sum_posMark_eq (N : ℕ) :
    ∑ j ∈ range N, posMark (a (j + 1)) = (posCount N : ℤ) := by
  induction N with
  | zero => simp [posCount]
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hcard : posCount (N + 1) = posCount N + if 0 < a (N + 1) then 1 else 0 := by
      unfold posCount
      rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    rw [hcard]
    unfold posMark
    split_ifs <;> push_cast <;> ring

private lemma sign_partition (N : ℕ) :
    posCount N + negCount N + c N 0 = N := by
  induction N with
  | zero => simp [posCount, negCount, c]
  | succ N ih =>
    have hins : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hpos : posCount (N + 1) = posCount N + if 0 < a (N + 1) then 1 else 0 := by
      unfold posCount; rw [hins, filter_insert]; split_ifs <;> simp
    have hneg : negCount (N + 1) = negCount N + if a (N + 1) < 0 then 1 else 0 := by
      unfold negCount; rw [hins, filter_insert]; split_ifs <;> simp
    have hzer : c (N + 1) 0 = c N 0 + if a (N + 1) = 0 then 1 else 0 := by
      unfold c; rw [hins, filter_insert]; split_ifs <;> simp
    rw [hpos, hneg, hzer]
    rcases lt_trichotomy (a (N + 1)) 0 with h | h | h <;>
      simp [h, not_lt.mpr h.le, ne_of_lt, ne_of_gt] at * <;> omega

/-- Exact identity relating `E N - N² q(0)` to the cumulative origin discrepancy
and the sign balance `posCount N - negCount N`. -/
theorem energy_defect_identity (N : ℕ) :
    (E N : ℝ) - (N : ℝ) ^ 2 * q 0 =
      2 * ∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0) +
        ((c N 0 : ℝ) - (N : ℝ) * q 0) -
        ((posCount N : ℝ) - (negCount N : ℝ)) := by
  have hint := integral N
  rw [sum_posMark_eq] at hint
  have hintR : (E N : ℝ) =
      2 * ∑ j ∈ range N, (c j 0 : ℝ) + (N : ℝ) - 2 * (posCount N : ℝ) := by
    exact_mod_cast hint
  have hpart : (posCount N : ℝ) + (negCount N : ℝ) + (c N 0 : ℝ) = (N : ℝ) := by
    exact_mod_cast sign_partition N
  have hsum : ∑ j ∈ range N, ((c j 0 : ℝ) - (j : ℝ) * q 0) =
      ∑ j ∈ range N, (c j 0 : ℝ) - (∑ j ∈ range N, (j : ℝ)) * q 0 := by
    rw [sum_sub_distrib, ← sum_mul]
  have hid := sum_id_range_real N
  have hqid : 2 * (∑ j ∈ range N, (j : ℝ)) * q 0 = ((N : ℝ) ^ 2 - (N : ℝ)) * q 0 := by
    rw [hid]; ring
  rw [hintR, hsum]
  linarith only [hpart, hqid]

/-- Least-action upper barrier on the eastern wing `x > L`. -/
def wingCap (L R0 : ℤ) (v : Pt) : ℕ :=
  if L < v.1 ∧ 1 ≤ v.2 then
    if v.1 + v.2 ≤ R0 then 2 else if v.1 + v.2 = R0 + 1 then 1 else 0
  else 0

private lemma wingCap_le_step {L R0 : ℤ} {n : ℕ}
    (hwall : ∀ y : ℤ, 1 ≤ y → U n (L, y) ≤ 5 ∧ (R0 < L + y → U n (L, y) = 0))
    {x y : ℤ} (hx : L < x) (hy : 1 ≤ y) :
    let g : Pt → ℕ := fun v => if v.1 ≤ L then U n v else wingCap L R0 v
    A g x y ≤ g (x, y) := by
  intro g
  have hN : g (x, y + 1) = wingCap L R0 (x, y + 1) := by dsimp [g]; rw [if_neg (by omega)]
  have hE : g (x + 1, y) = wingCap L R0 (x + 1, y) := by dsimp [g]; rw [if_neg (by omega)]
  have hS : g (x, y - 1) = wingCap L R0 (x, y - 1) := by dsimp [g]; rw [if_neg (by omega)]
  have hC : g (x, y) = wingCap L R0 (x, y) := by dsimp [g]; rw [if_neg (by omega)]
  have hW_le : (g (x - 1, y) + 2) / 4 ≤ if x + y ≤ R0 + 1 then 1 else 0 := by
    by_cases hxl : x - 1 ≤ L
    · have ex : x - 1 = L := by omega
      have gw : g (x - 1, y) = U n (L, y) := by dsimp [g]; rw [if_pos hxl, ex]
      rw [gw]
      obtain ⟨h5, hz⟩ := hwall y hy
      split_ifs with hs
      · omega
      · have : R0 < L + y := by omega
        rw [hz this]
    · have gw : g (x - 1, y) = wingCap L R0 (x - 1, y) := by dsimp [g]; rw [if_neg hxl]
      rw [gw]
      unfold wingCap
      rw [if_pos ⟨by omega, hy⟩]
      split_ifs <;> omega
  unfold A
  rw [hN, hE, hS, hC]
  have hS_le : (wingCap L R0 (x, y - 1) + 1) / 4 = 0 := by
    unfold wingCap; split_ifs <;> omega
  by_cases h1 : x + y ≤ R0
  · have hC_eq : wingCap L R0 (x, y) = 2 := by
      unfold wingCap; simp [hx, hy, h1]
    have hN_le : (wingCap L R0 (x, y + 1) + 3) / 4 ≤ 1 := by
      unfold wingCap; split_ifs <;> omega
    have hE_le : wingCap L R0 (x + 1, y) / 4 = 0 := by
      unfold wingCap; split_ifs <;> omega
    rw [if_pos (by omega : x + y ≤ R0 + 1)] at hW_le
    rw [hC_eq, hS_le, hE_le]
    omega
  · by_cases h2 : x + y = R0 + 1
    · have hC_eq : wingCap L R0 (x, y) = 1 := by
        unfold wingCap; simp [hx, hy, h2]
      have hN0 : wingCap L R0 (x, y + 1) = 0 := by
        unfold wingCap; simp [hx, show 1 ≤ y + 1 by omega, show ¬x + (y + 1) ≤ R0 by omega,
          show x + (y + 1) ≠ R0 + 1 by omega]
      have hE0 : wingCap L R0 (x + 1, y) = 0 := by
        unfold wingCap; simp [show L < x + 1 by omega, hy, show ¬(x + 1) + y ≤ R0 by omega,
          show (x + 1) + y ≠ R0 + 1 by omega]
      rw [if_pos (by omega : x + y ≤ R0 + 1)] at hW_le
      rw [hC_eq, hN0, hS_le, hE0]
      omega
    · have hC_eq : wingCap L R0 (x, y) = 0 := by
        unfold wingCap; simp [hx, hy, h1, h2]
      have hN0 : wingCap L R0 (x, y + 1) = 0 := by
        unfold wingCap; simp [hx, show 1 ≤ y + 1 by omega, show ¬x + (y + 1) ≤ R0 by omega,
          show x + (y + 1) ≠ R0 + 1 by omega]
      have hE0 : wingCap L R0 (x + 1, y) = 0 := by
        unfold wingCap; simp [show L < x + 1 by omega, hy, show ¬(x + 1) + y ≤ R0 by omega,
          show (x + 1) + y ≠ R0 + 1 by omega]
      rw [if_neg (by omega : ¬x + y ≤ R0 + 1)] at hW_le
      rw [hC_eq, hN0, hS_le, hE0]
      omega

/-- Exact eastern-wing barrier by least action: if column `L ≥ 0` emits at most 1
eastward chip per row (i.e. `U n (L, y) ≤ 5`) and vanishes above `R0 - L`, then
every site `(x, y)` with `x > L, y ≥ 1` obeys `U n (x, y) ≤ wingCap L R0 (x, y)`. -/
theorem wing_barrier {n : ℕ} {L R0 : ℤ} (hL : 0 ≤ L)
    (hwall : ∀ y : ℤ, 1 ≤ y → U n (L, y) ≤ 5 ∧ (R0 < L + y → U n (L, y) = 0)) :
    ∀ x y : ℤ, L < x → 1 ≤ y → U n (x, y) ≤ wingCap L R0 (x, y) := by
  let g : Pt → ℕ := fun v => if v.1 ≤ L then U n v else wingCap L R0 v
  have hstep : ∀ t : ℕ, t ≤ stopTime n → ∀ v : Pt, 1 ≤ v.2 → dep t v ≤ g v := by
    intro t
    induction t with
    | zero =>
      intro _ v _
      change 0 ≤ g v
      exact Nat.zero_le _
    | succ t ih =>
      intro ht v hv
      have ih' := ih (by omega)
      have hdep : dep (t + 1) v = dep t v + if (st t).pos = v then 1 else 0 :=
        Nat.count_succ _ _
      rw [hdep]
      by_cases hpos : (st t).pos = v
      · rw [if_pos hpos]
        by_cases hxl : v.1 ≤ L
        · have hle : dep (t + 1) v ≤ dep (stopTime n) v := by
            unfold dep
            exact Nat.count_monotone _ ht
          have heq : g v = U n v := by dsimp [g]; rw [if_pos hxl]
          have hU : U n v = dep (stopTime n) v := by simp [U, row, hv]
          rw [heq, hU]
          rw [hdep, if_pos hpos] at hle
          exact hle
        · rcases v with ⟨x, y⟩
          have hx : L < x := by omega
          have hne01 : ((0, 1) : Pt) ≠ (x, y) := by intro e; simp at e; omega
          have hprev := ih' (x, y) hv
          by_cases hlt : dep t (x, y) < g (x, y)
          · omega
          · have heq : dep t (x, y) = g (x, y) := le_antisymm hprev (by omega)
            have hcons := RotorStacks.conservation (t + 1) x y
            rw [if_neg hne01, zero_add] at hcons
            have hbal : dep (t + 1) (x, y) ≤ RotorStacks.incoming (t + 1) x y := by omega
            have hrow_le : row t ≤ g := by
              intro w
              by_cases hw : 1 ≤ w.2
              · simp [row, hw, ih' w hw]
              · simp [row, hw]
            have hinc_eq : RotorStacks.incoming (t + 1) x y = RotorStacks.incoming t x y := by
              have hs_ne (w : Pt) (hne : w ≠ (x, y)) :
                  dep (t + 1) w = dep t w := by
                simp [dep, Nat.count_succ, hpos, Ne.symm hne]
              have hN : dep (t + 1) (x, y + 1) = dep t (x, y + 1) :=
                hs_ne _ (by intro e; simp at e)
              have hE : dep (t + 1) (x + 1, y) = dep t (x + 1, y) :=
                hs_ne _ (by intro e; simp at e)
              have hS : dep (t + 1) (x, y - 1) = dep t (x, y - 1) :=
                hs_ne _ (by intro e; simp at e)
              have hW : dep (t + 1) (x - 1, y) = dep t (x - 1, y) :=
                hs_ne _ (by intro e; simp at e)
              simp [RotorStacks.incoming, RotorStacks.sent, hN, hE, hS, hW]
            have hin_le : RotorStacks.incoming t x y ≤ g (x, y) := by
              rw [← A_row t x y hv]
              exact (A_mono hrow_le x y).trans (wingCap_le_step hwall hx hv)
            rw [hdep, if_pos hpos] at hbal
            omega
      · rw [if_neg hpos, add_zero]
        exact ih' v hv
  intro x y hx hy
  have h := hstep (stopTime n) le_rfl (x, y) hy
  simp only [U, row, hy, if_true]
  dsimp [g] at h
  rwa [if_neg (by omega : ¬x ≤ L)] at h

/-- Exit-count consequence of `wing_barrier`: at most one landing at each `m` in
`(L, R0 + 1]` and zero landings beyond `R0 + 1`. -/
theorem wing_exits {n : ℕ} {L R0 : ℤ} (hL : 0 ≤ L)
    (hwall : ∀ y : ℤ, 1 ≤ y → U n (L, y) ≤ 5 ∧ (R0 < L + y → U n (L, y) = 0))
    {m : ℤ} (hm : L < m) :
    c n m ≤ if m ≤ R0 + 1 then 1 else 0 := by
  have hb := wing_barrier hL hwall m 1 hm le_rfl
  have hc : c n m = (U n (m, 1) + 3) / 4 := by
    have h := boundary_count (actual n) m
    change ((U n (m, 1) : ℤ) + 3) / 4 = (c n m : ℤ) at h
    exact_mod_cast h.symm
  rw [hc]
  unfold wingCap at hb
  rw [if_pos ⟨hm, le_rfl⟩] at hb
  split_ifs at hb ⊢ <;> omega

end RotorDual
end
#print axioms RotorDual.super_quadratic
#print axioms RotorDual.scale_gap_exact
#print axioms RotorDual.doubling_gap_exact
#print axioms RotorDual.super_add_gap_exact
#print axioms RotorDual.super_add_ge
#print axioms RotorDual.energy_upper_q0
#print axioms RotorDual.energyDeficit_nonneg
#print axioms RotorDual.energyDeficit_scale_le
#print axioms RotorDual.energy_defect_identity
#print axioms RotorDual.wing_barrier
#print axioms RotorDual.wing_exits
