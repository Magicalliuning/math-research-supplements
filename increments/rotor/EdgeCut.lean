import EnergyDefect

/-!
Local refinement estimates for A402155. From a draft of Liuning Peng
(@Magicalliuning) with Antigravity (Gemini), repaired and verified
with OpenAI Codex (GPT-6). Apache-2.0.
-/
noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155
set_option maxHeartbeats 1800000
def cutChi (M : ℕ) (p : Pt) : ℝ :=
  if rho p ≤ M then 1
  else if 2 * M ≤ rho p then 0
  else (2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)

lemma cutChi_bounds {M : ℕ} (hM : 1 ≤ M) (p : Pt) : 0 ≤ cutChi M p ∧ cutChi M p ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold cutChi
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hlt1 : (M : ℝ) < (rho p : ℝ) := by exact_mod_cast (by omega : M < rho p)
    have hlt2 : (rho p : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (by omega : rho p < 2 * M)
    exact ⟨div_nonneg (by linarith) hM_pos.le, (div_le_one hM_pos).mpr (by linarith)⟩

lemma cutChi_lip {M : ℕ} (hM : 1 ≤ M) {p q : Pt} (hstep : |(rho p : ℤ) - (rho q : ℤ)| ≤ 1) :
    |cutChi M p - cutChi M q| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let clamp : ℕ → ℝ := fun r => max 0 (min 1 ((2 * (M : ℝ) - (r : ℝ)) / (M : ℝ)))
  have hEq : ∀ v : Pt, cutChi M v = clamp (rho v) := by
    intro v; unfold cutChi; dsimp only [clamp]
    split_ifs with h1 h2
    · have hr : (rho v : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      have hge1 : 1 ≤ (2 * (M : ℝ) - (rho v : ℝ)) / (M : ℝ) := (one_le_div hM_pos).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · have hr : 2 * (M : ℝ) ≤ (rho v : ℝ) := by exact_mod_cast h2
      have hle0 : (2 * (M : ℝ) - (rho v : ℝ)) / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    · have hlt1 : (M : ℝ) < (rho v : ℝ) := by exact_mod_cast (by omega : M < rho v)
      have hlt2 : (rho v : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (by omega : rho v < 2 * M)
      have h0 : 0 ≤ (2 * (M : ℝ) - (rho v : ℝ)) / (M : ℝ) := div_nonneg (by linarith) hM_pos.le
      have h1' : (2 * (M : ℝ) - (rho v : ℝ)) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
      rw [min_eq_right h1', max_eq_right h0]
  rw [hEq p, hEq q]
  have hlin : |((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) - ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ))| ≤ 1 / (M : ℝ) := by
    have heq : ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) - ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ)) =
        ((rho q : ℝ) - (rho p : ℝ)) / (M : ℝ) := by ring
    rw [heq, abs_div, abs_of_pos hM_pos]
    apply div_le_div_of_nonneg_right _ hM_pos.le
    have hZ : |(rho q : ℤ) - (rho p : ℤ)| ≤ 1 := by
      have : (rho q : ℤ) - (rho p : ℤ) = -((rho p : ℤ) - (rho q : ℤ)) := by ring
      rw [this, abs_neg]; exact hstep
    have hR : |((rho q : ℤ) - (rho p : ℤ) : ℝ)| ≤ (1 : ℝ) := by exact_mod_cast hZ
    simpa using hR
  have h1 : |max 0 (min 1 ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ))) -
      max 0 (min 1 ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ)))| ≤
      |min 1 ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) -
       min 1 ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ))| := by
    have hm := abs_max_sub_max_le_max (0 : ℝ)
      (min 1 ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ))) 0
      (min 1 ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ)))
    simp only [sub_self,abs_zero] at hm
    exact hm.trans (max_le (abs_nonneg _) le_rfl)
  have h2 : |min 1 ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) -
      min 1 ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ))| ≤
      |((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) - ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ))| := by
    have hm := abs_min_sub_min_le_max (1 : ℝ)
      ((2 * (M : ℝ) - (rho p : ℝ)) / (M : ℝ)) 1
      ((2 * (M : ℝ) - (rho q : ℝ)) / (M : ℝ))
    simp only [sub_self,abs_zero] at hm
    exact hm.trans (max_le (abs_nonneg _) le_rfl)
  exact h1.trans (h2.trans hlin)
lemma sum_Ico_mul_split' {m : ℕ} (hm : 1 ≤ m) (a b : ℤ) (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ Z ∈ Ico ((m : ℤ) * a) ((m : ℤ) * b), f Z =
      ∑ q ∈ Ico a b, ∑ r ∈ range m, f ((m : ℤ) * q + (r : ℤ)) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun Z _ => (Z / (m : ℤ), (Z % (m : ℤ)).toNat)) ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_Ico] at hZ
    simp only [mem_product, mem_Ico, mem_range]
    have h0 : 0 ≤ Z % (m : ℤ) := Int.emod_nonneg Z hmZ.ne'
    have hlt : Z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos Z hmZ
    have hdiv := Int.mul_ediv_add_emod Z (m : ℤ)
    exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩
  · intro Z₁ _ Z₂ _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Int.mul_ediv_add_emod Z₁ (m : ℤ)
    have h2 := Int.mul_ediv_add_emod Z₂ (m : ℤ)
    have hr1 : 0 ≤ Z₁ % (m : ℤ) := Int.emod_nonneg Z₁ hmZ.ne'
    have hr2 : 0 ≤ Z₂ % (m : ℤ) := Int.emod_nonneg Z₂ hmZ.ne'
    have hmod : Z₁ % (m : ℤ) = Z₂ % (m : ℤ) := by omega
    rw [heq.1, hmod] at h1; linarith
  · rintro ⟨q, r⟩ hqr
    simp only [mem_product, mem_Ico, mem_range] at hqr
    refine ⟨(m : ℤ) * q + (r : ℤ), ?_, ?_⟩
    · simp only [mem_Ico]; exact ⟨by nlinarith, by nlinarith⟩
    · have hdiv : ((m : ℤ) * q + (r : ℤ)) / (m : ℤ) = q := by
        rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hmod : ((m : ℤ) * q + (r : ℤ)) % (m : ℤ) = (r : ℤ) := by
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      simp [hdiv, hmod]
  · intro Z _
    have h0 : 0 ≤ Z % (m : ℤ) := Int.emod_nonneg Z hmZ.ne'
    have hdiv := Int.mul_ediv_add_emod Z (m : ℤ)
    have hcast : (((Z % (m : ℤ)).toNat : ℕ) : ℤ) = Z % (m : ℤ) := Int.toNat_of_nonneg h0
    rw [hcast, hdiv]

/-- Pointwise edge inequality on inner/annulus regions (`rc ≤ 2 K + 2`). -/
lemma edge_inner_bound {α ra rb wdiff err_e A : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA0 : 0 ≤ A) (herr : |err_e| ≤ A) :
    (phi wdiff - wdiff ^ 2) + (((1 - α) * ra + α * rb) - err_e) ^ 2 ≤
      1 / 4 + ((1 - α) * ra ^ 2 + α * rb ^ 2) + 2 * A ^ 2 + 3 * A * (|ra| + |rb|) := by
  have hpsi : phi wdiff - wdiff ^ 2 ≤ 1 / 4 := by linarith [phi_le_sq_add_quarter wdiff]
  have hconv : ((1 - α) * ra + α * rb) ^ 2 ≤ (1 - α) * ra ^ 2 + α * rb ^ 2 := by
    have hid : ((1 - α) * ra + α * rb) ^ 2 =
        (1 - α) * ra ^ 2 + α * rb ^ 2 - α * (1 - α) * (ra - rb) ^ 2 := by ring
    have hnn : 0 ≤ α * (1 - α) * (ra - rb) ^ 2 := mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)
    linarith
  have habs_comb : |(1 - α) * ra + α * rb| ≤ |ra| + |rb| := by
    calc |(1 - α) * ra + α * rb|
        ≤ |(1 - α) * ra| + |α * rb| := abs_add_le _ _
      _ = (1 - α) * |ra| + α * |rb| := by rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hα0]
      _ ≤ 1 * |ra| + 1 * |rb| := by nlinarith [abs_nonneg ra, abs_nonneg rb]
      _ = |ra| + |rb| := by ring
  have hcross : -2 * ((1 - α) * ra + α * rb) * err_e ≤ 2 * A * (|ra| + |rb|) := by
    have h1 : -2 * ((1 - α) * ra + α * rb) * err_e ≤ 2 * |(1 - α) * ra + α * rb| * |err_e| := by
      have := le_abs_self (-2 * ((1 - α) * ra + α * rb) * err_e)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith
    have h2 : 2 * |(1 - α) * ra + α * rb| * |err_e| ≤ 2 * (|ra| + |rb|) * A :=
      mul_le_mul (by linarith) herr (abs_nonneg _) (by positivity)
    linarith
  have hsq : err_e ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs err_e]; exact pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hexp : (((1 - α) * ra + α * rb) - err_e) ^ 2 =
      ((1 - α) * ra + α * rb) ^ 2 - 2 * ((1 - α) * ra + α * rb) * err_e + err_e ^ 2 := by ring
  have hA_nn : 0 ≤ A * (|ra| + |rb|) := mul_nonneg hA0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith [sq_nonneg A]

/-- Pointwise edge inequality on the outer region (`rc ≥ 2 K + 3`) with exact `ψ` + `L²` cancellation. -/
lemma edge_outer_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {a b : ℤ} {ga gb ra rb err_e A : ℝ}
    (hra : ra = (a : ℝ) - ga) (hrb : rb = (b : ℝ) - gb)
    (hA0 : 0 ≤ A) (herr : |err_e| ≤ A) (hg : |ga - gb| ≤ A) :
    (phi ((1 - α) * (a : ℝ) + α * (b : ℝ)) - ((1 - α) * (a : ℝ) + α * (b : ℝ)) ^ 2) +
      (((1 - α) * ra + α * rb) - err_e) ^ 2 ≤
      ((1 - α) * ra ^ 2 + α * rb ^ 2) + 2 * A ^ 2 + 3 * A * (|ra| + |rb|) := by
  have hphi_le : phi ((1 - α) * (a : ℝ) + α * (b : ℝ)) ≤ (1 - α) * (a : ℝ) ^ 2 + α * (b : ℝ) ^ 2 := by
    have hc := phi_convex.2 (Set.mem_univ (a : ℝ)) (Set.mem_univ (b : ℝ)) (show (0:ℝ) ≤ 1-α by linarith) hα0 (by ring)
    simp only [smul_eq_mul, phi_int] at hc; exact hc
  have hpsi : phi ((1 - α) * (a : ℝ) + α * (b : ℝ)) - ((1 - α) * (a : ℝ) + α * (b : ℝ)) ^ 2 ≤
      α * (1 - α) * ((a : ℝ) - (b : ℝ)) ^ 2 := by
    have hid : (1 - α) * (a : ℝ) ^ 2 + α * (b : ℝ) ^ 2 - ((1 - α) * (a : ℝ) + α * (b : ℝ)) ^ 2 =
        α * (1 - α) * ((a : ℝ) - (b : ℝ)) ^ 2 := by ring
    linarith
  have hcomb_sq : ((1 - α) * ra + α * rb) ^ 2 =
      (1 - α) * ra ^ 2 + α * rb ^ 2 - α * (1 - α) * (ra - rb) ^ 2 := by ring
  have hdiff_ab : (a : ℝ) - (b : ℝ) = (ra - rb) + (ga - gb) := by linarith
  have hsq_diff : ((a : ℝ) - (b : ℝ)) ^ 2 - (ra - rb) ^ 2 =
      (ga - gb) ^ 2 + 2 * (ga - gb) * (ra - rb) := by rw [hdiff_ab]; ring
  have hα_bd : 0 ≤ α * (1 - α) ∧ α * (1 - α) ≤ 1 / 4 :=
    ⟨mul_nonneg hα0 (by linarith), by nlinarith [sq_nonneg (α - 1 / 2)]⟩
  have hpair : α * (1 - α) * (((a : ℝ) - (b : ℝ)) ^ 2 - (ra - rb) ^ 2) ≤
      (1 / 4) * A ^ 2 + (1 / 2) * A * (|ra| + |rb|) := by
    rw [hsq_diff]
    have hg2 : (ga - gb) ^ 2 ≤ A ^ 2 := by rw [← sq_abs (ga - gb)]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
    have hgr : 2 * (ga - gb) * (ra - rb) ≤ 2 * A * (|ra| + |rb|) := by
      have h1 : 2 * (ga - gb) * (ra - rb) ≤ 2 * |ga - gb| * |ra - rb| := by
        have := le_abs_self (2 * (ga - gb) * (ra - rb))
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this; linarith
      have h2 : |ra - rb| ≤ |ra| + |rb| := abs_sub ra rb
      have h3 : 2 * |ga - gb| * |ra - rb| ≤ 2 * A * (|ra| + |rb|) :=
        mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      linarith
    have hsum : (ga - gb) ^ 2 + 2 * (ga - gb) * (ra - rb) ≤ A ^ 2 + 2 * A * (|ra| + |rb|) := by linarith
    have hnn : 0 ≤ A ^ 2 + 2 * A * (|ra| + |rb|) := by positivity
    calc α * (1 - α) * ((ga - gb) ^ 2 + 2 * (ga - gb) * (ra - rb))
        ≤ α * (1 - α) * (A ^ 2 + 2 * A * (|ra| + |rb|)) := mul_le_mul_of_nonneg_left hsum hα_bd.1
      _ ≤ (1 / 4) * (A ^ 2 + 2 * A * (|ra| + |rb|)) := mul_le_mul_of_nonneg_right hα_bd.2 hnn
      _ = (1 / 4) * A ^ 2 + (1 / 2) * A * (|ra| + |rb|) := by ring
  have habs_comb : |(1 - α) * ra + α * rb| ≤ |ra| + |rb| := by
    calc |(1 - α) * ra + α * rb| ≤ |(1 - α) * ra| + |α * rb| := abs_add_le _ _
      _ = (1 - α) * |ra| + α * |rb| := by rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hα0]
      _ ≤ 1 * |ra| + 1 * |rb| := by nlinarith [abs_nonneg ra, abs_nonneg rb]
      _ = |ra| + |rb| := by ring
  have hcross : -2 * ((1 - α) * ra + α * rb) * err_e ≤ 2 * A * (|ra| + |rb|) := by
    have h1 : -2 * ((1 - α) * ra + α * rb) * err_e ≤ 2 * |(1 - α) * ra + α * rb| * |err_e| := by
      have := le_abs_self (-2 * ((1 - α) * ra + α * rb) * err_e)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this; linarith
    have h2 : 2 * |(1 - α) * ra + α * rb| * |err_e| ≤ 2 * (|ra| + |rb|) * A :=
      mul_le_mul (by linarith) herr (abs_nonneg _) (by positivity)
    linarith
  have hsq : err_e ^ 2 ≤ A ^ 2 := by rw [← sq_abs err_e]; exact pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hexp : (((1 - α) * ra + α * rb) - err_e) ^ 2 =
      ((1 - α) * ra + α * rb) ^ 2 - 2 * ((1 - α) * ra + α * rb) * err_e + err_e ^ 2 := by ring
  have hA_nn : 0 ≤ A * (|ra| + |rb|) := mul_nonneg hA0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith [sq_nonneg A]

end RotorLog
end
#print axioms RotorLog.cutChi_lip
#print axioms RotorLog.edge_inner_bound
#print axioms RotorLog.edge_outer_bound
