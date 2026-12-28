import YangMillsInfrared
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set Filter
open scoped Topology
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- A single arbitrarily small bare-action increment beats any prescribed
physical exponential rate when the bare inverse coupling runs logarithmically. -/
theorem arbitrarily_large_physical_rate (W : WilsonRegularity C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → ∀ M : ℝ, 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ p, M*C.mesh N ≤ q*Real.exp (-(C.beta N p)*δ) := by
  obtain ⟨s,hs,hr⟩ := W.running
  let δ := 1/(2*(s+1))
  have dp : 0 < δ := by dsimp [δ]; positivity
  have hd (x : ℝ) : ((s+1)*x)*δ = x/2 := by dsimp [δ]; field_simp
  have den : Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have lg : Tendsto (fun N => Real.log (C.mesh N)⁻¹) atTop atTop := by
    simpa [WilsonFamily.mesh,Function.comp_def] using Real.tendsto_log_atTop.comp den
  refine ⟨δ,dp,?_⟩
  intro q hq M hM
  filter_upwards [hr 1 zero_lt_one, lg.eventually_gt_atTop (max 0 (2*Real.log (M/q)))] with N hN hL
  intro p
  let L := Real.log (C.mesh N)⁻¹
  have lp : 0 < L := (le_max_left ..).trans_lt hL
  have hbig : 2*Real.log (M/q) < L := (le_max_right ..).trans_lt hL
  have b : C.beta N p / L < s+1 := by linarith [(abs_lt.mp (hN p)).2]
  have b' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ lp).mp b).le dp.le
  rw [hd] at b'
  have hh : Real.log (M/q) ≤ L + -(C.beta N p)*δ := by linarith
  have h := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (div_pos hM hq),Real.exp_add] at h
  have mp : 0 < C.mesh N := by unfold WilsonFamily.mesh; positivity
  have el : Real.exp L = (C.mesh N)⁻¹ := Real.exp_log (inv_pos.mpr mp)
  rw [el, inv_mul_eq_div] at h
  have h₁ := (div_le_div_iff₀ hq mp).mp h
  linarith

theorem multiplicative_decay {M a : ℝ} (k : ℕ) (b : Fin k → ℝ) (nb : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1-M*a) :
    (∏ i, b i) ≤ Real.exp (-M*(k*a)) := by
  have h1 (i : Fin k) : b i ≤ Real.exp (-M*a) := by
    apply (hb i).trans
    linarith [Real.add_one_le_exp (-M*a)]
  calc
    _ ≤ ∏ _i : Fin k, Real.exp (-M*a) := Finset.prod_le_prod (fun i _ => nb i) (fun i _ => h1 i)
    _ = Real.exp (-M*(k*a)) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end
end YangMillsCycle
