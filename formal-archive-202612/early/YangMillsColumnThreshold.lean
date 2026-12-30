import YangMillsBasisDetection

namespace YangMillsColumnThreshold
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
noncomputable section

/-- The scaled sum of conditional variances has an upper bound on a
low-energy packet. A lower bound at the same scale excludes that packet
when it is reconstructed with its actual norm. -/
theorem packet_vanishes (mass form error : ℕ → ℝ) {N κ C m : ℝ}
    (hn : 0 ≤ N) (strict : C*m < κ)
    (recover : Tendsto mass atTop (𝓝 N)) (small : Tendsto error atTop (𝓝 0))
    (coercive : ∀ᶠ j in atTop, κ*mass j ≤ form j)
    (motion : ∀ᶠ j in atTop, form j ≤ C*m*mass j+error j) : N=0 := by
  have h := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul recover : Tendsto (fun j => κ*mass j) atTop (𝓝 (κ*N)))
    ((tendsto_const_nhds.mul recover).add small :
      Tendsto (fun j => C*m*mass j+error j) atTop (𝓝 (C*m*N+0)))
    (coercive.and motion |>.mono (fun j hj => hj.1.trans hj.2))
  rw [add_zero] at h
  by_contra nz
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right strict (lt_of_le_of_ne hn (Ne.symm nz)))

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The compared packets must recover the indicated spectral projections
in this selected T. A bound in a different finite-volume vacuum does not
supply the norm-recovery hypothesis. -/
theorem band_from_columns (T : Hierarchy C) (R : T.Reconstructed) (m κ A : ℝ)
    (strict : A*m<κ)
    (packets : ∀ w : List (T.labels.carrier × YangMills.TestFunction),
      (∀ x∈w, x.1∈YangMillsBasisDetection.letters T) →
      ∃ mass form error : ℕ → ℝ,
        Tendsto mass atTop (𝓝 (‖T.theory.energyMomentum.projection
          {p | 0 < time p ∧ time p < m} (T.theory.fields.vector w).1‖^2)) ∧
        Tendsto error atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, κ*mass j ≤ form j) ∧
        (∀ᶠ j in atTop, form j ≤ A*m*mass j+error j)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m}=0 := by
  apply (YangMillsBasisDetection.projection_iff T R m).mpr
  intro w hw
  obtain ⟨mass,form,error,recov,small,lower,upper⟩ := packets w hw
  have hz := packet_vanishes mass form error (sq_nonneg _) strict recov small lower upper
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

end
end YangMillsColumnThreshold
