import YangMillsReplicaTags

namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
abbrev ColorMatrix (ι : Type*) := Matrix ι ι ℂ

def normalizedTrace (A : ColorMatrix ι) : ℂ := A.trace / Fintype.card ι

def traceless (A : ColorMatrix ι) : ColorMatrix ι := A - normalizedTrace A • 1

theorem normalizedTrace_traceless (A : ColorMatrix ι) : normalizedTrace (traceless A) = 0 := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [traceless,normalizedTrace,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  field_simp
  ring

private theorem centered_pair (A B : ColorMatrix ι) :
    normalizedTrace (traceless A * traceless B) =
      normalizedTrace (A*B) - normalizedTrace A * normalizedTrace B := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [traceless,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    normalizedTrace,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  field_simp
  ring

/-- Conjugation of a colored endpoint preserves the full scalar contribution for every holonomy. -/
theorem singlet_split (A B H J : ColorMatrix ι) (hj : H*J = 1) (jh : J*H = 1) :
    normalizedTrace (A*(H*B*J)) =
      normalizedTrace A * normalizedTrace B + normalizedTrace (traceless A * (H*traceless B*J)) := by
  have tr : normalizedTrace (H*B*J) = normalizedTrace B := by
    unfold normalizedTrace
    rw [Matrix.trace_mul_cycle, jh, one_mul]
  have z : H*traceless B*J = traceless (H*B*J) := by
    unfold traceless
    rw [tr,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,hj]
  rw [z,centered_pair,tr]
  ring

variable {g : GaugeGroup} {l : ℕ+}

/-- After subtracting the product of the one-point traces, the original Wilson expectation
is exactly the covariance of scalar traces plus the transported traceless term. -/
theorem wilson_singlet_covariance (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β)
    (A B : Configuration g l → ColorMatrix ι) (H J : Configuration g l → ColorMatrix ι)
    (hj : ∀ U, H U * J U = 1) (jh : ∀ U, J U * H U = 1)
    (c₀ : Continuous (fun U => normalizedTrace (A U) * normalizedTrace (B U)))
    (c₁ : Continuous (fun U => normalizedTrace (traceless (A U) * (H U * traceless (B U) * J U)))) :
    let μ := wilsonLaw g l β C.haar
    let a := fun U => normalizedTrace (A U)
    let b := fun U => normalizedTrace (B U)
    (∫ U, normalizedTrace (A U * (H U * B U * J U)) ∂μ) - (∫ U, a U ∂μ) * ∫ U, b U ∂μ =
      ((∫ U, a U * b U ∂μ) - (∫ U, a U ∂μ) * ∫ U, b U ∂μ) +
        ∫ U, normalizedTrace (traceless (A U) * (H U * traceless (B U) * J U)) ∂μ := by
  dsimp only
  have he : (fun U => normalizedTrace (A U * (H U * B U * J U))) =
      fun U => normalizedTrace (A U) * normalizedTrace (B U) +
        normalizedTrace (traceless (A U) * (H U * traceless (B U) * J U)) :=
    funext fun U => singlet_split _ _ _ _ (hj U) (jh U)
  rw [he]
  rw [integral_add (YangMillsReplica.finite_continuous_integrable C hβ c₀)
    (YangMillsReplica.finite_continuous_integrable C hβ c₁)]
  ring

end
end YangMillsCycle
