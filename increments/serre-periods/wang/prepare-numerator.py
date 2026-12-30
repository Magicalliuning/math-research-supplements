"""Prepare a new local source tree from the licensed external checkout.

BakerHeegnerStark sources Copyright 2026 Frankie Wang, Apache-2.0.
The changes for the Lean 4.36 compatibility subset are identified below.
No local changes are made in the given checkout.
"""
from pathlib import Path
import hashlib, subprocess, sys
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
if out.exists(): raise SystemExit('Choose a new output directory')
subprocess.run([sys.executable, str(Path(__file__).with_name("prepare-basic.py")), str(root), str(out)], check=True)
base="BakerHeegnerStark/ModularForms/"
def original(f):
    return subprocess.check_output(['git','-C',str(root),'show','HEAD:'+base+f]).decode()
(out/base/'DiscriminantCoefficients.lean').write_text(original('DiscriminantCoefficients.lean'))
s=original('QExpansion/Integral.lean')
s=s.replace('open scoped ArithmeticFunction.sigma Topology Manifold ModularForm',
            'open scoped ArithmeticFunction.sigma Topology Manifold ModularForm MatrixGroups')
start=s.index('  ext m\n  symm\n  let : FunLike',s.index('theorem qExpansion_discriminant_div_qParam_eq_map_int'))
end=s.index('/-- The entire q-expansion',start)
body="""  -- Lean 4.36 compatibility. Compare the two expansions through the zero
  -- modular form, avoiding unification of unbundled FunLike instances.
  let f : UpperHalfPlane → ℂ := fun z => discriminant z / Function.Periodic.qParam 1 (z : ℂ)
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := by
    have hp : Function.Periodic (discriminant ∘ UpperHalfPlane.ofComplex) 1 := by
      simpa only [CuspForm.coe_discriminant, Complex.ofReal_one] using
        SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL
    exact hp.div qParam_one_periodic
  have hh : MDiff f := discriminant_mdifferentiable.div qParam_one_mdifferentiable
      (fun τ => Function.Periodic.qParam_ne_zero (h := 1) (τ : ℂ))
  let A := (PowerSeries.pentagonalSeries ℂ) ^ 24
  have hs (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ => ((qExpansion 1 f).coeff n - A.coeff n) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) (0 : ℂ) := by
    have he : HasSum (fun n : ℕ => A.coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
        (f τ) := by
      unfold f
      rw [discriminant_eq_q_mul_eulerFunction, mul_div_cancel_left₀ _
        (Function.Periodic.qParam_ne_zero (h := 1) (τ : ℂ))]
      exact PowerSeries.hasSum_pentagonalSeries_pow 24
        (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    have hf := τ.hasSum_qExpansion one_pos hper hh (tendsto_discriminant_div_qParam.isBigO_one ℝ)
    simpa only [smul_eq_mul, sub_mul, sub_self] using hf.sub he
  ext m
  have he := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := (0 : ModularForm 𝒮ℒ 4)) (c := fun i => (qExpansion 1 f).coeff i - A.coeff i)
    (fun τ => by simpa using hs τ) m
  apply sub_eq_zero.mp
  simpa [UpperHalfPlane.qExpansion_zero] using he

"""
s=s[:start]+body+s[end:]
if hashlib.sha256(s.encode()).hexdigest() != "403fd4595ecfd47aca4c24e347b348d18928d74948a7d4c0b12bdee335410b71":
    raise RuntimeError('Unexpected numerator source')
(out/base/'QExpansion').mkdir()
(out/base/'QExpansion/Integral.lean').write_text(s)
