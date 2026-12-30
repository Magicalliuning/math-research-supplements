import OneDirection
/-! The Hilbert–Schmidt square bound supplies the joint condition on
orthogonal test vectors without assuming that the two inputs commute. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.Ray
open U117
variable {I : Type} [Fintype I]

theorem unit_dot {u : I → ℂ} (hu : u ∈ unitSet I) : star u ⬝ᵥ u = 1 := by
  rw [sqLen_dot,show sqLen u = 1 from hu,Complex.ofReal_one]

theorem pair_idem {u v : I → ℂ} (hu : u ∈ unitSet I) (hv : v ∈ unitSet I)
    (ho : star u ⬝ᵥ v = 0) :
    (mark u+mark v)*(mark u+mark v) = mark u+mark v := by
  have he : star v ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct v u,ho,star_zero]
  simp [mark,Matrix.mul_add,Matrix.add_mul,vecMulVec_mul_vecMulVec,
    unit_dot hu,unit_dot hv,ho,he]

theorem pair_bound {T : SqM I} (ht : T.IsHermitian) {u v : I → ℂ}
    (hu : u ∈ unitSet I) (hv : v ∈ unitSet I) (ho : star u ⬝ᵥ v = 0)
    {a : ℝ} (ha : 0 ≤ a) (hh : ‖T‖^2 ≤ 2*a^2) :
    energy T u + energy T v ≤ 2*a := by
  let P := mark u + mark v
  have hp : P.IsHermitian := (posSemidef_vecMulVec_self_star u).1.add
    (posSemidef_vecMulVec_self_star v).1
  have hp2 : P*P = P := pair_idem hu hv ho
  have htr : P.trace.re = 2 := by
    rw [show P = mark u + mark v from rfl,trace_add,Complex.add_re,mark_trace,mark_trace,
      show sqLen u = 1 from hu,show sqLen v = 1 from hv]
    norm_num
  have he : (P*T).trace.re = energy T u + energy T v := by
    rw [show P = mark u + mark v from rfl,Matrix.add_mul,trace_add,Complex.add_re,
      trace_mark,trace_mark]; rfl
  have ht2 : (T*T).trace.re = ‖T‖^2 := by
    have h := gram_trace T
    rw [ht.eq] at h
    rw [h,Complex.ofReal_re]
  have hq (b : ℝ) : 0 ≤ ‖T‖^2 - 2*b*(energy T u+energy T v)+2*b^2 := by
    have hd := gram_trace (T-b • P)
    have h0 : 0 ≤ ((T-b • P)*(T-b • P)ᴴ).trace.re := by
      rw [hd,Complex.ofReal_re]; positivity
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hp.eq,ht.eq] at h0
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      hp2,trace_sub,trace_smul,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,
      trace_mul_comm T P,ht2,htr,he] at h0
    linarith only [h0]
  have hx := hq ((energy T u + energy T v)/2)
  nlinarith

variable [DecidableEq I]

theorem no_pair {T K : SqM I} (ht : T.IsHermitian) {a s : ℝ} (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hh : ‖T‖^2 ≤ 2*a^2)
    (hk : ((1-s*a) • (1 : SqM I)-K).PosSemidef) : OneBad (1-s • T-K) := by
  have he (z : I → ℂ) (hz : z ∈ unitSet I) (hn : energy (1-s • T-K) z < 0) :
      s*a < s*energy T z := by
    have h0 : energy (1 : SqM I) z = 1 := by
      rw [energy,one_mulVec,unit_dot hz,Complex.one_re]
    have hh0 := energy_nonneg hk z
    rw [energy_sub,energy_scale,h0] at hh0
    rw [energy_sub,energy_sub,energy_scale,h0] at hn
    linarith
  intro u hu v hv ho hu' hv'
  linarith only [he u hu hu',he v hv hv',mul_le_mul_of_nonneg_left (pair_bound ht hu hv ho ha hh) hs]

#print axioms pair_bound
#print axioms no_pair
end Qutrit.Ray
