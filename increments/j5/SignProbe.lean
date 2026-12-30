import Mixture
/-! A sign flip can preserve all entry magnitudes and the whole global
spectrum while changing the partial transpose sign in a specified basis.
This example tests fixed-orientation reasoning only. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.SignProbe
open Wick U117

def side : LocalVec := fun i => if i.val = 2 then 0 else 1
def plain : Ket := productVec side side
def sign (ij : Ix) : ℂ := if ij.1.val = 1 ∧ ij.2.val = 1 then -1 else 1
def flipped : Ket := fun i => sign i * plain i
def tester : Ket := fun i => if i.1.val = 0 ∧ i.2.val = 0 then 1 else -plain i
def gate : Op := diagonal sign

def noisy (s r : ℝ) (v : Ket) : Op := s • (1 : Op) + r • outer v

theorem sign_unit (i : Ix) : sign i * sign i = 1 := by unfold sign; split <;> simp
theorem sign_star (i : Ix) : star (sign i) = sign i := by unfold sign; split <;> simp

theorem gate_star : gateᴴ = gate := by
  ext i j
  rw [gate,conjTranspose_apply]
  by_cases h : i = j
  · subst j; rw [diagonal_apply_eq,sign_star]
  · rw [diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h),star_zero]

theorem gate_unit : gateᴴ * gate = 1 ∧ gate * gateᴴ = 1 := by
  rw [gate_star,gate,diagonal_mul_diagonal]
  have h : (fun i => sign i * sign i) = (1 : Ket) := funext sign_unit
  simp [h]

theorem entry (M : Op) (i j : Ix) :
    (gate * M * gateᴴ) i j = sign i * M i j * sign j := by
  rw [gate_star,gate,mul_diagonal,diagonal_mul]

theorem same_spectrum (s r : ℝ) :
    gate * noisy s r plain * gateᴴ = noisy s r flipped := by
  have he : gate * outer plain * gateᴴ = outer flipped := by
    ext i j
    rw [entry]
    simp only [outer,vecMulVec_apply,Pi.star_apply,flipped,star_mul,sign_star]
    ring
  rw [noisy,noisy,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,gate_unit.2,he]

theorem statistics (s r : ℝ) :
    (∀ i, noisy s r plain i i = noisy s r flipped i i) ∧
    (∀ i j, ‖noisy s r plain i j‖ = ‖noisy s r flipped i j‖) := by
  rw [← same_spectrum]
  constructor
  · intro i
    rw [entry,mul_comm (sign i),mul_assoc,sign_unit,mul_one]
  · intro i j
    have he (k : Ix) : ‖sign k‖ = 1 := by unfold sign; split <;> simp
    rw [entry,norm_mul,norm_mul,he,he,mul_one,one_mul]

theorem sep_plain {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : Sep (noisy s r plain) := by
  have h1 : Sep 1 := by
    rw [← basis_sum]
    exact Sep.sum _ fun i => sep_hull (subset_convexHull ℝ atoms (basis_mem i))
  exact .add (.scale hs h1) (.scale hr (.product side side))

theorem trace_plain : (outer plain).trace = 4 := by
  norm_num [outer,trace_vecMulVec,dotProduct,Fintype.sum_prod_type,
    Fin.sum_univ_succ,plain,productVec,side]

theorem both_density {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ht : 9*s+4*r=1) :
    Density (noisy s r plain) ∧ Density (noisy s r flipped) := by
  have hp : (noisy s r plain).PosSemidef :=
    (PosSemidef.one.smul hs).add ((posSemidef_vecMulVec_self_star _).smul hr)
  have h1 : (noisy s r plain).trace = 1 := by
    rw [noisy,trace_add,trace_smul,trace_smul,trace_plain,Matrix.trace_one]
    norm_num [Ix,Complex.real_smul]
    have hc := congrArg Complex.ofReal (by linarith : s * 9 + r * 4 = 1)
    push_cast at hc ⊢
    exact hc
  refine ⟨⟨hp,h1⟩,?_⟩
  rw [← same_spectrum]
  exact ⟨hp.mul_mul_conjTranspose_same _,by rw [trace_mul_cycle,gate_unit.1,Matrix.one_mul,h1]⟩

theorem negative_mode : revA (outer flipped) *ᵥ tester = (-2 : ℝ) • tester := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [revA,outer,flipped,plain,side,sign,tester,productVec,vecMulVec_apply,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.real_smul]

theorem energy_test (s r : ℝ) : energy (revA (noisy s r flipped)) tester = 4*(s-2*r) := by
  have hI : revA (1 : Op) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [revA,Matrix.one_apply,eq_comm (a:=k) (b:=i)]
  have he : revA (noisy s r flipped) = s • revA 1 + r • revA (outer flipped) := rfl
  have hh : star tester ⬝ᵥ tester = 4 := by
    norm_num [tester,plain,side,productVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ]
  rw [he,hI,energy_add,energy_scale,energy_scale,energy,energy,Matrix.one_mulVec,
    negative_mode,dotProduct_smul,hh]
  norm_num [Complex.real_smul]
  ring

theorem loses_ppt {s r : ℝ} (h : s < 2*r) :
    ¬ (revA (noisy s r flipped)).PosSemidef := by
  intro hh
  have hn := energy_nonneg hh tester
  rw [energy_test] at hn
  linarith

theorem statistics_fail {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ht : 9*s+4*r=1)
    (h : s < 2*r) :
    ∃ A B U : Op, Density A ∧ Density B ∧ Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ U*A*Uᴴ = B ∧
      (∀ i, A i i = B i i) ∧ (∀ i j, ‖A i j‖ = ‖B i j‖) ∧ Mixture A ∧
      ¬ (revA B).PosSemidef ∧ ¬ Mixture B ∧ ¬ AbsolutePPT A := by
  have hd := both_density hs hr ht
  have hn := loses_ppt h
  refine ⟨_,_,gate,hd.1,hd.2,gate_unit.1,gate_unit.2,same_spectrum s r,
    (statistics s r).1,(statistics s r).2,
    (sep_iff_mixture hd.1.2).mp (sep_plain hs hr),hn,fun hm => hn hm.sep.ppt,?_⟩
  intro ha
  have hp := ha gate gate_unit.1 gate_unit.2
  rw [same_spectrum] at hp
  exact hn hp

#check statistics_fail
#print axioms statistics_fail
#print axioms same_spectrum
#print axioms statistics
#print axioms both_density
#print axioms loses_ppt
end Qutrit.SignProbe
