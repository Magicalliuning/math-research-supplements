import GapAdd
import BoxExplicit
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem matrix_margin {X W : Op} {s : ℝ}
    (hc : ∀ Y, Density Y → Sep (X+s • rowPT Y)) (hw : Normal W) :
    ((W*X).trace.re • (1:Op)+s • rowPT W).PosSemidef := by
  apply positive_on_units
  · unfold IsHermitian
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
      star_trivial,star_trivial,conjTranspose_one,(pt_hermitian hw.1.1).eq]
  intro v hv
  have h := bp_sep hw.1 (hc (ket v) ⟨ket_pos _,unit_trace hv⟩)
  rw [Matrix.mul_add,Matrix.mul_smul,trace_add,Complex.add_re,tr_real_scale] at h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,trace_add,Complex.add_re,
      tr_real_scale,tr_real_scale,unit_trace hv,Complex.one_re,mul_one,pt_bilinear]
  exact h

theorem at_limit_ppt {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P) :
    PPT (1+r • P) := by
  have hn := (at_positive h).le
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ppt4 hn le_rfl P hp.1 hp.2.1 hp.2.2
  · exact ppt5 hn le_rfl P hp.1 hp.2.1 hp.2.2
  · exact ppt6 hn le_rfl P hp.1 hp.2.1 hp.2.2

/-- A uniform amount of arbitrary partial-transpose noise can be added
    to every endpoint, including the singular PPT orbit. -/
theorem buffered_end {p : ℕ} {r : ℝ} (h : pairAt p r) {P Y : Op}
    (hp : IsProjection p P) (hy : Density Y) {s : ℝ} (hs : s ∈ Set.Icc 0 (allowance p r)) :
    Sep (1+r • P+s • rowPT Y) :=
  extra_sep h (all_rules h) hp hy (at_positive h).le (at_limit_ppt h hp) hs.1 hs.2

/-- Quantitative exclusion of any witness whose partial transpose has
    a negative eigenvalue, for every projection on a given ray. -/
theorem end_margin {p : ℕ} {r : ℝ} (h : pairAt p r) {P W : Op}
    (hp : IsProjection p P) (hw : Normal W) :
    0 < allowance p r ∧
    ((W*(1+r • P)).trace.re • (1:Op)+allowance p r • rowPT W).PosSemidef :=
  ⟨allowance_pos h,matrix_margin
    (fun _ hy => buffered_end h hp hy ⟨(allowance_pos h).le,le_rfl⟩) hw⟩

theorem support_pt {p : ℕ} {r : ℝ} (h : pairAt p r) {P W : Op}
    (hp : IsProjection p P) (hw : Normal W) (hz : (W*(1+r • P)).trace.re=0) :
    (rowPT W).PosSemidef := by
  obtain ⟨hc,hm⟩ := end_margin h hp hw
  rw [hz,zero_smul,zero_add] at hm
  have g := hm.smul (inv_pos.mpr hc).le
  rwa [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at g

end
end Wave.Interval
set_option pp.fullNames true
#print Wave.Interval.allowance
#check Wave.Interval.buffered_end
#check Wave.Interval.end_margin
#print axioms Wave.Interval.allowance_pos
#print axioms Wave.Interval.extra_sep
#print axioms Wave.Interval.matrix_margin
#print axioms Wave.Interval.buffered_end
#print axioms Wave.Interval.end_margin
#print axioms Wave.Interval.support_pt
