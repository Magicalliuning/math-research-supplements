import RigidSix
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

/-- A positive contraction with integral trace, without the idempotence
    requirement. The target is a full interval of density matrix spectra. -/
structure Effect (k : ℕ) (R : Op) : Prop where
  pos : R.PosSemidef
  upper : (1-R).PosSemidef
  tr : R.trace = (k:ℂ)

def Valid (k : ℕ) : Prop := k=3 ∨ k=4 ∨ k=5

def scaleD (k : ℕ) := 9*price k-(k:ℝ)
def target (k : ℕ) (R : Op) := price k • (1:Op)-R

theorem Effect.flip {k : ℕ} {R : Op} (h : Effect k R) : Effect k (turn R) := by
  have a : (turn (1-R)).PosSemidef := h.upper.submatrix (fun i : Idx => i.swap)
  rw [turn_sub,turn_one] at a
  exact ⟨h.pos.submatrix (fun i : Idx => i.swap),a,(turn_trace _).trans h.tr⟩

theorem Effect.pull {k : ℕ} {R L : Op} (h : Effect k R) (hl : ortho L) :
    Effect k (Lᴴ*R*L) := by
  have he := h.upper.conjTranspose_mul_mul_same L
  rw [Matrix.mul_sub,Matrix.sub_mul,mul_one,hl.1] at he
  exact ⟨h.pos.conjTranspose_mul_mul_same L,he,(ortho_trace hl _).trans h.tr⟩

theorem Effect.defect {k : ℕ} {R : Op} (h : Effect k R) : (R-R*R).PosSemidef := by
  have a := h.pos.conjTranspose_mul_mul_same (1-R)
  have b := h.upper.conjTranspose_mul_mul_same R
  rw [h.upper.isHermitian.eq] at a
  rw [h.pos.isHermitian.eq] at b
  have e : R-R*R=(1-R)*R*(1-R)+R*(1-R)*R := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one,Matrix.mul_assoc]
    module
  rw [e]
  exact a.add b

theorem Effect.contract {k : ℕ} {R : Op} (h : Effect k R) :
    (1-((2:ℝ) • R-1)*((2:ℝ) • R-1)ᴴ).PosSemidef := by
  have e : 1-((2:ℝ) • R-1)*((2:ℝ) • R-1)ᴴ = (4:ℝ) • (R-R*R) := by
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,h.pos.isHermitian.eq,conjTranspose_one,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    module
  rw [e]
  exact h.defect.smul (by norm_num)

theorem scaleD_pos {k : ℕ} (h : Valid k) : 0<scaleD k := by
  rcases h with rfl|rfl|rfl <;> norm_num [scaleD,price,cash]

theorem target_tr {k : ℕ} {R : Op} (h : Effect k R) : (target k R).trace.re = scaleD k := by
  rw [target,trace_sub,Complex.sub_re,tr_real_scale,trace_one,h.tr]
  norm_num [Idx,I3,scaleD,mul_comm]

end
end Wave.Interval
#print axioms Wave.Interval.Effect.contract
#print axioms Wave.Interval.Effect.pull
#print axioms Wave.Interval.target_tr

