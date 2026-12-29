import Request
import Sharp
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

abbrev Shape := I3 → ℝ
def den (k : ℕ) : ℤ := if k=5 then 100 else 1000
def stepP (k : ℕ) : ℤ := if k=5 then 1 else 1000
def cut (k : ℕ) : ℤ := if k=5 then 94 else if k=3 then 900 else 920
def threshold (k : ℕ) := (cut k:ℝ) / den k
def cash (k : ℕ) : ℤ := if k=5 then 178077 else if k=3 then 149999 else 158500
def price (k : ℕ) : ℝ := (cash k:ℝ)/100000

structure Band where
  lo : ℤ
  hi : ℤ
  purityMax : ℤ
  deriving Inhabited, DecidableEq, Repr

def window (k : ℕ) (b : Band) (T L : ℝ) :=
  (b.lo:ℝ) ≤ den k * L ∧ (den k:ℝ)*L ≤ b.hi ∧ (stepP k:ℝ)*T ≤ b.purityMax

structure ShapeOK (a : Shape) : Prop where
  pos : ∀ i, 0 ≤ a i
  order : Antitone a
  norm : ∑ i, a i ^ 2 = 1

structure Common (k : ℕ) (X Q : Op) : Prop where
  herm : X.IsHermitian
  trace : X.trace = 1
  proj : Proj k Q
  score : price k < (X*Q).trace.re

def Spectrum (Y : Op) (L : ℝ) : Prop :=
  ∃ U : Op, ∃ s : Idx → ℝ, ortho U ∧ Y=model U s ∧ ∀ i, s i ∈ Set.Icc (-1/2:ℝ) L

structure Angular (k : ℕ) (W Q : Op) (a : Shape) (L : ℝ) : Prop extends Common k W Q where
  block : BP W
  commute : W*Q=Q*W
  spectrum : Spectrum (rowPT W) L
  eigen : rowPT W *ᵥ diagv a = (L:ℂ) • diagv a

structure EdgeTest (k : ℕ) (X Q : Op) (a : Shape) : Prop extends Common k X Q where
  eigen : rowPT X *ᵥ diagv a = (threshold k:ℂ) • diagv a
  prod : ∀ x y : Col, star y ⬝ᵥ (fun i => (a i:ℂ)*x i) = 0 →
    0 ≤ (star (tensorCol x y) ⬝ᵥ X *ᵥ tensorCol x y).re

theorem anchor4 : price 5 ≤ 1+t4⁻¹ := by
  have h := t4_bracket.2
  have he : 0 < t4 := by linarith [t4_pos]
  rw [← sub_le_iff_le_add',le_inv_comm₀] <;> norm_num [price,cash] <;> linarith
theorem anchor5 : price 4 ≤ 1+t5⁻¹ := by
  have h := t5_bracket.2
  have he : 0 < t5 := by linarith [t5_pos]
  rw [← sub_le_iff_le_add',le_inv_comm₀] <;> norm_num [price,cash] <;> linarith
theorem step_pos (k : ℕ) : 0 < (den k:ℝ) := by unfold den; split <;> norm_num
theorem threshold_lt_one (k : ℕ) : threshold k < 1 := by
  unfold threshold cut den
  split_ifs <;> norm_num

theorem diagv_norm {a : Shape} (ha : ShapeOK a) : star (diagv a) ⬝ᵥ diagv a = 1 := by
  have e := congrArg (fun z : ℝ => (z:ℂ)) ha.norm
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one] at e
  simpa [diagv,dotProduct,Fintype.sum_prod_type,apply_ite star,sq] using e

theorem model_rotate {U L : Op} (hu : ortho U) (hl : ortho L) (s : Idx → ℝ) :
    ortho (Lᴴ*U) ∧ Lᴴ * model U s * L = model (Lᴴ*U) s := by
  constructor
  · apply ortho_of_cols
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ L Lᴴ,
      hl.2,mul_one,hu.1]
  · simp only [model,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem spectrum_local {Y U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hn : Normal Y) (h : Sorted Y U e s) {L : Op} (hl : ortho L) :
    Spectrum (Lᴴ*Y*L) (s (e 0)) := by
  obtain ⟨hu,hv⟩ := model_rotate h.un hl s
  refine ⟨Lᴴ*U,s,hu,by rw [h.out,hv],?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨sorted_floor hn h _,h.sorted (Fin.zero_le _)⟩

end
end Wave.Edge

#print axioms Wave.Edge.anchor4
#print axioms Wave.Edge.anchor5
#print axioms Wave.Edge.spectrum_local
