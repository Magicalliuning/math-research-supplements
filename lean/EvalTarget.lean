import Target
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev DField := I3 → I3 → I3 → Mat
abbrev XField := I3 → I3 → Mat

def xx (X : Coord) : XField := fun i j => line X (xc i j)
def tensorD (X : Coord) : DField := fun i j k => line X (dl i j k)
def mred (D : DField) (i j : I3) : Mat := ∑ a, ∑ b, D i a b * (D j a b)ᴴ
def red (D : DField) : Op := Matrix.of fun i j => mred D i.1 j.1 i.2 j.2

theorem line_add (X : Coord) (f g : Line) : line X (f+g) = line X f + line X g := by
  simp only [line,Pi.add_apply,add_smul,Finset.sum_add_distrib]
theorem line_smul (X : Coord) (n : ℤ) (f : Line) : line X (n • f) = n • line X f := by
  simp only [line,Pi.smul_apply,smul_assoc,Finset.smul_sum]
theorem line_g (X : Coord) (i j k : I3) :
    line X (dg i j k) = (2:ℤ) • X (sg i j k) := by
  simp [line,dg,ite_smul]
theorem tensorD_eq (X : Coord) (i j k : I3) :
    tensorD X i j k = (2:ℤ) • X (sg i j k) +
      sum3 (fun r => eps r i j • xx X k r + eps r i k • xx X j r) := by
  simp only [tensorD,dl,line_add,line_g,dx,sum3,line_smul,xx]
theorem dg_pure (i j k : I3) : PureLine (dg i j k) := by
  intro p hp
  have hn : p ≠ sg i j k := by
    rintro rfl
    exact Nat.not_le_of_gt (sg_pure _ _ _) hp
  exact if_neg hn
theorem dx_mix (i j k : I3) : MixLine (dx i j k) := by
  intro p hp
  simp only [dx,sum3,Pi.add_apply,Pi.smul_apply,xc_mix _ _ p hp,smul_zero,add_zero]
theorem pure_trace {A B : Mat} (z : ℂ) (ha : A = z • (1:Mat)) (hb : B.trace = 0) :
    (12:ℤ) • (A * Aᴴ) + (4:ℤ) • normOp B B = (4 * ((A+B) * (A+B)ᴴ).trace) • (1:Mat) := by
  subst A
  simp only [normOp,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_add,trace_smul,trace_one,trace_conjTranspose,hb,star_zero,add_zero,
    ← Int.cast_smul_eq_zsmul ℂ,smul_smul,smul_eq_mul]
  norm_num [I3]
  module
theorem ev_mass_one {X : Coord} (hx : ValidX X) (i j k : I3) :
    ev X ((12:ℤ) • kL (dg i j k) (dg i j k) + (4:ℤ) • kN (dx i j k) (dx i j k)) =
      (4 * (tensorD X i j k * (tensorD X i j k)ᴴ).trace) • (1:Mat) := by
  obtain ⟨g,hg⟩ := pure_scalars hx
  rw [ev_add,ev_smul,ev_smul,ev_l,ev_n,tensorD,dl,line_add]
  exact pure_trace _ (hg _ (dg_pure _ _ _)) (zero_trace hx (dx_mix _ _ _))

theorem trace_red (D : DField) :
    (red D).trace = ∑ i, ∑ j, ∑ k, (D i j k * (D i j k)ᴴ).trace := by
  simp only [red,Matrix.trace,diag_apply,of_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (mred D i i).trace = _
  rw [mred,trace_sum]
  exact Finset.sum_congr rfl fun j _ => trace_sum _ _

theorem ev_mass {X : Coord} (hx : ValidX X) :
    ev X massK = (4*(red (tensorD X)).trace) • (1:Mat) := by
  simp only [massK,sum3_eq,ev_sum,ev_mass_one hx,trace_red,Finset.mul_sum,Finset.sum_smul]
theorem ev_part (X : Coord) (i j : I3) :
    ev X (part i j) = mred (tensorD X) i j := by
  simp only [part,sum3_eq,ev_sum,ev_l,mred,tensorD]

def correction (X : Coord) : Op := Matrix.of fun i j => ev X (anti i.1 j.1) i.2 j.2
theorem ev_target {X : Coord} (hx : ValidX X) :
    make X goalK = (4 * (red (tensorD X)).trace) • (1:Op) -
      (8:ℂ) • red (tensorD X) + correction X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [make,goalK,correction,of_apply,ev_add,ev_sub,ev_smul,apply_ite (ev X),ev_part,ev_zero,
    ev_mass hx,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,red,Matrix.one_apply,
    Prod.mk.injEq,← Int.cast_smul_eq_zsmul ℂ,Int.cast_ofNat]
  by_cases hi : i=j <;> simp [hi,Matrix.one_apply]
end
end Wave.Cube
#print axioms Wave.Cube.ev_target
