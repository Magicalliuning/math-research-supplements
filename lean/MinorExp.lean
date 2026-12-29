import Radicals
import SkewArea
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def expr8 (X : Op) (a : Shape) (D : Z3) (q : Bool) (p : Oct) : ℂ :=
  (sqrt8 a D p:ℂ)* (readZ X X (edgeA q p)*readZ X X (edgeB q p))
def total8 (X : Op) (a : Shape) (D : Z3) (q : Bool) : ℂ :=
   area (squeeze (flipOp q X) (dirD D) (dirD D)) (skew (axisZ a (dirD D)))
theorem s8 (X : Op) (D : Z3) (q : Bool) (b v : I3) :
    squeeze (flipOp q X) (dirD D) (dirD D) b v =
    ∑ g, ∑ i, (radical D g:ℂ)*X (ax q g b) (ax q i v)*(radical D i:ℂ) := by
  simp only [squeeze_ent,flip_ent,dirD,Complex.star_def,Complex.conj_ofReal]

theorem total8_sum (X : Op) (a : Shape) (D : Z3) (q : Bool) :
    total8 X a D q =
    ∑ b, ∑ c, ∑ v, ∑ w, ∑ g, ∑ i, ∑ h, ∑ j,
      expr8 X a D q (((b,c),(v,w)),((g,i),(h,j))) := by
  unfold total8 area
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [s8,s8]
  conv_lhs => arg 1; simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [expr8,sqrt8,sign8,lead,trail,edgeA,edgeB,readZ,Xc,if_false,Bool.false_eq_true,
    skew,of_apply,axisZ,dirD,Complex.ofReal_mul,Complex.ofReal_intCast,
    Int.cast_mul,Complex.star_def,map_mul,Complex.conj_ofReal,map_intCast]
  ring

theorem individual (X Q : Op) (a : Shape) {D : Z3} (hD : Dgood D) (q : Bool) (p : Oct) :
    (tw fun w => expr8 (rotate w X) a D q p).re = chargeTerm X Q a D q p := by
  rw [chargeTerm]
  unfold expr8
  rw [tw_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have he : (tw fun w => readZ (rotate w X) (rotate w X) (edgeA q p) *
      readZ (rotate w X) (rotate w X) (edgeB q p)).re =
        unrot X Q (edgeA q p) (edgeB q p) :=
    tw_re X Q _ _ _ _
  rw [he]
  by_cases h : charge (edgeA q p)+charge (edgeB q p)=0
  · rw [sqrt8_eq a hD p h]
  · simp [unrot,h]
theorem area_identity (X Q : Op) (a : Shape) {D : Z3} (hD : Dgood D) (q : Bool) :
    (tw fun w => total8 (rotate w X) a D q).re = areaReal X Q a D q := by
  simp only [total8_sum,tw_sum,Complex.re_sum,individual X Q a hD,areaReal]

end
end Wave.SOS

#print axioms Wave.SOS.area_identity
