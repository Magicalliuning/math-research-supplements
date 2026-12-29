import Frame
import Red
open Matrix Zeta2
open scoped ComplexOrder
namespace Wave.Cube
noncomputable section
def ext2 (u v : Vec) := tensorCol u v - tensorCol v u
def ext3 (v : I3 → Vec) (i : Idx) :=
  v 0 i • ext2 (v 1) (v 2) + v 1 i • ext2 (v 2) (v 0) + v 2 i • ext2 (v 0) (v 1)
def wedge (v : I3 → Vec) : Alt3 := fun i j k => ext3 v i (j,k)
theorem wedge_skew (v : I3 → Vec) : Skew (wedge v) := by
  constructor <;> intro i j k <;>
    simp only [wedge,ext3,Pi.add_apply,Pi.smul_apply,ext2,Pi.sub_apply,tensorCol,smul_eq_mul] <;>
    ring
theorem wedge_product {v : I3 → Vec} {Q : Op} (hv : Frame Q v) (i j : Idx) :
    star (ext3 v j) ⬝ᵥ ext3 v i = 2 * Q i j := by
  rw [hv.source,Fin.sum_univ_three]
  simp only [ext3,ext2,star_add,star_sub,star_smul,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,tensor_dot,hv.unit,smul_eq_mul]
  norm_num [indices]
  ring
theorem wedge_red {v : I3 → Vec} {Q : Op} (hv : Frame Q v) :
    red (sliceT (wedge v)) + turn (red (sliceT (swapT (wedge v)))) = (4:ℂ) • Q := by
  ext i j
  have he := wedge_product hv i j
  rw [dotProduct,Fintype.sum_prod_type] at he
  simp only [Pi.star_apply] at he
  rw [both_red (wedge_skew v),Matrix.smul_apply,smul_eq_mul]
  simp only [wedge,mul_comm (ext3 v i _)]
  rw [he]
  ring
end
end Wave.Cube
#print axioms Wave.Cube.wedge_red

