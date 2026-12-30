import TiltMatrix
import TiltTile
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

set_option maxHeartbeats 4000000

private theorem idx3 (u : I3) : u = 0 ∨ u = 1 ∨ u = 2 := by
  fin_cases u <;> decide


theorem form4 (T u v : ℝ) :
    1+T • plane 4 u v = brick 0 1 (T*v) (T*v) (T*v) (1+T*u) (1+T*(1-u)) +
      brick 0 2 (1-T*v) ((1+T)/2) (T*v) (1+T*u) (1+T*(1-u)) +
      brick 1 2 (1-T*v) ((1+T)/2) (T*v) (1+T*u) (1+T*(1-u)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [brick,cell,Matrix.add_apply,Matrix.sub_apply,plane,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,part,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices,a_table,bVal]

theorem form5 (T u v : ℝ) :
    1+T • plane 5 u v = brick 0 1 ((T*v)^2) 1 (T*v) (1+T*u) (1+T*(1-u)) +
      brick 0 2 (1-(T*v)^2) (1+T) (T*v) (1+T*u) (1+T*(1-u)) +
      cell 1 2 (1+T) + cell 2 1 (1+T) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [brick,cell,Matrix.add_apply,Matrix.sub_apply,plane,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,part,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices,a_table,bVal]

theorem form6 (T u v : ℝ) :
    1+T • plane 6 u v = brick 0 1 1 1 (T*v) (1+T*u) (1+T*(1-u)) +
      cell 0 2 (1+T) + cell 2 0 (1+T) + cell 1 2 (1+T) + cell 2 1 (1+T) +
      cell 2 2 (1+T) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [brick,cell,Matrix.add_apply,Matrix.sub_apply,plane,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul,part,of_apply,mask,keep,Matrix.single_apply]
  rcases idx3 i with rfl|rfl|rfl <;> rcases idx3 a with rfl|rfl|rfl <;>
    rcases idx3 j with rfl|rfl|rfl <;> rcases idx3 b with rfl|rfl|rfl <;>
    norm_num [indices,a_table,bVal]

end
end Wave.Tilt
#print axioms Wave.Tilt.form4
#print axioms Wave.Tilt.form5
#print axioms Wave.Tilt.form6

