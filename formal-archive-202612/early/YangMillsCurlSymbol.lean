import Mathlib

namespace YangMillsCurlSymbol
open Module Submodule LinearMap
noncomputable section

abbrev Axis := Fin 4
abbrev OneForm := Axis → ℂ

/-- The lattice curl in a nonzero momentum fiber, recorded on all
ordered pairs. Doubling antisymmetric coordinates does not change rank. -/
def curl (v : OneForm) : OneForm →ₗ[ℂ] (Axis → Axis → ℂ) where
  toFun a i j := v i*a j-v j*a i
  map_add' a b := by ext i j; simp; ring
  map_smul' t a := by ext i j; simp; ring

theorem fiber_kernel (v : OneForm) (k : Axis) (nz : v k ≠ 0) :
    LinearMap.ker (curl v) = Submodule.span ℂ {v} := by
  ext a
  rw [Submodule.mem_span_singleton]
  constructor
  · intro ha
    have z : curl v a = 0 := ha
    refine ⟨a k / v k,?_⟩
    ext j
    have h := congrFun (congrFun z k) j
    change v k*a j-v j*a k=0 at h
    change (a k/v k)*v j=a j
    field_simp [nz]
    linear_combination -h
  · rintro ⟨t,rfl⟩
    change curl v (t • v) = 0
    ext i j
    change v i*(t*v j)-v j*(t*v i)=0
    ring

theorem fiber_rank (v : OneForm) (k : Axis) (nz : v k ≠ 0) :
    Module.finrank ℂ (LinearMap.range (curl v)) = 3 := by
  have nv : v ≠ 0 := by intro e; exact nz (congrFun e k)
  have eqn := (curl v).finrank_range_add_finrank_ker
  rw [fiber_kernel v k nz,finrank_span_singleton nv] at eqn
  have dim : Module.finrank ℂ OneForm = 4 := by simp [OneForm,Axis]
  omega

/-- The normalized six momentum-space diagonals add up to the
fiber rank. d_i is the squared modulus of the i-th forward symbol. -/
theorem six_diagonals (a b c d : ℝ) (h : a+b+c+d ≠ 0) :
    ((a+b)+(a+c)+(a+d)+(b+c)+(b+d)+(c+d))/(a+b+c+d)=3 := by
  field_simp
  ring

end
end YangMillsCurlSymbol
