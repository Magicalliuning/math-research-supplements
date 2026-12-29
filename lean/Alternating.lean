import Cancel
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev Alt3 := Idx → Idx → Idx → ℂ
structure Skew (T : Alt3) : Prop where
  flip : ∀ a b c, T b a c = - T a b c
  cy : ∀ a b c, T b c a = T a b c

def swapT (T : Alt3) : Alt3 := fun i j k => T i.swap j.swap k.swap
theorem Skew.swap {T : Alt3} (h : Skew T) : Skew (swapT T) :=
  ⟨fun _ _ _ => h.flip _ _ _, fun _ _ _ => h.cy _ _ _⟩
theorem Skew.rev {T : Alt3} (h : Skew T) (a b c : Idx) :
    T c b a = - T a b c := by rw [h.flip b c a,h.cy]
theorem Skew.tail {T : Alt3} (h : Skew T) (a b c : Idx) :
    T a c b = - T a b c := by rw [h.cy b a c,h.flip a b c]
theorem Skew.self {T : Alt3} (h : Skew T) (a b : Idx) :
    T a b b = 0 := by
  have e := h.tail a b b
  linear_combination e / 2

def up : I3 → I3 := ![1,2,0]
def dn : I3 → I3 := ![2,0,1]
theorem three_choices : ∀ i : I3, i=0 ∨ i=1 ∨ i=2 := by decide
theorem eps_rule : ∀ i j k : I3, eps i j k = if i=j ∨ i=k ∨ j=k then 0
    else if j = up i then 1 else -1 := by decide +kernel
theorem u0 : up 0 = 1 := rfl
theorem u1 : up 1 = 2 := rfl
theorem u2 : up 2 = 0 := rfl
theorem d0 : dn 0 = 2 := rfl
theorem d1 : dn 1 = 0 := rfl
theorem d2 : dn 2 = 1 := rfl
def sliceT (T : Alt3) : DField := fun i j k => Matrix.of fun a d =>
  T (i,a) (j,up d) (k,dn d) - T (i,a) (j,dn d) (k,up d)
def columnT (T : Alt3) : XField := fun i p =>
  ((3:ℂ)⁻¹) • (sliceT T (up p) (dn p) i - sliceT T (dn p) (up p) i)

theorem slice_sym {T : Alt3} (h : Skew T) (i j k : I3) :
    sliceT T i k j = sliceT T i j k := by
  ext a d
  simp only [sliceT,of_apply]
  rw [h.tail _ (j,dn d) (k,up d),h.tail _ (j,up d) (k,dn d)]
  ring
theorem symmetrize {T : Alt3} (h : Skew T) (i j k : I3) :
    sliceT T i j k + sliceT T j i k + sliceT T k i j =
      (sliceT T i j k).trace • (1:Mat) := by
  ext a d
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.trace,diag_apply,Fin.sum_univ_three,
    Matrix.one_apply,sliceT,of_apply,smul_eq_mul]
  rw [h.flip (i,up d) (j,a),h.flip (i,dn d) (j,a),
      ← h.cy (k,a) (i,up d) (j,dn d),← h.cy (k,a) (i,dn d) (j,up d)]
  rcases three_choices a with rfl|rfl|rfl <;> rcases three_choices d with rfl|rfl|rfl <;>
    norm_num [u0,u1,u2,d0,d1,d2,indices] <;> ring

theorem trace_sym {T : Alt3} (h : Skew T) (i j k : I3) :
    (sliceT T j i k).trace = (sliceT T i j k).trace := by
  have h1 := symmetrize h i j k
  have h2 := symmetrize h j i k
  rw [slice_sym h k i j,add_comm (sliceT T j i k),h1] at h2
  have e := congrFun (congrFun h2 0) 0
  simpa using e.symm

theorem column_trace {T : Alt3} (h : Skew T) (i j : I3) :
    (columnT T i j).trace = 0 := by
  rw [columnT,trace_smul,trace_sub,trace_sym h,sub_self,smul_zero]
theorem column_sum {T : Alt3} (h : Skew T) :
    columnT T 0 0 + columnT T 1 1 + columnT T 2 2 = 0 := by
  simp only [columnT,u0,u1,u2,d0,d1,d2]
  rw [slice_sym h 1 0 2,slice_sym h 2 0 1,slice_sym h 0 1 2]
  module
theorem column_swap {T : Alt3} (h : Skew T) :
    reversed (columnT T) (columnT (swapT T)) := by
  intro i j a b
  simp only [columnT,sliceT,swapT,of_apply,Matrix.smul_apply,Matrix.sub_apply,Prod.swap_prod_mk,
    smul_eq_mul]
  rw [h.rev _ _ (i,up b),h.rev _ _ (i,up b),h.rev _ _ (i,dn b),h.rev _ _ (i,dn b)]
  ring

theorem epsilon_contract (T : Alt3) (i j k : I3) :
    sum3 (fun p => eps p i j • columnT T k p) =
      (3:ℂ)⁻¹ • (sliceT T i j k - sliceT T j i k) := by
  rcases three_choices i with rfl|rfl|rfl <;> rcases three_choices j with rfl|rfl|rfl <;>
    norm_num [sum3,eps_rule,columnT,u0,u1,u2,d0,d1,d2,indices] <;> module
theorem slice_recover {T : Alt3} (h : Skew T) (i j k : I3) :
    (2:ℤ) • (((sliceT T i j k).trace / 6) • (1:Mat)) +
      sum3 (fun r => eps r i j • columnT T k r + eps r i k • columnT T j r) =
      sliceT T i j k := by
  have e : ∀ u v : I3 → Mat, sum3 (fun r => u r + v r) = sum3 u + sum3 v := by
    intro u v
    simp only [sum3]
    abel
  rw [e (fun r => eps r i j • columnT T k r) (fun r => eps r i k • columnT T j r),
    epsilon_contract,epsilon_contract,slice_sym h i j k]
  rw [div_eq_mul_inv,mul_comm _ ((6:ℂ)⁻¹),mul_smul,← symmetrize h]
  rw [← Int.cast_smul_eq_zsmul ℂ]
  norm_num
  module
end
end Wave.Cube
#print axioms Wave.Cube.slice_recover
#print axioms Wave.Cube.column_swap
