import ManyCertified

noncomputable section
namespace V13.Gram
open V13.Partition

def ratio (R x : E) : ℝ := inner ℝ R x / ‖R‖^2

def axial (R : E) : E →ₗ[ℝ] E where
  toFun x := ratio R x • R
  map_add' := by intros;rw [ratio,inner_add_right,add_div,add_smul];rfl
  map_smul' := by
    intro a x
    simp only [ratio,real_inner_smul_right,mul_div_assoc,smul_smul,RingHom.id_apply]

def transverse (R : E) := (LinearMap.id : E →ₗ[ℝ] E) - axial R

theorem onRoot (R : E) (nz : R ≠ 0) : axial R R = R := by
  change ratio R R • R = R
  rw [ratio,real_inner_self_eq_norm_sq,div_self (sq_pos_of_pos (norm_pos_iff.mpr nz)).ne',
    one_smul]

theorem offRoot (R : E) (nz : R ≠ 0) : transverse R R = 0 := by
  rw [transverse,LinearMap.sub_apply,onRoot R nz,LinearMap.id_apply,sub_self]

theorem offInner (R x : E) (nz : R ≠ 0) : inner ℝ R (transverse R x) = 0 := by
  change inner ℝ R (x - ratio R x • R) = 0
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ratio,
    div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr nz)).ne',sub_self]

theorem splitInner (R x y : E) (nz : R ≠ 0) :
    inner ℝ x y = inner ℝ (axial R x) (axial R y) +
      inner ℝ (transverse R x) (transverse R y) := by
  have sep (a b : E) : inner ℝ (axial R a) (transverse R b) = 0 := by
    change inner ℝ (ratio R a • R) _ = _
    rw [real_inner_smul_left,offInner _ _ nz,mul_zero]
  have decomp (z) : axial R z + transverse R z = z := by
    rw [transverse,LinearMap.sub_apply,LinearMap.id_apply,add_sub_cancel]
  calc
    _ = inner ℝ (axial R x + transverse R x) (axial R y + transverse R y) := by rw [decomp,decomp]
    _ = _ := by
      rw [inner_add_left,inner_add_right,inner_add_right,sep,real_inner_comm (axial R y)
        (transverse R x),sep,zero_add,add_zero]

variable {n : ℕ}

theorem splitForm (R : E) (X : Fin n → E) (nz : R ≠ 0) (M : Mat n) :
    form X M = form (axial R ∘ X) M + form (transverse R ∘ X) M := by
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [splitInner R _ _ nz,mul_add]
  rfl

def trim (M : Mat (n+1)) : Mat n := fun i j => M i.succ j.succ

theorem trimForm (X : Fin (n+1) → E) (zero : X 0 = 0) (M : Mat (n+1)) :
    form X M = form (fun i => X i.succ) (trim M) := by
  rw [form,Fin.sum_univ_succ]
  simp only [zero,inner_zero_left,mul_zero,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_succ]
  simp only [zero,inner_zero_right,mul_zero,zero_add,trim]

theorem pivotNN (X : Fin n → E) {M : Mat n} (sym : symm M)
    (valid : pivots M = true) : 0 ≤ form X M := by
  by_cases nz : ∃ i, X i ≠ 0
  · exact (pivotPositive _ sym valid _ nz).le
  push Not at nz
  simp [form,nz]

structure Slice (n : ℕ) where
  idx : Fin (n+1)
  lo : ℤ
  hi : ℤ

def Slice.test (s : Slice n) : Term (n+1) :=
  ((100:ℤ) • one s.idx - s.lo • one 0,(100:ℤ) • one s.idx - s.hi • one 0)

def Slice.inside (X : Fin (n+1) → E) (s : Slice n) :=
  (s.lo:ℝ) ≤ 100*ratio (X 0) (X s.idx) ∧ 100*ratio (X 0) (X s.idx) ≤ (s.hi:ℝ)

theorem linScale (X : Fin n → E) (a : Row n) (k : ℤ) :
    lin X (k • a) = (k:ℝ) • lin X a := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Finset.smul_sum,smul_smul]

theorem sliceTerm {X : Fin (n+1) → E} (nz : X 0 ≠ 0) (s : Slice n) (ok : s.inside X) :
    signed (axial (X 0) ∘ X) s.test := by
  let u := 100*ratio (X 0) (X s.idx)
  have e (k : ℤ) : lin (axial (X 0) ∘ X) ((100:ℤ) • one s.idx-k • one 0) =
      (u-k) • X 0 := by
    rw [lin_sub,linScale,linScale,lin_one,lin_one,Function.comp_apply,
      Function.comp_apply,onRoot _ nz,Int.cast_ofNat]
    unfold u
    rw [sub_smul,mul_smul]
    rfl
  change inner ℝ (lin _ ((100:ℤ) • one s.idx-s.lo • one 0))
    (lin _ ((100:ℤ) • one s.idx-s.hi • one 0)) ≤ 0
  rw [e,e,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ok.1)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ok.2) (sq_nonneg _))

end V13.Gram
