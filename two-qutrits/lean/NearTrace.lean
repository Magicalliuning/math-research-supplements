import NearTwist
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

def basis (i : I3) : Col := Pi.single i 1
def realVec (a : Shape) : Col := fun i => a i
def shift (a : Shape) (x : Col) : Col := x - (star (realVec a) ⬝ᵥ x) • realVec a

theorem cost_nn {a : Shape} {H : Op} (h : Restricted a H) (i j : I3) : 0 ≤ cost H i j := by
  by_cases e : i=j
  · simp [cost,e]
  rw [cost,if_neg e]
  have hn : align a (basis i) (basis j)=0 := by
    simp [basis,align,Pi.single_apply,mul_ite,Ne.symm e]
  have hv : tensorCol (basis i) (basis j)=Pi.single (i,j) 1 := by
    funext ⟨k,l⟩
    simp [basis,tensorCol,Pi.single_apply,ite_and,mul_ite]
    split_ifs <;> rfl
  have hz := h _ _ hn
  rw [prod,hv] at hz
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,apply_ite star,mul_ite,ite_mul] using hz

theorem split_tr (H : Op) :
    H.trace.re=(diagC H).trace.re+∑ i, ∑ j, cost H i j := by
  have e (i j : I3) : (H (i,j) (i,j)).re =
      (if i=j then (H (i,i) (i,i)).re else 0)+cost H i j := by
    by_cases hi : i=j <;> simp [cost,hi]
  simp only [Matrix.trace,diag_apply,diagC,of_apply,Fintype.sum_prod_type,Complex.re_sum]
  trans ∑ i, ∑ j, ((if i=j then (H (i,i) (i,i)).re else 0)+cost H i j)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
  · simp [Finset.sum_add_distrib]

theorem herm_diagC {H : Op} (hh : H.IsHermitian) : (diagC H).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => hh.apply (i,i) (j,j)
theorem kills {H : Op} {a : Shape} (hk : H *ᵥ diagv a=0) :
    diagC H *ᵥ realVec a=0 := by
  funext i
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,diagv,diagC,mul_ite,realVec]
    using congrFun hk (i,i)
theorem unit_realVec {a : Shape} (ha : ShapeOK a) :
    star (realVec a) ⬝ᵥ realVec a=1 := by
  have e := congrArg (fun x : ℝ => (x:ℂ)) ha.norm
  simpa [dotProduct,realVec,sq] using e

theorem align_shift {a : Shape} (ha : ShapeOK a) (x : Col) :
    align a 1 (shift a x)=0 := by
  have e : align a 1 (shift a x)=star (realVec a) ⬝ᵥ shift a x := by
    simp [align,realVec,dotProduct]
  rw [e,shift,dotProduct_sub,dotProduct_smul,unit_realVec ha,smul_eq_mul,mul_one,sub_self]

theorem q_shift {C : Mat} {a : Shape} (hh : C.IsHermitian) (hk : C *ᵥ realVec a=0)
    (x : Col) : qform C (shift a x)=qform C x := by
  have he : star (realVec a) ⬝ᵥ C *ᵥ x=0 := by
    change br (realVec a) (C *ᵥ x)=0
    rw [← br_back,hh.eq,hk,br,star_zero,zero_dotProduct]
  rw [qform,qform,shift,Matrix.mulVec_sub,Matrix.mulVec_smul,hk,smul_zero,sub_zero,
    star_sub,star_smul,sub_dotProduct,smul_dotProduct,he,smul_zero,sub_zero]

theorem q_basis (C : Mat) (i : I3) : qform C (basis i)=(C i i).re := by
  simp [qform,basis,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,ite_mul,apply_ite star]
theorem sum_q {H : Op} {a : Shape} (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) :
    (∑ i, qform (diagC H) (shift a (basis i)))=(diagC H).trace.re := by
  simp only [q_shift (herm_diagC hh) (kills hk),q_basis,Matrix.trace,diag_apply,Complex.re_sum]

theorem sum_shift {a : Shape} (ha : ShapeOK a) (j : I3) :
    (∑ i, ‖shift a (basis i) j‖^2)=1-a j^2 := by
  have f (i : I3) : ‖shift a (basis i) j‖^2 =
      (if i=j then 1-2*a j^2 else 0)+a i^2*a j^2 := by
    have he : star (realVec a) ⬝ᵥ basis i = (a i:ℂ) := by
      simp [dotProduct,basis,realVec,Pi.single_apply,mul_ite]
    rw [shift,he,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i=j
    · subst i
      have e : basis j j-(a j:ℂ)*realVec a j=((1-a j^2:ℝ):ℂ) := by
        simp [basis,realVec,pow_two]
      rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,if_pos rfl]
      ring
    · have e : basis i j-(a i:ℂ)*realVec a j=((-a i*a j:ℝ):ℂ) := by
        simp [basis,realVec,Ne.symm hi]
      rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,if_neg hi]
      ring
  simp only [f,Finset.sum_add_distrib,← Finset.sum_mul,ha.norm]
  simp
  ring

theorem first_bound {a : Shape} {H : Op} (ha : ShapeOK a) (hh : H.IsHermitian)
    (hk : H *ᵥ diagv a=0) (hr : Restricted a H) :
    (∑ i, ∑ j, cost H i j * a j^2) ≤ H.trace.re := by
  have h := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => hr.averaged (align_shift ha (basis i)))
  simp only [diagSum,one_mul,Pi.one_apply,norm_one,one_pow,mul_one,Finset.sum_add_distrib,
    sum_q hh hk] at h
  have hx :
      (∑ k, ∑ i, ∑ j, cost H i j * ‖shift a (basis k) j‖^2) =
      (∑ i, ∑ j, cost H i j) - ∑ i, ∑ j, cost H i j * a j^2 := by
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum,sum_shift ha,mul_sub,mul_one]
  rw [hx] at h
  rw [split_tr]
  linarith only [h]

theorem second_bound {a : Shape} {H : Op} (ha : ShapeOK a) (hh : H.IsHermitian)
    (hk : H *ᵥ diagv a=0) (hr : Restricted a H) :
    (∑ i, ∑ j, cost H i j * a i^2) ≤ H.trace.re := by
  have h := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => hr.averaged ((align_flip _ _ _).trans (align_shift ha (basis i))))
  simp only [diagSum,mul_one,Pi.one_apply,norm_one,one_pow,Finset.sum_add_distrib,
    sum_q hh hk] at h
  have hx :
      (∑ k, ∑ i, ∑ j, cost H i j * ‖shift a (basis k) i‖^2) =
      (∑ i, ∑ j, cost H i j) - ∑ i, ∑ j, cost H i j * a i^2 := by
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum,sum_shift ha,mul_sub,mul_one]
  rw [hx] at h
  rw [split_tr]
  linarith only [h]

end
end Wave.Near
#print axioms Wave.Near.cost_nn
#print axioms Wave.Near.sum_shift
#print axioms Wave.Near.first_bound
#print axioms Wave.Near.second_bound

