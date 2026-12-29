import CorePolar
import PowerBasis
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def polWeight (x : Shape) (f : Coeff) := (f.2:ℝ)*power f.1 x
def diffTerm (e : Powers) (i : I3) (v : Shape) := (timesIndex e i:ℝ)*power (lowerIndex e i) v
theorem slope_val (e : Powers) (i : I3) (v : Z3) :
    (slope e i v:ℝ) = diffTerm e i (lift3 v) := by
  change ((((timesIndex e i:ℕ):ℤ) * ipow v (lowerIndex e i) : ℤ):ℝ) = _
  simp only [Int.cast_mul,Int.cast_natCast,powerZ,diffTerm]
@[local simp] theorem two_nz : (2:T3) ≠ 0 := by decide
@[local simp] theorem two_no : (2:T3) ≠ 1 := by decide

set_option maxHeartbeats 8000000 in
theorem axis_expansion {n : ℕ} (hn : small n) (i : I3) (x v : Shape) :
    LS (chooseN (n+1)) (fun f => polWeight x f * diffTerm f.1 i v) =
      ((n:ℝ)+1)*x i * ipR x v^n := by
  have hi : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ j : I3, j=0 ∨ j=1 ∨ j=2) i
  rcases hn with rfl|rfl
  · rcases hi with rfl|rfl|rfl <;>
      norm_num [LS,chooseN,choose3,ipR,Fin.sum_univ_three,polWeight,power,diffTerm,
        lowerIndex,timesIndex,three] <;> ring
  · rcases hi with rfl|rfl|rfl <;>
      norm_num [LS,chooseN,choose5,ipR,Fin.sum_univ_three,polWeight,power,diffTerm,
        lowerIndex,timesIndex,three] <;> ring

def sumTriangle (a b c : Z3) (x : Shape) :=
    (x 0) • lift3 a + (x 1) • lift3 b + (x 2) • lift3 c
theorem dots_val (a b c p : Z3) (x : Shape) :
    ipR x (lift3 (dots a b c p)) = ipR (sumTriangle a b c x) (lift3 p) := by
  have e (u : Z3) : (dotZ u p:ℝ)=ipR (lift3 u) (lift3 p) := cast_dot _ _
  rw [show ipR x (lift3 (dots a b c p)) =
        x 0*(dotZ a p:ℝ)+x 1*(dotZ b p:ℝ)+x 2*(dotZ c p:ℝ) by
       simp [ipR,lift3,dots,three,Fin.sum_univ_three]]
  simp only [e,ipR,sumTriangle,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pol_pos {n : ℕ} (hn : small n) {x : Shape} (hx : ∀ i, 0 ≤ x i)
    {f : Coeff} (hf : f ∈ chooseN (n+1)) : 0 ≤ polWeight x f := by
  have h : ∀ g ∈ chooseN (n+1), (0:ℤ) ≤ g.2 := by
    rcases hn with rfl|rfl <;> decide +kernel
  exact mul_nonneg (by exact_mod_cast h f hf) (mul_nonneg (mul_nonneg
    (pow_nonneg (hx 0) _) (pow_nonneg (hx 1) _)) (pow_nonneg (hx 2) _))

end
end Wave.SOS

#print axioms Wave.SOS.axis_expansion
#print axioms Wave.SOS.pol_pos
