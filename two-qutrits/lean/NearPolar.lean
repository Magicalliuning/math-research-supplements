import NearZero
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

def point (a : Shape) (x y : Col) := tensorCol x (remove a 0 x y)
def over (a : Shape) (x y z : Col) := tensorCol x (remove a 0 y z)
def spline (p : Fin 4 → Vec) (z : ℂ) : Vec := ∑ j, z^j.val • p j
def path (a : Shape) (x y u w : Col) : Fin 4 → Vec :=
  ![point a x y, over a x x w + over a x u y + over a u x y,
      over a u u y + over a u x w + over a x u w,point a u w]

theorem curve_eq (a : Shape) (x y u w : Col) (z : ℂ) :
    point a (x+z • u) (y+z • w) = spline (path a x y u w) z := by
  have e : align a (x+z • u) (y+z • w) =
      align a x y + z*(align a x w + align a u y) + z^2*align a u w := by
    simp only [align,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  funext i
  norm_num [spline,Fin.sum_univ_succ,path,point,over,tensorCol,remove,e]
  ring

theorem slice3 (p : Fin 4 → Vec) (H : Op) (z : ℂ) :
    star (z^3) * (star (spline p z) ⬝ᵥ H *ᵥ spline p z) =
    ∑ i : Fin 4, ∑ j : Fin 4,
       (z^j.val * star (z^(i.val+3))) * (star (p i) ⬝ᵥ H *ᵥ p j) := by
  have e : star (spline p z) ⬝ᵥ H *ᵥ spline p z =
      ∑ i : Fin 4, ∑ j : Fin 4,
      star (z^i.val) * (z^j.val * (star (p i) ⬝ᵥ H *ᵥ p j)) := by
    rw [spline,star_sum,sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_smul,smul_dotProduct,Matrix.mulVec_sum,dotProduct_sum,
      Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add,star_mul]; ring

/-- Extract the top Laurent coefficient with seven roots of unity. -/
theorem isolate (p : Fin 4 → Vec) (H : Op)
    (hz : ∀ z : ℂ, star (spline p z) ⬝ᵥ H *ᵥ spline p z=0) :
    star (p 0) ⬝ᵥ H *ᵥ p 3=0 := by
  have e : (∑ k ∈ Finset.range 7, star ((phase^k)^3) *
      (star (spline p (phase^k)) ⬝ᵥ H *ᵥ spline p (phase^k)))=0 := by simp [hz]
  have u (i j : Fin 4) :
      (∑ k ∈ Finset.range 7, ((phase^k)^j.val * star ((phase^k)^(i.val+3)))) =
        if i=0 ∧ j=3 then (7:ℂ) else 0 := by
    rw [seven_sum root (by omega) (by omega)]
    have ht : j.val=i.val+3 ↔ i=0 ∧ j=3 := by omega
    simp only [ht]
  simp only [slice3] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_comm (s:=Finset.range 7) (t:=Finset.univ),
    ← Finset.sum_mul,u,ite_and,ite_mul,zero_mul] at e
  simpa using e

theorem cross_zero {a : Shape} {H : Op} (ha : ShapeOK a) (h0 : a 0≠0) (h1 : a 1≠0)
    (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) (hr : Restricted a H) (ht : H.trace.re≤0)
    (x y u w : Col) :
    star (point a x y) ⬝ᵥ H *ᵥ point a u w=0 := by
  apply isolate (path a x y u w) H
  intro z
  rw [← curve_eq]
  exact restricted_zero ha h0 h1 hh hk hr ht (align_remove _ _ _ _)

end
end Wave.Near
#print axioms Wave.Near.curve_eq
#print axioms Wave.Near.isolate
#print axioms Wave.Near.cross_zero

