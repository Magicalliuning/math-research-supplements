import NearPolar
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

def leg (z : Vec) (x : Col) (j : I3) := ∑ i, x i * star (z (i,j))

theorem read_point (z : Vec) (a : Shape) (x : Col) (j : I3) :
    star z ⬝ᵥ point a x (basis j)=
    (a 0:ℂ)*x 0*leg z x j - (a j:ℂ)*x j*leg z x 0 := by
  have hb : align a x (basis j)=(a j:ℂ)*x j := by simp [align,basis,Pi.single_apply,mul_ite]
  simp only [point,remove,hb]
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,tensorCol,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,basis,Pi.single_apply,mul_sub,mul_ite,mul_zero,
    mul_one,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,leg,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem leg_one (z : Vec) (i j : I3) : leg z (basis i) j=star (z (i,j)) := by
  simp [leg,basis,Pi.single_apply,ite_mul]
theorem leg_two (z : Vec) (i k j : I3) :
    leg z (basis i+basis k) j=star (z (i,j))+star (z (k,j)) := by
  simp [leg,basis,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib]

theorem no_linear {a : Shape} {z : Vec} (ha : ShapeOK a) (h0 : a 0≠0) (h1 : a 1≠0)
    (hd : star z ⬝ᵥ diagv a=0)
    (ht : ∀ x y : Col, star z ⬝ᵥ point a x y=0) : z=0 := by
  have hA : (a 0:ℂ)≠0 := by exact_mod_cast h0
  have hB : (a 1:ℂ)≠0 := by exact_mod_cast h1
  have f (i j : I3) := ht (basis i) (basis j)
  have g (i k j : I3) := ht (basis i+basis k) (basis j)
  simp only [read_point,leg_one] at f
  simp only [read_point,leg_two] at g
  have e1 := f 1 1
  have e2 := g 1 2 1
  norm_num [basis,Pi.single_apply,indices,hB] at e1
  norm_num [basis,Pi.single_apply,indices,hB,e1] at e2
  have e01 := f 0 1
  have e02 := f 0 2
  norm_num [basis,Pi.single_apply,indices,hA] at e01 e02
  have e (i j : I3) : (a 0:ℂ)*star (z (i,j))=
      if i=j then (a i:ℂ)*star (z (0,0)) else 0 := by
    have h := g 0 i j
    rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
      norm_num [basis,Pi.single_apply,indices,e1,e2,e01,e02,h0] at h ⊢ <;>
      first | assumption | linear_combination h
  have ht0 : star (z (0,0))=0 := by
    have m : (∑ i, (a i:ℂ)^2)=1 := by exact_mod_cast ha.norm
    have u : (a 0:ℂ)*(star z ⬝ᵥ diagv a) =
        (∑ i, (a i:ℂ)^2)*star (z (0,0)) := by
      simp only [diagv,dotProduct,Fintype.sum_prod_type,Pi.star_apply,mul_ite,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← mul_assoc,e,if_pos rfl]; ring
    rw [hd,mul_zero,m,one_mul] at u
    exact u.symm
  funext ⟨i,j⟩
  have h := e i j
  simp [ht0,hA] at h
  exact h

theorem strict_trace {a : Shape} {H : Op} (ha : ShapeOK a) (h0 : a 0≠0) (h1 : a 1≠0)
    (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0) (ht : Tests a H) (hn : H≠0) :
    0 < H.trace.re := by
  by_contra! hu
  have hc := cross_zero ha h0 h1 hh hk (ht.restricted h0 h1) hu
  have annihilator (x : Vec) (h : ∀ u w, star x ⬝ᵥ H *ᵥ point a u w=0) :
      H *ᵥ x=0 := by
    apply no_linear ha h0 h1
    · change br (H *ᵥ x) (diagv a)=0
      rw [br_move,hh.eq,hk,br,dotProduct_zero]
    · intro u w
      change br (H *ᵥ x) (point a u w)=0
      rw [br_move,hh.eq]; exact h u w
  have hz (u w) : H *ᵥ point a u w=0 := annihilator _ (hc u w)
  apply hn
  ext i j
  have e := annihilator (Pi.single j 1) (fun u w => by rw [hz,dotProduct_zero])
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using congrFun e i

end
end Wave.Near
#print axioms Wave.Near.no_linear
#print axioms Wave.Near.strict_trace

