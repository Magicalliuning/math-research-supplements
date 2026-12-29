import CoreField
import PairMean
import Homogeneous
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def lyR (p : LinearDuo) (a : Shape) : Shape :=
  fun i => ∑ j, a j*(p.m j i:ℝ)
theorem ly_cast (p : LinearDuo) (b : Z3) : lift3 (ly p b) = lyR p (lift3 b) := by
  funext i
  simp only [lift3,ly,dotZ,lyR,Int.cast_add,Int.cast_mul,Fin.sum_univ_three]
theorem ly_hom (p : LinearDuo) (i : I3) : Hom 1 (fun a => lyR p a i) :=
  Hom.sum Finset.univ (g:=fun j a => a j * (p.m j i:ℝ)) fun j _ => (Hom.coord j).right _
theorem ly_perp {p : LinearDuo} (h : orthoZ p) (a : Shape) :
    axis a (lift3 p.x) (lyR p a) = 0 := by
  rw [orthoZ,decide_eq_true_eq] at h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have e0 : (p.x 0:ℝ)*p.m 0 0=0 := by exact_mod_cast h0
  have e1 : (p.x 1:ℝ)*p.m 1 1=0 := by exact_mod_cast h1
  have e2 : (p.x 2:ℝ)*p.m 2 2=0 := by exact_mod_cast h2
  have off (i j : I3) (m : offZ p i j=0) :
      (p.x i:ℝ)*p.m j i+(p.x j:ℝ)*p.m i j=0 := by unfold offZ at m; exact_mod_cast m
  simp only [axis,lift3,lyR,Fin.sum_univ_three]
  linear_combination a 0^2*e0 + a 1^2*e1 + a 2^2*e2 + a 0*a 1*off 0 1 h3 +
    a 0*a 2*off 0 2 h4 + a 1*a 2*off 1 2 h5

def uni (i : I3) := lift3 (unitZ i)
theorem basis_perp {i j : I3} (h : i≠j) (a : Shape) :
    axis a (uni i) (uni j) = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  by_cases e : i=t
  · subst t; simp [uni,lift3,unitZ,Ne.symm h]
  · simp [uni,lift3,unitZ,e]

theorem itemP_hom {n : ℕ} (x : Shape) (y : Shape → Shape) (u : Angle) (i j : Idx)
    (hy : ∀ l, Hom n (fun a => y a l)) : Hom (n+n) (fun a => itemP x (y a) u i j) :=
  ((Hom.scale (x i.1) (hy i.2)).mul (Hom.scale (x j.1) (hy j.2))).right _

theorem mixed_hom {m n : ℕ} (X Q : Op) (x z : Shape) (y r : Shape → Shape) (u : Angle)
    (hy : ∀ i, Hom n (fun a => y a i)) (hr : ∀ i, Hom m (fun a => r a i)) :
    Hom ((n+n)+(m+m)) (fun a => mixedP X Q x (y a) z (r a) u) := by
  unfold mixedP
  refine Hom.sum _ fun i _ => ?_
  refine Hom.sum _ fun j _ => ?_
  refine Hom.sum _ fun k _ => ?_
  refine Hom.sum _ fun l _ => ?_
  exact ((itemP_hom x y bare i j hy).mul (itemP_hom z r u k l hr)).right _

end
end Wave.SOS

#print axioms Wave.SOS.ly_perp
#print axioms Wave.SOS.mixed_hom
