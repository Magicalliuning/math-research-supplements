import PairVal
import Twirl
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem pair_dist (X : Op) (x y z r : Shape) (u : Angle) :
    formP X x y bare * formP X z r u =
    ∑ i, ∑ j, ∑ k, ∑ l,
      ((itemP x y bare i j * itemP z r u k l:ℝ):ℂ) * (X i j * X k l) := by
  simp only [formP,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold itemP
  simp only [Complex.ofReal_mul]
  ring

theorem mixed_eq (X Q : Op) (x y z r : Shape) (u : Angle) :
    (tw (fun w => formP (rotate w X) x y bare * formP (rotate w X) z r u)).re =
      mixedP X Q x y z r u := by
  simp only [pair_dist,tw_sum,tw_mul,Complex.re_sum,mixedP]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,tw_re X Q]
theorem mixed_pos {X : Op} (Q : Op) {a x y z r : Shape} (h : X.IsHermitian)
    (hp : onPlane X a) (hx : axis a x y=0) (hz : axis a z r=0) (u : Angle) :
    0 ≤ mixedP X Q x y z r u := by
  rw [← mixed_eq]
  apply tw_nn
  intro w hw
  rw [Complex.mul_re,formP_real (rot_h h _),zero_mul,sub_zero]
  exact mul_nonneg (formP_pos (rot_plane hp hw) hx _) (formP_pos (rot_plane hp hw) hz _)

theorem unpruned (x y z r : Triple) (u : Angle) :
    pairF x y z r u = tsumF entire (printPair x y z r u) := by
  unfold pairF active tsumF
  generalize entire=l
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : admissible p
    · simp [h,ih]
    have h0 : printPair x y z r u p = [] := by
      unfold admissible at h
      simp only [decide_eq_true_eq] at h
      simp [printPair,mono,h]
    simp [h,h0,ih]

theorem sum_pairs {R : Type} [AddCommMonoid R] (f : Idx × Idx → R) :
    (pairs9.map f).sum = ∑ i, ∑ j, f (i,j) := by
  simp only [pairs9,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def,sum9]

theorem sum_entire {R : Type} [AddCommMonoid R] (f : BinPair → R) :
    (entire.map f).sum = ∑ i, ∑ j, ∑ k, ∑ l, f ((i,j),(k,l)) := by
  simp only [entire,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def,sum_pairs]

theorem pairF_cast (X Q : Op) (x y z r : Z3) (u : Angle) :
    valF X Q (pairF x y z r u) = mixedP X Q (lift3 x) (lift3 y) (lift3 z) (lift3 r) u := by
  rw [unpruned,val_tsum,sum_entire]
  simp only [printPair,val_mono,Int.cast_mul,mixedP,itemP_cast]

end
end Wave.SOS

#print axioms Wave.SOS.mixed_pos
#print axioms Wave.SOS.pairF_cast
