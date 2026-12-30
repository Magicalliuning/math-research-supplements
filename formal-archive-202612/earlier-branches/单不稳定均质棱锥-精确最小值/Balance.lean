import CornerData
import Barycentre
namespace Attain
open Shadow Chord Ambient
noncomputable section

open Pyramid (Point)
variable {p : Model} {g : Point} {d : ℤ} {r : ℕ}

theorem rowSum (n : ℕ) (f : ℕ → ℤ) :
    ((((List.range n).map f).sum : ℤ):ℝ) = ∑ i ∈ Finset.range n, (f i:ℝ) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [List.range_succ,List.map_append,List.sum_append,Int.cast_add,h,Finset.sum_range_succ]
    simp

theorem massEq (p : Model) :
    (Pyramid.mass p:ℝ) = area (rim p) (size p) Lens.O := by
  unfold Pyramid.mass Pyramid.rim area
  rw [rowSum]
  exact Finset.sum_congr rfl fun _ hi => (wedge (Finset.mem_range.mp hi)).symm

theorem inputAreaEq (h : Data p g d r) :
    2*inputArea (rim p) (size p) = (Pyramid.mass p:ℝ) := by
  rw [massEq,areaShift (poly h).last Lens.O Chord.a]
  exact (poly h).volume

theorem inputMomentEq (h : Data p g d r) (f : Point → ℤ)
    (F : Form) (s : ℝ) (e₀ : F.eval Lens.O = 0)
    (e : ∀ i < size p, F.eval (atBase p i) = s*(f (point p i):ℝ)) (e₁ : ℝ) :
    6*inputMoment (rim p) (size p) F + (Pyramid.mass p:ℝ)*e₁ =
      s*(Pyramid.fourMoment p f:ℝ) + (Pyramid.mass p:ℝ)*(e₁-s*(f p.top:ℝ)) := by
  rw [(poly h).moments,massShift (poly h).last Chord.a Lens.O F, massEq]
  unfold Chord.mass area Pyramid.fourMoment Pyramid.rim
  rw [rowSum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l : i<size p := Finset.mem_range.mp hi
  rw [wedge l,e₀,atVert l,atNext l,e i l,e _ (validNext l)]
  push_cast
  ring

theorem positive (h : Data p g d r) : 0 < d ∧ 0 < (Pyramid.mass p:ℝ) ∧
    ∀ f ∈ [Pyramid.x,Pyramid.y,Pyramid.z],
      4 * (Pyramid.mass p:ℝ) * (f g:ℝ) = (d:ℝ) * (Pyramid.fourMoment p f:ℝ) := by
  have a := h.centroid
  simp only [Pyramid.clears,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  refine ⟨a.1.1,by exact_mod_cast a.1.2,?_⟩
  intro f hf
  exact_mod_cast a.2 f hf

theorem actualVolume (h : Data p g d r) :
    0 < MeasureTheory.volume.real (pyramid (rim p) (size p) (tip p)) := by
  rw [euclideanMass _ _ _ (facets h).2.1,(poly h).volume3]
  have a : 0 < inputArea (rim p) (size p) := by linarith only [inputAreaEq h,(positive h).2.1]
  exact div_pos (mul_pos (facets h).2.1 a) (by norm_num)

end
end Attain
