import Balance
namespace Attain
open Shadow Chord Ambient
noncomputable section

open Pyramid (Point)
variable {p : Model} {g : Point} {d : ℤ} {r : ℕ}

theorem ratio (h : Data p g d r) (f : Point → ℤ) (hf : f ∈ [Pyramid.x,Pyramid.y,Pyramid.z])
    (F : Form) (s α : ℝ) (e₀ : F.eval Lens.O = 0)
    (e : ∀ i < size p, F.eval (atBase p i) = s*(f (point p i):ℝ))
    (e₁ : F.eval (tip p).p + α*(tip p).z = s*(f p.top:ℝ)) :
    total (rim p) (size p) (tip p) F α / vol (rim p) (size p) (tip p) =
      s * (f g:ℝ) / d := by
  have pos := actualVolume h
  rw [euclideanMass _ _ _ (facets h).2.1] at pos
  have hd : (0:ℝ) < d := by exact_mod_cast (positive h).1
  apply (div_eq_div_iff pos.ne' hd.ne').mpr
  have m := inputMomentEq h f F s e₀ e (s*(f p.top:ℝ))
  rw [sub_self,mul_zero,add_zero] at m
  have a := inputAreaEq h
  have a' : inputArea (rim p) (size p) = (Pyramid.mass p:ℝ)/2 := by linarith only [a]
  rw [(poly h).moment3,(poly h).volume3,e₁,a']
  have b := (positive h).2.2 f hf
  linear_combination (tip p).z * (d:ℝ) / 24 * m - (tip p).z * s / 24 * b

theorem centreEq (h : Data p g d r) :
    unpack (centre3 (pyramid (rim p) (size p) (tip p))) = centre g d := by
  have ex := ratio h Pyramid.x (by simp) ⟨1,0,0⟩ 1 0
    (by simp [Form.eval,Lens.O]) (by intros;simp [Form.eval,atBase,toV])
    (by simp [Form.eval,tip,toV])
  have ey := ratio h Pyramid.y (by simp) ⟨0,1,0⟩ (-1) 0
    (by simp [Form.eval,Lens.O]) (by intros;simp [Form.eval,atBase,toV])
    (by simp [Form.eval,tip,toV])
  have ez := ratio h Pyramid.z (by simp) ⟨0,0,0⟩ 1 1
    (by simp [Form.eval,Lens.O]) (by
      intro i hi
      simp [Form.eval,point,Pyramid.v,show i ≠ Pyramid.n p from hi.ne,Pyramid.z])
    (by simp [Form.eval,tip,toV])
  rw [centreMeasured _ _ _ (facets h).2.1]
  simp only [measured,ex,ey,ez,centre,one_mul,neg_one_mul]

end
end Attain
