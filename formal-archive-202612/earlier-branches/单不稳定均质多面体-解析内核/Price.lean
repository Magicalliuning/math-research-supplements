import Radius
namespace Lens
open Remainder Mesh
def eighth (s : B) := div (mul s s) 8
def fix (s : B) (j : J) (m n : ℕ) (mass : B) : ℤ :=
  let a := m*m
  let b := n*n
  let e := mul mass (plus (div (mul s (num (m*a+n*b:ℕ))) 3)
    (mul (eighth s) (num (a*a+b*b+a*b:ℕ))))
  upper (plus j.v (mul (eighth s) (plus (plus (pos (neg j.xx)) (pos (neg j.yy))) e)))

noncomputable section
def target (F : Plane) (x y r L m n : ℝ) :=
  F x y + r^2/8*(max 0 (-dx (dx F) x y)+max 0 (-dy (dy F) x y)+
    L*(r*(m^3+n^3)/3+r^2/8*(m^4+n^4+m^2*n^2)))

variable {u v : Axis} {F : Plane} {s w : B} {j : J} {m n : ℕ} {x y r L : ℝ}

theorem corrected (a : Valid F j x y L m n) (h : Has s r) (d : Has w L) :
    (Q:ℝ)*target F x y r L m n ≤ (fix s j m n w:ℝ) := by
  have e := (h.mul h).div (by decide : 0 < 8)
  have f := d.mul (((h.mul (nat (m*(m*m)+n*(n*n)))).div (by decide : 0<3)).add
    (e.mul (nat ((m*m)*(m*m)+(n*n)*(n*n)+(m*m)*(n*n)))))
  have z := (a.v.add (e.mul ((a.XX.neg.pos.add a.YY.neg.pos).add f))).upper
  unfold target
  apply le_of_eq_of_le _ z
  push_cast
  ring

theorem stretch_max {h r x : ℝ} (hh : |h| ≤ r) :
    max 0 (-((Q:ℝ)*h*h*x)) ≤ (Q:ℝ)*r^2*max 0 (-x) := by
  have h' : h^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  apply max_le
  · exact mul_nonneg (mul_nonneg qp.le (sq_nonneg _)) (le_max_left _ _)
  · calc
      _ = (Q:ℝ)*h^2*(-x) := by ring
      _ ≤ (Q:ℝ)*h^2*max 0 (-x) := mul_le_mul_of_nonneg_left
        (le_max_right _ _) (mul_nonneg qp.le (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' qp.le) (le_max_left _ _)

theorem price (a : Valid F j (u.atP x) (v.atP y) L m n)
    (h : Has s r) (d : Has w L) (hu : |u.h| ≤ r) (hv : |v.h| ≤ r) :
    adjust (view Q u v F) (dx (dx (view Q u v F))) (dy (dy (view Q u v F)))
      (Q*L*(r*m)^3) (Q*L*(r*n)^3) (Q*L*(r*m)^4) (Q*L*(r*n)^4)
      (Q*L*(r*m)^2*(r*n)^2) x y ≤ (fix s j m n w:ℝ) := by
  rw [viewXX a.reg,viewYY a.reg]
  apply le_trans _ (corrected a h d)
  unfold target adjust view
  linarith only [stretch_max (x:=dx (dx F) (u.atP x) (v.atP y)) hu,
    stretch_max (x:=dy (dy F) (u.atP x) (v.atP y)) hv]

def ticket {js : Bool → Bool → J}
    (a : ∀ i k, Valid F (js i k) (u.atP (bit i)) (v.atP (bit k)) L m n)
    (h : Has s r) (d : Has w L) (hu : |u.h| ≤ r) (hv : |v.h| ≤ r) (x y : ℝ) :
    Ticket x y ((Q:ℝ)*F (u.atP x) (v.atP y)) (fun i k => fix s (js i k) m n w) := by
  have z := (a false false).reg.view (show |(Q:ℝ)| ≤ Q by rw [abs_of_pos qp]) hu hv
  exact ⟨_,_,_,_,_,_,_,_,z.bi,rfl,fun i k => price (a i k) h d hu hv⟩

end
end Lens
