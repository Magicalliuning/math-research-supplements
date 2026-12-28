import Mathlib
namespace TransferMixture

theorem identity (g m v s : ℝ) :
    2*s*(s+1)-((s^2-3)*g+4*s*m+4*v) =
    s*(s+1)*(2-g)-4*s*(m-g/4)+4*(3*g/4-v) := by ring

theorem moments (h : ℝ) :
    let l := 8+5*h^2/2
    let g := 16+5*h^2/4
    let m := (2+2+h/2+h)*(2/4+2/4)
    let v := 4+2*(1+3*h/8)^2+2^2
    2*l-g = 15*h^2/4 ∧ m-g/4=3*h/2-5*h^2/16 ∧
      3*g/4-v=2-3*h/2+21*h^2/32 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem lower (h : ℝ) (hp : 0 < h) (hh : h ≤ 1/10) :
    h < 3*h/2-5*h^2/16 ∧ 15*h^2/4 < 4*h^2 := by
  constructor <;> nlinarith

theorem loss (s d t h : ℝ) (hs : 5 < s) (hd : d < 2) (ht : 1/3 < t) :
    0 < 2*t+(5*s-5*d/2)*h^2-6*h := by
  have he : 20 < 5*s-5*d/2 := by linarith
  nlinarith [sq_nonneg (20*h-3),
    mul_nonneg (sub_nonneg.mpr he.le) (sq_nonneg h)]

theorem joint (s h : ℝ) (hs : 5 < s) (hS : s < 6) (hp : 0 < h) :
    0 < s*(s+1)/4*(15*h^2/4)-s*(3*h/2-5*h^2/16)+
      (2-3*h/2+21*h^2/32) := by
  have a : 27 < s*(s+1)/4*(15/4) := by nlinarith
  have b := mul_nonneg (sub_nonneg.mpr a.le) (sq_nonneg h)
  have c := mul_nonneg (show 0 ≤ s by linarith) (sq_nonneg h)
  nlinarith [sq_nonneg (36*h-7)]

#print axioms identity
#print axioms moments
#print axioms lower
#print axioms loss
#print axioms joint

-- D coordinates in the orthonormal order e0, j_-, j_+, e3.
-- α and β refer to Alice and Bob respectively, 0 is A and 1 is B'.
noncomputable def left (h : ℝ) (i : Fin 4) (α β : Fin 2) : ℝ :=
  if α = 0 then (if β = 0 ∧ (i = 0 ∨ i = 3) then 2 else 0)
  else if β = 0 then (if i = 1 then h/2 - 2*h/2 else 0)
  else if i = 0 then h/2 + 2*h/2 else 0

noncomputable def right (h : ℝ) (i : Fin 4) (α β : Fin 2) : ℝ :=
  left h i β α

noncomputable def penaltyNorm (h : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ α : Fin 2, ∑ β : Fin 2,
    (left h i α β - right h i α β)^2

theorem coordinates (h : ℝ) :
    left h 1 1 0 = -h/2 ∧ right h 1 1 0 = 0 ∧
    left h 1 0 1 = 0 ∧ right h 1 0 1 = -h/2 ∧
    penaltyNorm h = h^2/2 ∧
    (∑ i : Fin 4, ∑ α : Fin 2, ∑ β : Fin 2, (left h i α β)^2) = 8+5*h^2/2 := by
  simp +decide [left, right, penaltyNorm, Fin.sum_univ_succ]
  constructor <;> first | ring1 | (constructor <;> ring1)

theorem fullLoss (s d t h δ η : ℝ) (ht : s*t=2) (he : s=1+t+2*d) :
    η^2*(s*(4+t^2+5*h^2)-4*(1+t+3*h/2)-d*(8+5*h^2/2)+δ/2*penaltyNorm h) =
    η^2*(2*t+(5*s-5*d/2+δ/4)*h^2-6*h) := by
  rw [(coordinates h).2.2.2.2.1]
  linear_combination 4*η^2*he + t*η^2*ht

theorem strictLoss (s d t h δ : ℝ) (hs : 5 < s) (hd : d < 2)
    (ht : 1/3 < t) (hδ : 0 < δ) :
    0 < 2*t+(5*s-5*d/2+δ/4)*h^2-6*h := by
  nlinarith [loss s d t h hs hd ht, mul_nonneg hδ.le (sq_nonneg h)]

#print axioms coordinates
#print axioms fullLoss
#print axioms strictLoss
end TransferMixture
