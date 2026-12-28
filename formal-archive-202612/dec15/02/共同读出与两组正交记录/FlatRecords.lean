import Mathlib
namespace FlatRecords
def ad (p q : Fin 4) : Fin 4 := ⟨(p.val ^^^ q.val) % 4, Nat.mod_lt _ (by decide)⟩
def ρ : Fin 4 → ℤ := ![1,1,-1,1]
def χ : Fin 4 → Fin 4 → ℤ := ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]

theorem phase : ∀ a p q : Fin 4, ρ (ad p q) * ρ (ad (ad p a) q) =
  ρ a * χ a p * χ a q := by decide

theorem orthLine : ∀ a p r : Fin 4, a ≠ 0 →
    (χ a p = χ a r ↔ p = r ∨ ad p a = r) := by decide

theorem pair : ∀ d e p q : Fin 4, d ≠ e →
   (ρ (ad p q) * ρ (ad (ad p (ad d e)) q) = ρ d * ρ e ↔ ad p q = d ∨ ad p q = e) := by
  decide

theorem parseval : ∀ d e : Fin 4, ∑ a : Fin 4, χ a d * χ a e =
   if d = e then 4 else 0 := by decide

theorem two_moduli (x y a b c : ℝ) (hc : c^2 = 1) :
    (x^2+y^2)/2*(a^2+b^2)-2*c*x*y*a*b =
      (x-y)^2/2*(a^2+b^2)+x*y*(a-c*b)^2 := by
  linear_combination (-x*y*b^2)*hc

theorem double_zero (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x+y)]

theorem central {R : Type*} [Ring R] (d dt e et : R) :
    d*(dt*e+et*d)-(d*et+e*dt)*d=d*dt*e-e*dt*d := by noncomm_ring

theorem constBound (e : ℝ) (he : 0 ≤ e) :
    ((6+Real.sqrt 6)^2/4)*e ≤ 18*e := by
  have hb : Real.sqrt 6 ≤ 49/20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  apply mul_le_mul_of_nonneg_right _ he
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem obstruction (t : ℝ) :
   let a := 2*(1-t)-1-(1-t)^2/4
   a + 1-2*(1-t)+(1-t)^2/4 = 0 := by dsimp; ring

#print axioms phase
#print axioms orthLine
#print axioms pair
#print axioms parseval
#print axioms two_moduli
#print axioms double_zero
#print axioms central
#print axioms constBound
#print axioms obstruction
end FlatRecords
