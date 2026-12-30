import Mathlib
namespace FlagCheck

def C : Fin 4 → Fin 4 → ℤ := ![![1,1,-1,1],![1,1,1,-1],![-1,1,1,1],![1,-1,1,1]]
theorem balance : ∀ p l : Fin 4, p ≠ l →
    ∑ q : Fin 4, C p q * C l q = 0 := by decide
theorem sign : ∀ p q : Fin 4, C p q * C p q = 1 := by decide

theorem one_axis (δ κ u v z : ℝ) :
    800/2*((519/100*δ-2*κ)-191/100*(u/2)*(v/2)+z/20)=
    2076*δ-800*κ-191*u*v+20*z := by ring

theorem window (s d : ℝ) (hs : 5197/1000 < s) (hd : (s-1)*d = 8) :
    7/1000 < s - 519/100 ∧ d < 191/100 := by
  refine ⟨by linarith, ?_⟩
  by_contra! h
  nlinarith

theorem wrong (b N y : ℝ) (hb : 0 ≤ b) (hn : 5000000*b ≤ N)
    (hy : y^2 ≤ b*N) :
    0 ≤ 7/1000*N - (8+4*(191/100))*y := by
  have h : 0 ≤ N := by linarith
  have r : 5000000*y^2 ≤ N^2 := by nlinarith [mul_le_mul_of_nonneg_right hn h]
  by_contra! z
  nlinarith [mul_pos (sub_pos.mpr z) (show 0 < 15640*y + 7*N by linarith)]

#print axioms balance
#print axioms sign
#print axioms one_axis
#print axioms window
#print axioms wrong
end FlagCheck
