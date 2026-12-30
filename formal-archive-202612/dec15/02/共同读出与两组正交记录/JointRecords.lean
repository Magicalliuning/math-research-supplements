import Mathlib
namespace JointRecords

def add (p q : Fin 4) : Fin 4 := ⟨(p.val ^^^ q.val) % 4, Nat.mod_lt _ (by decide)⟩
def ρ : Fin 4 → ℤ := ![1,1,-1,1]
def χ : Fin 4 → Fin 4 → ℤ := ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]
def c (p q : Fin 4) := ρ (add p q)

theorem signed : ∀ i j : Fin 4, ρ i*ρ j*χ i j=c i j := by decide
theorem translation : ∀ i k w : Fin 4,
  ρ (add k w)*χ i (add k w)=ρ w*χ i w*(ρ k*χ (add i w) k) := by decide
theorem odd_basis : ∀ p q : Fin 4,
  ∑ k : Fin 4, ρ k * χ k p * χ k q = 2*c p q := by decide
theorem readout : ∀ p q : Fin 4, ∑ k : Fin 4, c k p * c k q = if p=q then 4 else 0 := by decide
theorem walsh_pair : ∀ d : Fin 4,
  ∑ i : Fin 4, ∑ j : Fin 4, χ i j*ρ i*ρ j*χ i d*χ j d=8*ρ d := by decide
theorem matching_parseval : ∀ p q : Fin 4,
  ∑ k : Fin 4, ∑ l : Fin 4, 2*χ (add k l) p * χ (add k l) q=if p=q then 32 else 0 := by
  decide

theorem two_ends (s x y : ℝ) (hs : 1 < s) :
    4*(s*(x^2+y^2)+2*x*y)/(s^2-1)=
    4/(s-1)*(x^2+y^2)-4/(s^2-1)*(x-y)^2 := by
  have hh : 0 < s-1 := by linarith
  have hg : 0 < s^2-1 := by nlinarith
  field_simp
  ring

#print axioms signed
#print axioms translation
#print axioms odd_basis
#print axioms readout
#print axioms walsh_pair
#print axioms matching_parseval
#print axioms two_ends
end JointRecords
