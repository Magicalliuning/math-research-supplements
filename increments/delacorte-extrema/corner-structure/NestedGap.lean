import Prefix
import DelacorteRadialBound
/- An embedded 5 by 5 example. Divisors 8 and 4 have two moving
   multiples in common. A separate relaxation permits their two sums
   to be minimized with different couplings of those choices. -/
namespace PrefixPrices.Grid
open DelacorteRadialBound Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private def cells : Array (Fin 25) := #[0, 1, 2, 9, 3, 4, 6, 7, 10, 11, 12, 5, 13, 14, 15, 8, 18, 19, 20, 17, 21, 22, 23, 16, 24]
private def labels : Array (Fin 25) := #[0, 1, 2, 4, 5, 11, 6, 7, 15, 3, 8, 9, 10, 12, 13, 14, 23, 19, 16, 17, 18, 20, 21, 22, 24]
private def fw (i : Fin 25) := cells[i.val]?.getD 0
private def bw (i : Fin 25) := labels[i.val]?.getD 0
def base : Equiv.Perm (Fin 25) :=
  ⟨fw,bw,by unfold Function.LeftInverse;decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse;decide +kernel⟩
def chooseCell (x : Bool) (a b : Fin 25) : Equiv.Perm (Fin 25) :=
  if x then Equiv.swap a b else Equiv.refl _
def grid (x y z : Bool) : Label 5 ≃ Cell 5 :=
  ((((base.trans (chooseCell x 7 12)).trans (chooseCell y 8 13)).trans
    (chooseCell z 9 19))).trans (finProdFinEquiv (m:=5) (n:=5)).symm

def cost8 (x y : Bool) := penalty 5 (grid x y false) 8
def cost4 (x y z : Bool) := penalty 5 (grid x y z) 4

theorem shape : ∀ x y z : Bool,
    grid x y z 7 = (if x then (2,2) else (1,2)) ∧
    grid x y z 15 = (if y then (2,3) else (1,3)) ∧
    grid x y z 3 = (if z then (3,4) else (1,4)) ∧
    grid x y z 23 = (3,1) ∧ grid x y z 11 = (1,0) ∧ grid x y z 19 = (3,2) ∧
    penalty 5 (grid x y z) 8 = cost8 x y := by decide +kernel

def chain : Stage Bool where
  fee := fun _ _ => 0
  add := fun j a => if a then (if j = 2 then 2 else 1) else 0
  charge := fun j w => if j = 2 then 4*(2*(w:ℤ)-2)^2
    else if j = 3 then 2*(2*(w:ℤ)-4)^2 else 0

theorem values (c : ℕ → Bool) :
    run chain 3 0 0 c = -(cost8 (c 0) (c 1) + cost4 (c 0) (c 1) (c 2)) := by
  have e : ∀ a b d : Bool,
      -4*(2*((if a then 1 else 0:ℤ)+(if b then 1 else 0:ℤ))-2)^2 -
      2*(2*((if a then 1 else 0:ℤ)+(if b then 1 else 0:ℤ)+(if d then 2 else 0:ℤ))-4)^2 =
        -(cost8 a b + cost4 a b d) := by decide +kernel
  rw [← e]
  simp only [run,chain,Nat.zero_add]
  cases h : c 0 <;> cases g : c 1 <;> cases l : c 2 <;> norm_num [h,g,l]

theorem tight : best chain 3 0 0 = -8 := by decide +kernel

/-- Constant shifts may be arbitrary real numbers, separately for both
    shared labels. The inequality allows every additive two-price transfer. -/
theorem independent (f g : Bool → ℝ) (A B : ℝ)
    (h : ∀ x y, A ≤ (cost8 x y : ℝ) - f x - g y)
    (k : ∀ x y z, B ≤ (cost4 x y z : ℝ) + f x + g y) : A+B ≤ 0 := by
  have p := h false true
  have q := h true false
  have a := k false false true
  have b := k true true false
  rw [show cost8 false true = 0 from by decide +kernel, Int.cast_zero] at p
  rw [show cost8 true false = 0 from by decide +kernel, Int.cast_zero] at q
  rw [show cost4 false false true = 0 from by decide +kernel, Int.cast_zero] at a
  rw [show cost4 true true false = 0 from by decide +kernel, Int.cast_zero] at b
  linarith

theorem joint :
    IsLeast {w : ℤ | ∃ x y z, w = penalty 5 (grid x y z) 8 + penalty 5 (grid x y z) 4} 8 := by
  refine ⟨⟨false,true,false,by decide +kernel⟩,?_⟩
  rintro _ ⟨x,y,z,rfl⟩
  have le : ∀ a b d : Bool, 8 ≤ penalty 5 (grid a b d) 8 +
      penalty 5 (grid a b d) 4 := by decide +kernel
  exact le x y z
end PrefixPrices.Grid
#print axioms PrefixPrices.Grid.shape
#print axioms PrefixPrices.Grid.independent
#print axioms PrefixPrices.Grid.joint
#print axioms PrefixPrices.Grid.values
#print axioms PrefixPrices.Grid.tight
