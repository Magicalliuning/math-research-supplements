import PivotRecursion

/-! Averaging the interaction of two boundary colors over cyclic rotations
of the three nonzero labels. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

def rotate (w : V) : V := (w.2,w.1+w.2)
def turn : Equiv.Perm (Fin 3) where
  toFun i := i+1
  invFun i := i-1
  left_inv i := by simp
  right_inv i := by simp

lemma rot_add : ∀ x y, rotate (x+y)=rotate x+rotate y := by decide +kernel
lemma rot_bit : ∀ x, bit (turn x)=rotate (bit x) := by decide +kernel
lemma rot_zero : rotate 0=0 := by decide +kernel

set_option maxRecDepth 5000 in
theorem triple_average : ∀ a b : V,
    4*(sign a b+sign a (rotate b)+sign a (rotate (rotate b))) =
      3+3*one a+3*one b-one a*one b := by decide +kernel

def cycle (n : ℕ) : Equiv.Perm (Fin n → Fin 3) where
  toFun c := turn ∘ c
  invFun c := turn.symm ∘ c
  left_inv c := by funext;simp
  right_inv c := by funext;simp

lemma rotate_color (c : Fin n → Fin 3) (A : Finset (Fin n)) :
    color (cycle n c) A=rotate (color c A) := by
  unfold color
  induction A using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,rot_zero]
  | @insert i A hi ih =>
    rw [sum_insert hi,sum_insert hi,ih,rot_add]
    exact congrArg (fun z => z+_) (rot_bit (c i))

lemma rotate_weight (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) :
    weight G (cycle n c)=weight G c := by
  rw [supported,supported]
  apply prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [bond_pair,bond_pair,sign_label,sign_label]
    change (if turn (c i)=turn (c j) then _ else _) = _
    simp only [turn.injective.eq_iff]

theorem boundary_average (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : V) :
    12*(∑ c,weight G c*sign a (color c A)) =
      (3+3*one a)*total G + (3-one a)*total (spoke G A) := by
  let f := fun c => weight G c*sign a (color c A)
  have h1 := Equiv.sum_comp (cycle n) f
  have h2 := Equiv.sum_comp ((cycle n).trans (cycle n)) f
  have he : 12*(∑ c,f c) =
      ∑ c, 4*(f c+f (cycle n c)+f (cycle n (cycle n c))) := by
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,h1]
    change (∑ c, f (cycle n (cycle n c))) = ∑ c, f c at h2
    rw [h2];ring
  change 12*(∑ c,f c)=_
  rw [he,total,spoke_total,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp only [f,rotate_weight,rotate_color]
  linarith only [congrArg (fun z : ℤ => weight G c*z) (triple_average a (color c A))]

#print axioms triple_average
#print axioms rotate_weight
#print axioms boundary_average
end OMA.S_half_connected_spanning_subgraphs.Phase
