import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

namespace Erdos66GrammarCubes

open Finset AdditiveCombinatorics

/-- Each parameter selects one of two patterns on its own digit positions. -/
def value {d : ℕ} (base : ℕ) (l r : Fin d → ℕ) (x : Fin d → Bool) : ℕ :=
  base + ∑ i, if x i then r i else l i

theorem complement_sum {d : ℕ} (a : ℕ) (l r : Fin d → ℕ) (x : Fin d → Bool) :
    value a l r x + value a l r (fun i ↦ !(x i)) = 2*a + ∑ i, (l i+r i) := by
  unfold value
  have hs : ∑ i, (l i+r i) = (∑ i, if x i then r i else l i) +
      (∑ i, if !(x i) then r i else l i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp [Nat.add_comm]
  rw [hs]
  simp only [two_mul]
  ac_rfl

/-- The conclusion is the actual ordered representation count used by problem 66. -/
theorem cube_peak {d : ℕ} (a : ℕ) (l r : Fin d → ℕ) (A : Set ℕ)
    (inj : Function.Injective (value a l r)) (inside : ∀ x, value a l r x ∈ A) :
    2^d ≤ sumRep A (2*a + ∑ i, (l i+r i)) := by
  classical
  let f (x : Fin d → Bool) := (value a l r x, value a l r (fun i ↦ !(x i)))
  have hi : Function.Injective f := fun x y h ↦ inj (congrArg Prod.fst h)
  have inc : (univ.image f) ⊆ ((antidiagonal (2*a+∑ i, (l i+r i))).filter
      (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (complement_sum a l r x),inside _,inside _⟩
  simpa [card_image_of_injective _ hi, sumRep_def] using card_le_card inc

/-- Each sum of two words in a binary cube uses at most three values per block. -/
theorem pair_sum_capacity {d : ℕ} (a : ℕ) (l r : Fin d → ℕ) (S : Finset (Fin d → Bool)) :
    ((S ×ˢ S).image (fun z ↦ value a l r z.1 + value a l r z.2)).card ≤ 3^d := by
  classical
  let key (z : (Fin d → Bool) × (Fin d → Bool)) (i : Fin d) : Fin 3 :=
    if z.1 i then (if z.2 i then 2 else 1) else (if z.2 i then 1 else 0)
  let term (k : Fin d → Fin 3) (i : Fin d) :=
    if k i = 0 then l i+l i else if k i = 1 then l i+r i else r i+r i
  let f (k : Fin d → Fin 3) := 2*a + ∑ i, term k i
  have sub : ((S ×ˢ S).image (fun z ↦ value a l r z.1 + value a l r z.2)) ⊆ univ.image f := by
    intro p hp
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨key (x,y),mem_univ _,?_⟩
    have he (i : Fin d) : term (key (x,y)) i = (if x i then r i else l i) + (if y i then r i else l i) := by
      cases hx : x i <;> cases hy : y i <;> simp [term,key,hx,hy,Nat.add_comm]
    simp only [f,he,value,sum_add_distrib]
    omega
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

/-- Open residue of the canonical bottom-up cutting procedure. -/
inductive Tree where
  | leaf
  | branch (l r : Tree)

def Tree.nodes : Tree → ℕ
  | .leaf => 1
  | .branch l r => 1 + l.nodes + r.nodes

def closePiece (h k n : ℕ) : ℕ × ℕ := if h ≤ n then (k+1,0) else (k,n)

def Tree.cut (h : ℕ) : Tree → ℕ × ℕ
  | .leaf => closePiece h 0 1
  | .branch l r => closePiece h ((l.cut h).1+(r.cut h).1) (1+(l.cut h).2+(r.cut h).2)

theorem cut_budget {h : ℕ} (hh : 0 < h) (T : Tree) :
    (T.cut h).2 < h ∧ h*(T.cut h).1+(T.cut h).2 ≤ T.nodes := by
  induction T with
  | leaf => simp only [Tree.cut, Tree.nodes, closePiece]; split <;> simp_all
  | branch l r hl hr =>
    simp only [Tree.cut, Tree.nodes, closePiece]
    split <;> simp only [Nat.mul_add,Nat.mul_one, Nat.add_zero] <;> omega

theorem piece_size {h : ℕ} (hh : 0 < h) (l r : Tree) :
    1+(l.cut h).2+(r.cut h).2 < 2*h := by
  have := (cut_budget hh l).1
  have := (cut_budget hh r).1
  omega

/-- The two coarse rows that can be reached by a prescribed pair of low digits. -/
theorem coarse_carry {Q v a b i j k : ℕ} (hv : v < Q) (ha : a < Q) (hb : b < Q) :
    Q*i+a+(Q*j+b) = Q*k+v ↔
    (i+j=k ∧ a+b=v) ∨ (i+j+1=k ∧ a+b=Q+v) := by
  have hQ : 0 < Q := by omega
  have norm : Q*i+a+(Q*j+b) = Q*(i+j)+(a+b) := by ring
  rw [norm]
  constructor
  · intro e
    have divide := congrArg (fun x : ℕ ↦ x/Q) e
    simp only [Nat.mul_add_div hQ, Nat.div_eq_of_lt hv, Nat.add_zero] at divide
    by_cases small : a+b<Q
    · rw [Nat.div_eq_of_lt small, Nat.add_zero] at divide
      exact Or.inl ⟨divide, by simpa [divide] using e⟩
    · have one : (a+b)/Q=1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [one] at divide
      have sub : Q*(i+j)+(a+b) = Q*(i+j)+Q+v := by
        simpa [← divide, Nat.mul_add] using e
      exact Or.inr ⟨divide,by omega⟩
  · rintro (⟨h,t⟩|⟨h,t⟩)
    · rw [h,t]
    · rw [← h,t]; ring

/-- Folded low coefficients need only have the correct sum. -/
theorem fold_error (a b x y z E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x-z| ≤ E) (hy : |y-z| ≤ E) :
    |a*x+b*y-(a+b)*z| ≤ (a+b)*E := by
  rw [show a*x+b*y-(a+b)*z = a*(x-z)+b*(y-z) by ring]
  calc
    _ ≤ |a*(x-z)|+|b*(y-z)| := abs_add_le _ _
    _ = a*|x-z|+b*|y-z| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*E+b*E := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

end Erdos66GrammarCubes

#print axioms Erdos66GrammarCubes.complement_sum
#print axioms Erdos66GrammarCubes.cube_peak
#print axioms Erdos66GrammarCubes.pair_sum_capacity
#print axioms Erdos66GrammarCubes.cut_budget
#print axioms Erdos66GrammarCubes.piece_size
#print axioms Erdos66GrammarCubes.coarse_carry
#print axioms Erdos66GrammarCubes.fold_error
