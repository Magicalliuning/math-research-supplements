import Parity

/-! Finite parity excursions and the two-cut identity. We prove the
short-gap case of the pairing restriction in vavo's root note 3141498
using finite sums instead of assuming any projection densities. -/
namespace Tri286.Pairing
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma excursion (f : ℕ → ℕ) (inj : Function.Injective f)
    (phase : ∀ x, f x%2=x%2)
    (steps : ∀ x y, f x+y=f y+x → x=y)
    (H C a : ℕ) (ha : a<2) :
    ∃ x, 2*H ≤ x ∧ x ≤ 6*H+4*C+3 ∧ x%2=a ∧ x+2*C < f x := by
  let n := 2*(H+C)+2
  let x (i : ℕ) := 2*(H+i)+a
  let y (i : ℕ) := f (x i)/2
  have eq (i : ℕ) : f (x i)=2*y i+a := by
    have h := phase (x i)
    have : x i%2=a := by dsimp [x]; omega
    dsimp [y]
    omega
  by_contra! bad
  have upper (i : ℕ) (hi : i ∈ range n) : y i ≤ i+(H+C) := by
    have hr := mem_range.mp hi
    have h : x i+2*C ≥ f (x i) := by
      apply bad
      all_goals dsimp [n,x] at *; omega
    rw [eq] at h
    dsimp [x] at h
    omega
  let d (i : ℕ) := i+(H+C)-y i
  have iy : Function.Injective y := by
    intro i j he
    have : x i=x j := inj (by rw [eq,eq j,he])
    dsimp [x] at this
    omega
  have id' : Set.InjOn d ↑(range n) := by
    intro i hi j hj he
    have hu := upper i hi
    have hv := upper j hj
    dsimp [d] at he
    have hxy : f (x i)+x j=f (x j)+x i := by
      rw [eq,eq j]
      dsimp [x]
      omega
    have := steps _ _ hxy
    dsimp [x] at this
    omega
  have cost (g : ℕ → ℕ) (gi : Set.InjOn g ↑(range n)) :
      (∑ i ∈ range n, i) ≤ ∑ i ∈ range n, g i := by
    have h := set_low_Q ((range n).image g) n (by rw [card_image_of_injOn gi,card_range])
    rw [sum_image gi] at h
    exact h
  have sum : (∑ i ∈ range n, (y i+d i)) = ∑ i ∈ range n, (i+(H+C)) :=
    sum_congr rfl (fun i hi => Nat.add_sub_of_le (upper i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at sum
  have hn : n=2*(H+C)+2 := rfl
  nlinarith only [cost y iy.injOn,cost d id',sum,twice_tri_Q n,
    congrArg (fun t => t*n) hn,show 0<n by omega]

variable {v : ℕ} {r : ℕ → ℕ}

theorem both_sides (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (H C a : ℕ) (ha : a<2) :
    (∃ x, 2*H ≤ x ∧ x ≤ 6*H+4*C+3 ∧ x%2=a ∧ x+C < r x) ∧
    (∃ x, 2*H ≤ 2*r x-x ∧ 2*r x-x ≤ 6*H+4*C+3 ∧ x%2=a ∧ r x+C < x) := by
  let g (i : ℕ) := 2*r i-i
  have rel (i : ℕ) : i+g i=2*r i := by have := (hr i).1;dsimp [g];omega
  have gi : Function.Injective g := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have phase (i : ℕ) : g i%2=i%2 := by have := rel i; omega
  have step (i j : ℕ) (eq : g i+j=g j+i) : i=j := by
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  obtain ⟨x,hl,hu,hp,hx⟩ := excursion g gi phase step H C a ha
  refine ⟨⟨x,hl,hu,hp,by have := rel x;omega⟩,?_⟩
  choose f hf using Tri286.Parity.opposite_rows r hr
  have inv (i : ℕ) : g (f i)=i := hf i
  have fi : Function.Injective f := Function.LeftInverse.injective inv
  have fp (i : ℕ) : f i%2=i%2 := by have := phase (f i);rw [inv] at this;omega
  have fs (i j : ℕ) (e : f i+j=f j+i) : i=j := by
    apply fi
    apply step
    rw [inv,inv]
    omega
  obtain ⟨y,hl,hu,hp,hy⟩ := excursion f fi fp fs H C a ha
  have h := hf y
  dsimp only at h
  have := rel (f y)
  rw [inv] at this
  exact ⟨f y,by omega,by omega,by rw [fp,hp],by omega⟩

end Tri286.Pairing
