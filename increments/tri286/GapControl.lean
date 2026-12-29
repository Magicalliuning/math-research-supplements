import Exchange

/-! A sharp upper estimate on the difference of the two endpoint
moments from the middle projection and the integrated rate. -/
namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

variable {v : ℕ} {r : ℕ → ℕ}

lemma middle_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (p c : ℕ) :
    2*cone (mid r 0 0) (p+c) ≤ 2*cone (src r 0 0) p+(c:ℤ)*c := by
  let U (i : ℕ) := i < r i
  let S (n : ℕ) := (range n).filter U
  let D (i : ℕ) := r i-i
  let f (i : ℕ) := i+D i
  have eq (i : ℕ) (hi : U i) : f i=r i := by dsimp [f,D,U] at *;omega
  have mem (n i : ℕ) (hi : i ∈ S n) : U i := (mem_filter.mp hi).2
  have fi : Set.InjOn f {i | U i} := by
    intro i hi j hj e
    rw [eq i hi,eq j hj] at e
    exact row_inj_Y r hr e
  have b := weight_image_Y U f (fun i => Nat.le_add_right _ _) fi (p+c)
  have u := left_weight_Y S (by intro n i;simp [S]) ∅ (notMem_empty _) D
    (by
      intro n i h
      have e : i < r i := mem n i h
      exact ⟨by dsimp [D];omega,notMem_empty _⟩)
    (by
      intro n i hi j hj e
      have : i < r i := mem n i hi
      have : j < r j := mem n j hj
      exact projection_inj_Y r hr i j (Or.inl (by dsimp [D] at e;omega))) p c 1
  simp only [one_mul,card_empty,zero_mul,sum_empty,mul_zero,add_zero] at u
  have el (j : ℕ) : (∃ i, U i ∧ f i=j) ↔ ∃ i, i < r i ∧ r i=j := by
    constructor <;> rintro ⟨i,hi,e⟩
    · exact ⟨i,hi,(eq i hi).symm.trans e⟩
    exact ⟨i,hi,(eq i hi).trans e⟩
  have eb : 2*(∑ i ∈ range (p+c), (if ∃ j, j < r j ∧ r j=i then p+c-i else 0)) ≤
      2*(∑ i ∈ range p, (if i < r i then p-i else 0)) + c*c := by
    simp only [el] at b
    dsimp only [f] at b
    dsimp only [S,U] at u
    dsimp only [U] at b
    rw [← sum_filter (p:=fun i => i < r i)]
    apply (Nat.mul_le_mul_left 2 b).trans
    apply (Nat.le_add_right _ c).trans
    convert u using 1 <;> congr 6
  unfold cone
  simp only [mid,src,add_zero,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
  exact_mod_cast eb

lemma integrated (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (ε B : ℝ) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) (n : ℕ) :
    2*(cone (mid r 0 0) n:ℝ)+4*(cone (far r 0 0) n:ℝ) ≤
      (1+ε)*n^2+(1+ε+2*B)*n := by
  induction n with
  | zero => simp [cone]
  | succ n ih =>
    rw [cone_succ,cone_succ]
    have e := congrArg (fun x : ℤ => (x:ℝ)) (at_center hr (n+1))
    have b := h (n+1)
    push_cast at e b ⊢
    linarith only [e,b,ih]

lemma half_step (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B)
    (n p c : ℕ) (e : n=p+c) :
    2*(gap r n:ℝ) ≤ (gap r p:ℝ)+(1+ε)*p^2+2*(c:ℝ)^2+
      (1+ε+2*B+2*K)*p+4*(K:ℝ)*n := by
  have c₁ (m : ℕ) : (cone (src r 0 0) m:ℝ)-cone (mid r 0 0) m-cone (far r 0 0) m ≤
      (K:ℝ)*m := by
    have a := upper m
    rw [cone_identity hr] at a
    exact_mod_cast a
  have c₂ : 2*(cone (mid r 0 0) n:ℝ) ≤ 2*(cone (src r 0 0) p:ℝ)+(c:ℝ)*c := by
    rw [e]
    exact_mod_cast middle_bound hr p c
  unfold gap
  push_cast
  linarith only [c₁ n,c₁ p,c₂,integrated hr ε B h p]

end Tri286.Transport
