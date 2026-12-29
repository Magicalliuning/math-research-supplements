import PairTail

/-! A saturated progression of step 3, or step 4 after halving a
parity class, would leave only finitely many unused images. Opposite
excursions supply arbitrarily many. This extends the complement identity
in the short-spacing discussion to two more spacings. -/
namespace Tri286.Pairing
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

lemma missing_set (A : ℕ → ℕ)
    (gaps : ∀ n : ℕ, ∃ j ≥ n, ∀ i, A i ≠ j) (N : ℕ) :
    ∃ T : Finset ℕ, T.card=N ∧ ∀ i, A i ∉ T := by
  induction N with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ N ih =>
    obtain ⟨T,ht,h⟩ := ih
    obtain ⟨j,hj,g⟩ := gaps (T.sup id+1)
    have nj : j ∉ T := fun he => by
      have hl : j ≤ T.sup id := le_sup (f:=id) he
      omega
    exact ⟨insert j T,by rw [card_insert_of_notMem nj,ht],fun i => by simp [g i,h i]⟩

lemma saturated (A B : ℕ → ℕ) (ai : Function.Injective A) (bi : Function.Injective B)
    (w D : ℕ) (hw : 0<w)
    (h : ∀ i, w*A i+2*B i ≤ (w+2)*i+D)
    (gaps : ∀ n : ℕ, ∃ j ≥ n, ∀ i, A i ≠ j) : False := by
  obtain ⟨T,ht,ha⟩ := missing_set A gaps (D+1)
  let n := (∑ j ∈ T, j)+1
  let S := (range n).image A
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro j hj hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact ha i hT
  have card : (S ∪ T).card=n+(D+1) := by
    rw [card_union_of_disjoint dis,ht]
    simp [S,card_image_of_injective _ ai]
  have h₁ := set_low_Q _ _ card
  rw [sum_union dis, sum_range_add, sum_add_distrib, sum_const,card_range,smul_eq_mul] at h₁
  dsimp only [S] at h₁
  rw [sum_image ai.injOn] at h₁
  have h₂ := set_low_Q ((range n).image B) n (by simp [card_image_of_injective _ bi])
  rw [sum_image bi.injOn] at h₂
  have h₃ := sum_le_sum (s:=range n) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
    sum_const,card_range,smul_eq_mul] at h₃
  have enough : (∑ i ∈ range n, i)+n*D < ∑ i ∈ range n, A i := by
    have hn : n=(∑ j ∈ T, j)+1 := rfl
    nlinarith only [h₁,hn,Nat.zero_le (∑ i ∈ range (D+1), i)]
  have large := Nat.mul_le_mul_left (w-1) (show (∑ i ∈ range n, i) ≤
      ∑ i ∈ range n, A i by omega)
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at large
  have hw₁ := Nat.le_mul_of_pos_left (∑ i ∈ range n, i) hw
  have hw₂ := Nat.le_mul_of_pos_left (∑ i ∈ range n, A i) hw
  rw [Nat.add_mul] at h₃
  omega

lemma wider_excursion (f : ℕ → ℕ) (fi : Function.Injective f)
    (phase : ∀ x, f x%2=x%2)
    (steps : ∀ x y, f x+y=f y+x → x=y)
    (b C d : ℕ) (hd : 0<d ∧ d≤4) :
    ∃ k, b+k*d+2*C < f (b+k*d) := by
  by_contra! bad
  let w := if d=4 then 2 else 1
  let x (i : ℕ) := b+i*d
  let A (i : ℕ) := f (x i)/w
  let B (i : ℕ) := (x i+2*C-f (x i))/2
  have bounds : 0<w ∧ w≤2 ∧ d≤w+2 := by dsimp [w];split <;> omega
  have eq (i : ℕ) : 2*B i + f (x i) = x i+2*C := by
    have h : f (x i) ≤ x i+2*C := bad i
    have := phase (x i)
    dsimp only [B]
    omega
  have xi : Function.Injective x := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd.1 (Nat.add_left_cancel h)
  have phase' (i : ℕ) : f (x i)%w=b%w := by
    by_cases e : d=4
    · simp only [w,if_pos e,phase,x,e]
      omega
    simp only [w,if_neg e]; omega
  have recover (i : ℕ) : b%w + w*A i=f (x i) := by
    rw [← phase' i]
    exact Nat.mod_add_div _ _
  have ai : Function.Injective A := by
    intro i j h
    exact xi (fi (by rw [← recover i,← recover j,h]))
  have bi : Function.Injective B := by
    intro i j h
    exact xi (steps _ _ (by have := eq i;have := eq j;omega))
  apply saturated A B ai bi w (b+2*C) bounds.1
  · intro i
    have h : x i ≤ b+(w+2)*i := by
      dsimp [x]
      rw [mul_comm i]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right i bounds.2.2) _
    have := eq i
    have := recover i
    omega
  intro n
  obtain ⟨u,hu,_,pu,eu⟩ := excursion f fi phase steps n C (b%2) (by omega)
  refine ⟨f u/w,?_,?_⟩
  · dsimp [w]
    split <;> omega
  intro i he
  have mod : f u%w=b%w := by
    by_cases e : d=4
    · simp [w,e,phase,pu]
    simp only [w,if_neg e]; omega
  have same : f (x i)=f u := by
    rw [← recover i,he,← mod,Nat.mod_add_div]
  have id := fi same
  have h : f (x i) ≤ x i+2*C := bad i
  omega


theorem four_pair {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d ∧ d≤4)
    (miss : ∀ x, r x+C ≠ x+J)
    (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H : ℕ, ∀ x ≥ H,
      (if x+d+J < r (x+d)+C then (1:ℕ) else 0) +
        (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) = 1 := by
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let L (x : ℕ) := if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0
  let Y (x : ℕ) := if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then (1:ℕ) else 0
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
  choose f hf using Tri286.Parity.opposite_rows r hr
  have inv (i : ℕ) : g (f i)=i := hf i
  have fi : Function.Injective f := Function.LeftInverse.injective inv
  have fp (i : ℕ) : f i%2=i%2 := by have := phase (f i);rw [inv] at this;omega
  have fs (i j : ℕ) (e : f i+j=f j+i) : i=j := by
    apply fi
    apply step
    rw [inv,inv]
    omega
  obtain ⟨H,h⟩ := exact_tail_Y r hr J C miss
  obtain ⟨B,b⟩ := shifted_tail_Y r hr J C d other
  refine ⟨H+B+2*C,fun x hx => ?_⟩
  have eq := difference_Y U L Y (H+B) d (fun i hi => h i (by omega))
    (fun i hi => b i (by omega)) x
  obtain ⟨k,hk⟩ := wider_excursion g gi phase step (x+d) J d hd
  obtain ⟨l,hl⟩ := wider_excursion f fi fp fs (x+2*J-2*C) C d hd
  have h₁ : U (x+d+k*d)=1 := if_pos (by have := rel (x+d+k*d); omega)
  have h₂ : Y (x+l*d)=0 := by
    apply if_neg
    rintro ⟨i,hi,he⟩
    have hm : g i=x+2*J-2*C+l*d := by have := rel i;omega
    have ht : f (x+2*J-2*C+l*d)=i := gi (by rw [inv,hm])
    omega
  have h₃ : U (x+d+l*d) ≤ 1 := by unfold U;split <;> omega
  have a₁ := eq k (by omega)
  have a₂ := eq l (by omega)
  change U (x+d)+Y x=1
  omega

theorem four_cover {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (d : ℕ) (hd : 0<d ∧ d≤4)
    (pairs : ∀ H : ℕ, ∃ x ≥ H, c < (x:ℤ)-r x ∧ c < (x:ℤ)+d-r (x+d)) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨
    (∃ n : ℕ, |c+d| ≤ n ∧ V n (c+d)=v) := by
  by_contra no
  let J := (-c).toNat
  let C := c.toNat
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro he
    exact no (Or.inl (occurs_at_Y r hr c x (by dsimp [J,C] at he;omega)))
  have other (x : ℕ) : r x+(C+d) ≠ x+J := by
    intro he
    exact no (Or.inr (occurs_at_Y r hr (c+d) x (by dsimp [J,C] at he;omega)))
  obtain ⟨H,h⟩ := four_pair hr J C d hd miss other
  obtain ⟨B,b⟩ := exact_tail_Y r hr J C miss
  obtain ⟨x,hx,h₁,h₂⟩ := pairs (H+B)
  have h' := h x (by omega)
  have b' := b x (by omega)
  have n₁ : ¬ x+J < r x+C := by dsimp [J,C];omega
  have n₂ : ¬ x+d+J < r (x+d)+C := by dsimp [J,C];omega
  rw [if_neg n₁] at b'
  rw [if_neg n₂] at h'
  omega

end Tri286.Pairing
