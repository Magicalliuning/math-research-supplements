import OMAReductions.R_oeis_a286297_R1_H2_R1

/-!
A286297. Fix a value and write r i for its row on diagonal i = row + column.
We test a cut c = C - J using the weighted input minus its two outputs.
The eventual slope at a missing cut is an integer, and is strictly positive.
-/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def term (n i d : ℕ) : ℤ :=
  ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)

def flux (r : ℕ → ℕ) (J C n : ℕ) : ℤ :=
  ∑ i ∈ range n, if i+J < r i+C then term n i (r i+C-(i+J)) else 0

lemma image_hinge (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i=t then n-t else 0)) =
      ∑ i ∈ (range n).filter U, (n-g i) := by
  refine le_antisymm (weight_image_Y U g hg gi n) ?_
  let F := (range n).filter U
  have hi : Set.InjOn g ↑F := gi.mono (fun _ h => (mem_filter.mp h).2)
  rw [← sum_image (f:=fun t => n-t) hi, ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun t => n-t)
    (show ((F.image g).filter (· < n)) ⊆ _ from ?_))
  · refine le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_))
    intro t ht h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' => h (mem_filter.mpr ⟨ht,h'⟩))
  · intro t h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ht,i,(mem_filter.mp hi').2,rfl⟩

lemma affine_tail (b : ℕ → ℤ) (H : ℕ) (h : ∀ x, H ≤ x → b x = 0) :
    ∃ m a : ℤ, ∀ n : ℕ, H ≤ n →
      (∑ x ∈ range n, b x * ((n-x : ℕ) : ℤ)) = m * n + a := by
  refine ⟨∑ x ∈ range H, b x, -(∑ x ∈ range H, b x * (x:ℤ)),fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn) (by
    intro i _ hi
    rw [h i (by simp at hi; omega),zero_mul]),sum_mul,← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn),mul_sub]

lemma flux_affine {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, ∃ H : ℕ, ∀ n : ℕ, H ≤ n → flux r J C n = m * n + a := by
  let U (i : ℕ) := i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := i+d i
  let w (i : ℕ) := i+2*d i
  let b (x : ℕ) : ℤ := (if U x then 1 else 0) -
    (if ∃ i, U i ∧ g i=x then 1 else 0) - (if ∃ i, U i ∧ w i=x then 1 else 0)
  have gi : Set.InjOn g {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [g,d] at he
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn w {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [w,d] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  obtain ⟨H,h⟩ := exact_tail_Y r hr J C miss
  have hb (x : ℕ) (hx : H ≤ x) : b x = 0 := by
    have e₁ : (∃ i, U i ∧ g i=x) ↔ ∃ i, i+J < r i+C ∧ r i+C=x+J := by
      dsimp [U,g,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    have e₂ : (∃ i, U i ∧ w i=x) ↔ ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := by
      dsimp [U,w,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    dsimp only [b]
    rw [if_congr e₁ rfl rfl,if_congr e₂ rfl rfl]
    have hh := h x hx
    dsimp only [U]
    split_ifs at * <;> omega
  obtain ⟨m,z,hz⟩ := affine_tail b H hb
  refine ⟨m,z,H,fun n hn => ?_⟩
  rw [← hz n hn]
  have eg := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U g (fun i => by dsimp [g]; omega) gi n)
  have ew := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U w (fun i => by dsimp [w]; omega) wi n)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at eg ew
  simp only [b,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [eg,ew, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [U,g,w,d,term]
  split <;> simp

lemma flux_unbounded {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) (B : ℕ)
    (bd : ∀ n : ℕ, flux r J C n ≤ B) : False := by
  let U (n : ℕ) := (range n).filter fun i => i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let P (n : ℕ) := 2*(∑ i ∈ U n, (n-i))
  let Q (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+d i)))
  let R (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+2*d i)))
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i+J < r i+C := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  refine moment_Y P Q R (2*J) 0 (2*B) (fun n => weight_cap_Y (U n) n) ?_ ?_ ?_ ?_
  · intro p a
    have h := left p a 1
    simp at h
    dsimp [P,Q]
    omega
  · intro a p
    have h := left a p 2
    simp at h
    dsimp [P,R]
    omega
  · apply right_weight_Y U hu (2*J) d (fun i => 2*r i-i) (fun i => i+J-(r i+C))
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      have hm := miss i
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      have := miss i
      have := miss j
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := bd n
    unfold flux at h
    rw [← sum_filter] at h
    simp only [term, sum_sub_distrib, ← Nat.cast_sum] at h
    dsimp [P,Q,R,U,d]
    omega

theorem missing_slope {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, 1 ≤ m ∧ ∃ H : ℕ, ∀ n : ℕ, H ≤ n → flux r J C n = m * n + a := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  refine ⟨m,z,?_,H,h⟩
  by_contra! hm
  apply flux_unbounded r hr J C miss ((∑ i ∈ range H, (flux r J C i).natAbs)+z.natAbs)
  intro n
  rcases le_or_gt H n with hn|hn
  · rw [h n hn]
    have := mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (Int.natCast_nonneg n)
    omega
  have := single_le_sum (f:=fun i => (flux r J C i).natAbs)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hn)
  omega

end Tri286
