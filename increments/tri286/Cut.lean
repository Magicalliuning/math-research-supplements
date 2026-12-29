import Flux

/-! Moving the cut back to zero. Only the strictly negative columns enter
the two observables. The error is bounded on the side that excludes omissions. -/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def rate (r : ℕ → ℕ) (n i : ℕ) : ℤ :=
  if i < r i then (if r i < n then 1 else 0) + (if 2*r i-i < n then 2 else 0) else 0

def tilt (r : ℕ → ℕ) (n : ℕ) : ℤ := (∑ i ∈ range n, rate r n i) - n

lemma plus_term (r : ℕ → ℕ) (C n i : ℕ) :
    (if i+0 < r i+C then term n i (r i+C-(i+0)) else 0) ≤
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) + (C:ℤ)*rate r n i +
      (if r i ≤ i ∧ i < r i+C then (i:ℤ)+3*C-n else 0) := by
  by_cases h : i < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i+C by omega),
      if_neg (show ¬ (r i ≤ i ∧ i < r i+C) by omega),rate,term,mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i+C
  · simp only [add_zero,if_neg h,if_pos h',rate,term,
      if_pos (show r i ≤ i ∧ i < r i+C by omega)]
    omega
  simp [h,h',rate]

lemma minus_term (r : ℕ → ℕ) (J n i : ℕ) (miss : r i ≠ i+J) :
    (if i+J < r i+0 then term n i (r i+0-(i+J)) else 0) ≤
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) - (J:ℤ)*rate r n i +
      (if i < r i ∧ r i < i+J then (n:ℤ)+3*J else 0) := by
  by_cases h : i+J < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i by omega),
      if_neg (show ¬ (i < r i ∧ r i < i+J) by omega),rate,term,mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i
  · simp only [add_zero,if_neg h,if_pos h',rate,term,mul_add,
      if_pos (show i < r i ∧ r i < i+J by omega)]
    split_ifs <;> simp <;> omega
  simp [h,h',rate]

lemma positive_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H,
      flux r 0 C n ≤ flux r 0 0 n + (C:ℤ)*tilt r n + B := by
  have aux (p : ℕ) : ∃ i, p < C → r i+p=i := by
    by_cases h : p < C
    · obtain ⟨i,hi⟩ := prior p h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using aux
  let S := (range C).image v
  have card : S.card = C := by
    rw [show S = _ from rfl, card_image_of_injOn,card_range]
    intro i hi j hj e
    have h := hv i (mem_range.mp hi)
    rw [e] at h
    have := hv j (mem_range.mp hj)
    omega
  refine ⟨∑ i ∈ S, ((i:ℤ)+3*C), S.sup id + 1,fun n hn => ?_⟩
  have eq : (range n).filter (fun i => r i ≤ i ∧ i < r i+C) = S := by
    ext i
    constructor
    · intro h
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
      have h₃ : i-r i < C := by omega
      have := hv (i-r i) h₃
      exact mem_image.mpr ⟨_,mem_range.mpr h₃,
        projection_inj_Y r hr _ i (Or.inl (by omega))⟩
    · intro h
      have hi : i ≤ S.sup id := le_sup (f:=id) h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := hv p (mem_range.mp hp)
      have := mem_range.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have b := sum_le_sum (s:=range n) (fun i _ => plus_term r C n i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C), eq,
    sum_sub_distrib,sum_const, card,nsmul_eq_mul] at b
  dsimp only [flux,tilt]
  rw [mul_sub]
  linarith

lemma negative_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) (n : ℕ) :
    flux r J 0 n + n ≤ flux r 0 0 n - (J:ℤ)*tilt r n + 3*(J:ℤ)^2 := by
  let S := (range n).filter (fun i => i < r i ∧ r i < i+J)
  have sub : S.image (fun i => r i-i) ⊆ Ico 1 J := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    rw [mem_Ico]
    omega
  have hc := card_le_card sub
  have inj : Set.InjOn (fun i => r i-i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,Nat.card_Ico] at hc
  have hb : (S.card:ℤ) ≤ J-1 := by omega
  have e := mul_le_mul_of_nonneg_right hb (show (0:ℤ) ≤ n+3*J by omega)
  have b := sum_le_sum (s:=range n) (fun i _ => minus_term r J n i (miss i))
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_filter (p:=fun i => i < r i ∧ r i < i+J), sum_const,
    nsmul_eq_mul] at b
  dsimp only [S] at e
  dsimp only [flux,tilt]
  rw [mul_sub]
  linarith

end Tri286
