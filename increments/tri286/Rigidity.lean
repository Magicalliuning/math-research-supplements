import Two
import Single

/-!
For value two the first loss is the whole loss budget. Consequently the
affine slope at an omitted nonpositive column is exactly one. The slope
seen at cut zero then distinguishes the center from a negative omission.
-/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag Search
open scoped Classical

variable {r : ℕ → ℕ} {j : ℕ}

lemma first_defect (hr : rays 2 r) (miss : ∀ i, r i ≠ i+j) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∃ w : ℕ, ∀ x : ℕ,
      (if x+j < r x then (1:ℕ) else 0)+(if x=w then 1 else 0) ≤
      (if RowAt r j x then 1 else 0)+(if FarAt r j x then 1 else 0)+(if x∈E then 1 else 0) := by
  obtain ⟨E,hE,mem⟩ := small_inputs j
  obtain ⟨z,start,first⟩ := first_lower j
  obtain ⟨w,_,_,bad⟩ := window_loss hr start first (fun i _ => miss i)
  have lower (t : ℕ) (ht : t ∉ E) : 2*0 ≤ t ∧ 2 ≤ a ((t+j-0)*(t+j-0)+t) := by
    have h := le_of_not_gt (mt (mem t).mpr ht)
    exact ⟨by omega,by simpa [entry] using h⟩
  refine ⟨E,hE,w,fun x => ?_⟩
  have hx := cover_Y r hr j 0 (by simpa using miss) E lower x
  simp only [add_zero] at hx
  unfold RowAt FarAt
  by_cases e : x=w
  · subst x
    unfold ExactAt RowAt FarAt at bad
    simp only [← mem w] at bad
    rw [if_pos rfl]
    omega
  rw [if_neg e,add_zero]
  exact hx

theorem two_flux (hr : rays 2 r) (miss : ∀ i, r i ≠ i+j) :
    ∃ b : ℤ, ∃ H : ℕ, ∀ n ≥ H, flux r j 0 n = (n:ℤ)+b := by
  obtain ⟨E,hE,w,h⟩ := first_defect hr miss
  let U (i : ℕ) := i+j < r i
  let d (i : ℕ) := r i-(i+j)
  have ci : Set.InjOn (fun i => i+d i) {i | U i} := by
    intro i hi t ht he
    change i+j < r i at hi
    change t+j < r t at ht
    dsimp [d] at he
    exact row_inj_Y r hr (by omega)
  have vi : Set.InjOn (fun i => i+2*d i) {i | U i} := by
    intro i hi t ht he
    change i+j < r i at hi
    change t+j < r t at ht
    dsimp [d] at he
    exact projection_inj_Y r hr i t (Or.inr (by omega))
  have upper (n : ℕ) : flux r j 0 n ≤ (n:ℤ)+w := by
    have h₁ := charge_Y U d {0} E {w} ci vi (by
      intro x
      have e₁ : (∃ i, U i ∧ i+d i=x) ↔ RowAt r j x := by
        dsimp [U,d,RowAt]
        constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
      have e₂ : (∃ i, U i ∧ i+2*d i=x) ↔ FarAt r j x := by
        dsimp [U,d,FarAt]
        constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
      rw [if_congr e₁ rfl rfl,if_congr e₂ rfl rfl]
      by_cases hU : x+j < r x <;> simpa only [U,hU,if_true,if_false,mem_singleton] using h x) (by simp; omega) n
    simp only [U,d,card_singleton,one_mul,sum_singleton] at h₁
    unfold flux
    rw [← sum_filter]
    simp only [add_zero,term,sum_sub_distrib,← Nat.cast_sum]
    omega
  obtain ⟨m,b,hm,H,hH⟩ := missing_slope r hr j 0 (by simpa using miss)
  have he : m=1 := by
    let n := H+b.natAbs+w+1
    have ht := upper n
    rw [hH n (by dsimp [n]; omega)] at ht
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (Int.natCast_nonneg n)
    dsimp [n] at *
    omega
  subst m
  exact ⟨b,H,fun n hn => by simpa using hH n hn⟩

lemma reverse_term (r : ℕ → ℕ) (j n i : ℕ) :
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) ≤
      (if i+j < r i+0 then term n i (r i+0-(i+j)) else 0) +
      (j:ℤ)*rate r (n+2*j) i +
      (if i < r i ∧ r i < i+j then (i:ℤ)+3*j-n else 0) := by
  simp only [rate,term,add_zero]
  by_cases h : i < r i
  · simp only [if_pos h,mul_add]
    split_ifs <;> simp <;> omega
  simp [h,show ¬(i+j < r i) by omega]

lemma reverse_cut (hr : rays 2 r) (hj : 0 < j) (miss : ∀ i, r i ≠ i+j) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, flux r 0 0 n ≤
      flux r j 0 n + n + (j:ℤ)*tilt r (n+2*j)+B := by
  have present (d : ℕ) : ∃ i, d ∈ Ico 1 j → r i=i+d := by
    by_cases h : d ∈ Ico 1 j
    · obtain ⟨hd,hd'⟩ := mem_Ico.mp h
      by_cases hit : ∃ i, r i=i+d
      · exact ⟨hit.choose,fun _ => hit.choose_spec⟩
      push Not at hit
      obtain ⟨z,start,first⟩ := first_lower d
      obtain ⟨x,_,_,bad⟩ := window_loss hr start first (fun i _ => hit i)
      exfalso
      exact bad (perfect_if_two hr d (j-d) (by omega) hit (by intro i; have := miss i; omega) x)
    exact ⟨0,fun hh => (h hh).elim⟩
  choose v hv using present
  let S := (Ico 1 j).image v
  have hc : S.card = j-1 := by
    rw [show S = _ from rfl,card_image_of_injOn,Nat.card_Ico]
    intro d hd e he eq
    have h := hv d hd
    rw [eq] at h
    have := hv e he
    omega
  refine ⟨(∑ i ∈ S, ((i:ℤ)+3*j))+2*(j:ℤ)^2,S.sup id+1,fun n hn => ?_⟩
  have eq : (range n).filter (fun i => i < r i ∧ r i < i+j) = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
      have hd : r i-i ∈ Ico 1 j := mem_Ico.mpr (by omega)
      have := hv (r i-i) hd
      exact mem_image.mpr ⟨_,hd,projection_inj_Y r hr _ i (Or.inl (by omega))⟩
    · intro hi
      have h : i ≤ S.sup id := le_sup (f:=id) hi
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      have := hv d hd
      have := mem_Ico.mp hd
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have rate_sum : (∑ i ∈ range n, rate r (n+2*j) i) ≤ ∑ i ∈ range (n+2*j), rate r (n+2*j) i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i _ _
    unfold rate
    split_ifs <;> omega
  have b := sum_le_sum (s:=range n) (fun i _ => reverse_term r j n i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter (p:=fun i => i < r i ∧ r i < i+j),eq,sum_sub_distrib,
    sum_const,hc,nsmul_eq_mul,Nat.cast_sub hj,Nat.cast_one] at b
  unfold flux tilt
  push_cast
  linarith [mul_le_mul_of_nonneg_left rate_sum (Int.natCast_nonneg j)]

end Tri286
