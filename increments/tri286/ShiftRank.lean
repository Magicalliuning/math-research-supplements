import LeftCounts

namespace Tri286.Parity
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

variable {v K : ℕ} {r : ℕ → ℕ}

lemma head_diff (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (H n : ℕ)
    (h : ∀ i, P i → ¬ Q i → i < H) :
    ((range n).filter P).card ≤ ((range n).filter Q).card + H := by
  have sub : (range n).filter P ⊆ ((range n).filter Q) ∪ range H := by
    intro i hi
    obtain ⟨hin,hp⟩ := mem_filter.mp hi
    rcases em (Q i) with hq|hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hin,hq⟩)
    exact mem_union_right _ (mem_range.mpr (h i hp hq))
  simpa using (card_le_card sub).trans (card_union_le _ _)

lemma transfer (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : ranks r K) (J C : ℕ) :
    ∃ D : ℕ, ∀ i, i+J < r i+C →
      let n := ((range i).filter fun t => t+J < r t+C).card
      let d := r i+C-(i+J)-1
      n ≤ d+D ∧ d ≤ n+D ∧ Real.sqrt 2*n ≤ (i:ℝ)+D := by
  obtain ⟨B,hb⟩ := narrow_band_Y r hr 0 0 C
  obtain ⟨A,ha⟩ := narrow_band_Y r hr J 0 (J+1)
  let H := 2*(A+B)+1
  let U (i : ℕ) := i+J < r i+C
  have high (i : ℕ) (hi : U i) (hn : ¬ i ≤ r i) : i < H := by
    have := hb i (by dsimp [U] at hi; omega) (by omega)
    have := (hr i).1
    dsimp [H]
    omega
  have low (i : ℕ) (hi : i ≤ r i) (hn : ¬ U i) : i < H := by
    have := ha i (by omega) (by dsimp [U] at hn; omega)
    have := (hr i).1
    dsimp [H]
    omega
  refine ⟨3*K+2*H+J+C+2,fun i hi => ?_⟩
  let n := ((range i).filter U).card
  have hn : n ≤ (lefts r i).card+H := head_diff U (fun i => i ≤ r i) H i high
  have hl : (lefts r i).card ≤ n+H := head_diff (fun i => i ≤ r i) U H i low
  have hn' : n ≤ i := by simpa [n] using (card_le_card (show (range i).filter U ⊆ range i from filter_subset _ _))
  change n ≤ _ ∧ _ ≤ n+_ ∧ Real.sqrt 2*n ≤ _
  have label : Real.sqrt 2*n ≤ (i:ℝ)+↑(3*K+2*H+J+C+2) := by
    have hn'' : (n:ℝ) ≤ (lefts r i).card+(H:ℝ) := by exact_mod_cast hn
    push_cast
    linarith [count_bound hr h i,
      mul_le_mul_of_nonneg_left hn'' (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_right sqrt_bounds_Q.2.le (Nat.cast_nonneg (α:=ℝ) H),
      Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) C,Nat.cast_nonneg (α:=ℝ) H]
  by_cases he : i ≤ r i
  · have := h.2 i he
    exact ⟨by omega,by omega,label⟩
  have := high i hi he
  exact ⟨by omega,by omega,label⟩

lemma least_absent (v : ℕ) (c : ℤ) (hc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ e : ℤ, (¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v) ∧
      ∀ t : ℤ, t<e → ∃ n : ℕ, |t| ≤ n ∧ V n t=v := by
  by_cases h : ∀ t : ℤ, t<c → ∃ n : ℕ, |t| ≤ n ∧ V n t=v
  · exact ⟨c,hc,h⟩
  push Not at h
  obtain ⟨e,he,hm⟩ := h
  have hn : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v := by
    rintro ⟨n,hn,hv⟩
    exact hm n hn hv
  exact ⟨e,hn,fun t ht => (three_columns_Y v t e c ht he).resolve_right (not_or.mpr ⟨hn,hc⟩)⟩

lemma ray_label (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (hit : ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ i : ℕ, (i:ℤ)-r i=c := by
  obtain ⟨n,hn,hv⟩ := hit
  let i := ((n:ℤ)+c).toNat
  rw [abs_le] at hn
  have hi : (i:ℤ)=(n:ℤ)+c := by dsimp [i]; omega
  have eq : (n:ℤ)^2+n+c = ((n*n+i:ℕ):ℤ) := by push_cast; rw [pow_two]; omega
  unfold V at hv
  rw [eq,Int.toNat_natCast] at hv
  have h := actual_left_injective (hr i).1 (by omega : i ≤ 2*n) ((hr i).2.trans hv.symm)
  exact ⟨i,by omega⟩

end Tri286.Parity
