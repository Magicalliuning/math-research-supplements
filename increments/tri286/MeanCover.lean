import MeanInput
import SquareCost

/-! The right-hand advance budget and the left-hand square envelope
are sufficient for every value, even when individual errors are unbounded. -/
namespace Tri286.SortCost
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag Tri286.Parity
open scoped Classical

variable {r : ℕ → ℕ} {v : ℕ}

lemma shift_square (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : SquareLeft r) (J C : ℕ) :
    ∃ D : ℕ, ∀ i, i+J < r i+C →
      let n := ((range i).filter fun t => t+J < r t+C).card
      let d := r i+C-(i+J)-1
      128*(gap d n)^2 ≤ n+D := by
  obtain ⟨K,hk⟩ := h
  obtain ⟨B,hb⟩ := narrow_band_Y r hr 0 0 C
  obtain ⟨A,ha⟩ := narrow_band_Y r hr J 0 (J+1)
  let H := 2*(A+B)+J+C+1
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
  refine ⟨H+K+1024*H^2,fun i hi => ?_⟩
  let n := ((range i).filter U).card
  let d := r i+C-(i+J)-1
  have hn : n ≤ (lefts r i).card+H := head_diff U (fun i => i ≤ r i) H i high
  have hl : (lefts r i).card ≤ n+H := head_diff (fun i => i ≤ r i) U H i low
  have hn' : n ≤ i := by simpa [n] using (card_le_card (show (range i).filter U ⊆ range i from filter_subset _ _))
  change 128*(gap d n)^2 ≤ n+_
  by_cases he : i ≤ r i
  · exact move_square (r i-i) (lefts r i).card d n H K
      (by dsimp [d,H];omega) (by dsimp [d,H];omega) hl hn (hk i he)
  have hx := high i hi he
  have hd : gap d n ≤ H := by dsimp [gap,d,H] at *; omega
  nlinarith [Nat.pow_le_pow_left hd 2]

theorem mean_cover
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (left : SquareLeft r) (right : AverageRight r)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  by_contra hc
  obtain ⟨e,hm,before⟩ := least_absent v c hc
  let J := (-e).toNat
  let C := e.toNat
  let U (i : ℕ) := i+J < r i+C
  let f (i : ℕ) := r i+C-(i+J)
  have miss (i : ℕ) : r i+C≠i+J := by
    intro he
    apply hm
    apply occurs_at_Y r hr _ i
    dsimp [J,C] at he
    omega
  have all (d : ℕ) : ∃ i, U i ∧ f i=d+1 := by
    obtain ⟨i,hi⟩ := ray_label hr (e-((d:ℤ)+1)) (before _ (by omega))
    exact ⟨i,by dsimp [U,J,C];omega,by dsimp [f,J,C];omega⟩
  choose g hg using all
  have gi : Function.Injective g := by
    intro i j he
    have h₁ := (hg i).2
    rw [he,(hg j).2] at h₁
    omega
  have inf : (Set.ofPred U).Infinite :=
    (Set.infinite_range_of_injective gi).mono (by
      rintro _ ⟨i,rfl⟩
      exact (hg i).1)
  let x := Nat.nth U
  have hx : StrictMono x := Nat.nth_strictMono inf
  have ux (i : ℕ) : U (x i) := Nat.nth_mem_of_infinite inf i
  have list (a : ℕ) : U a ↔ ∃ i, x i=a := by
    change a ∈ Set.ofPred U ↔ a ∈ Set.range (Nat.nth U)
    rw [Nat.range_nth_of_infinite inf]
  let d (i : ℕ) := f (x i)-1
  have he (i : ℕ) : f (x i)=d i+1 := by
    have hi := ux i
    dsimp [U] at hi
    dsimp [d,f]
    omega
  have di : Function.Bijective d := by
    constructor
    · intro i j hij
      have h₁ : f (x i)=f (x j) := by rw [he,he,hij]
      have h₂ := ux i
      have h₃ := ux j
      dsimp [U,f] at h₁ h₂ h₃
      exact hx.injective (projection_inj_Y r hr _ _ (Or.inl (by omega)))
    intro t
    obtain ⟨a,ha,hf⟩ := (show ∃ a, U a ∧ f a=t+1 from ⟨g t,hg t⟩)
    obtain ⟨i,rfl⟩ := (list a).mp ha
    exact ⟨i,by rw [he] at hf; omega⟩
  obtain ⟨D,bound⟩ := shift_square hr left J C
  have hb (i : ℕ) : 128*(gap (d i) i)^2 ≤ i+D := by
    have b := bound (x i) (ux i)
    have hi : ((range (x i)).filter (fun t => t+J < r t+C)).card=i := by
      have e := Nat.count_nth_of_infinite inf i
      rw [Nat.count_eq_card_filter_range] at e
      have eq : (range (x i)).filter U = (range (x i)).filter (fun t => t+J < r t+C) := by
        ext t
        simp [U]
      rw [← eq]
      exact e
    dsimp only at b
    rw [hi] at b
    exact b
  obtain ⟨B,hB⟩ := prefix_margin hr J C miss U (fun _ => Iff.rfl) f (fun _ => rfl)
  apply variable_sparse x d D B (input_lower hr right J C U (fun _ => Iff.rfl) x hx ux) di hb
  intro p q
  have h' := OMA.R_oeis_a286297_R1_H2_R1_H1_R1.sparse_prefix U f x hx list 0 B hB p q
  simpa only [he,zero_add] using h'

theorem permutation_of_mean
    (bounds : ∀ v : ℕ, 0<v → ∀ r : ℕ → ℕ,
      (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) → SquareLeft r ∧ AverageRight r) :
    OMA.S_oeis_a286297.main := by
  have hits (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
    by_cases h : k=0
    · subst k
      exact all_zero_columns_Q
    choose f hf using fun i => actual_left_rays i k
    obtain ⟨hl,hr⟩ := bounds k (by omega) f hf
    exact mean_cover hf hl hr
  apply OMA.R_oeis_a286297_R1.main OMA.solution
  apply OMA.R_oeis_a286297_R1_H2_R1.main
  · exact fun c _ => hits 1 c
  exact fun k _ _ c _ _ => hits k c

lemma rank_implies_mean {K : ℕ} (h : ranks r K) : SquareLeft r ∧ AverageRight r := by
  constructor
  · refine ⟨256*K^2,fun i hi => ?_⟩
    have := h.2 i hi
    have hd : gap (r i-i) (lefts r i).card ≤ K := by unfold gap;omega
    exact le_trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hd _)) (by omega)
  refine ⟨K,fun n => ?_⟩
  have hh : advances r n ≤ ∑ _i ∈ rights r n, K := by
    apply sum_le_sum
    intro i hi
    have := h.1 i (mem_filter.mp hi).2
    omega
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  have b : (rights r n).card ≤ n := by
    simpa using card_le_card (show rights r n ⊆ range n from filter_subset _ _)
  exact hh.trans (Nat.mul_le_mul_left K b)

end Tri286.SortCost
