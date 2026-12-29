import ShiftRank
import Drift
import Assembly

/-! A common rank criterion for every value, including reordering on
the nonpositive side. No assumptions about earlier values are needed. -/
namespace Tri286.Parity
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma prefix_margin {r : ℕ → ℕ} {v : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) (miss : ∀ i, r i+C≠i+J)
    (U : ℕ → Prop) (hu : ∀ i, U i ↔ i+J < r i+C)
    (f : ℕ → ℕ) (hf : ∀ i, f i = r i+C-(i+J)) :
    ∃ B : ℕ, ∀ t,
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+(0+1)*t ≤
      (∑ i ∈ (range t).filter U, (t-i))+B := by
  obtain ⟨m,b,hm,H,h⟩ := missing_slope r hr J C miss
  let A := ∑ i ∈ range H, (flux r J C i).natAbs
  let B := A+H+b.natAbs
  refine ⟨B,fun t => ?_⟩
  have e : (t:ℤ) ≤ flux r J C t+B := by
    dsimp [B]
    rcases le_or_gt H t with ht|ht
    · rw [h t ht]
      have := mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg t)
      omega
    have ha : (flux r J C t).natAbs ≤ A :=
      single_le_sum (f:=fun i => (flux r J C i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    omega
  have eq : (range t).filter U = (range t).filter (fun i => i+J < r i+C) := by
    ext i
    simp [hu]
  unfold flux at e
  rw [← sum_filter] at e
  simp only [term, sum_sub_distrib,← Nat.cast_sum] at e
  simp only [eq,hf,zero_add,one_mul]
  omega

theorem cover_ranked {r : ℕ → ℕ} {v K : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (h : ranks r K)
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
  obtain ⟨D,bound⟩ := transfer hr h J C
  have hb (i : ℕ) : i ≤ d i+D ∧ d i ≤ i+D ∧ Real.sqrt 2*i ≤ (x i:ℝ)+D := by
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
  apply no_sparse x d D B D (fun i => (hb i).2.2) di (fun i => ⟨(hb i).1,(hb i).2.1⟩)
  intro p q
  have h' := OMA.R_oeis_a286297_R1_H2_R1_H1_R1.sparse_prefix U f x hx list 0 B hB p q
  simpa only [he,zero_add] using h'

theorem permutation_of_ranks (bounds : ∀ v : ℕ, 0<v → ∀ r : ℕ → ℕ,
    (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) → ∃ K, ranks r K) :
    OMA.S_oeis_a286297.main := by
  have hits (v : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
    by_cases h : v=0
    · subst v
      exact all_zero_columns_Q
    choose r hr using fun i => actual_left_rays i v
    obtain ⟨K,hK⟩ := bounds v (by omega) r hr
    exact cover_ranked hr hK
  apply OMA.R_oeis_a286297_R1.main OMA.solution
  apply OMA.R_oeis_a286297_R1_H2_R1.main
  · exact fun c _ => hits 1 c
  exact fun k _ _ c _ _ => hits k c

end Tri286.Parity
