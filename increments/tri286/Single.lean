import Tangent
import Assembly

namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

lemma compare_zero (r : ℕ → ℕ) (J C n i : ℕ) :
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) ≤
    (if i+J < r i+C then term n i (r i+C-(i+J)) else 0) + 3*(J:ℤ) +
    (if r i ≤ i ∧ i < r i+C then (n:ℤ) else 0) := by
  dsimp [term]
  split_ifs <;> omega

lemma upper_transfer {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) (J C n : ℕ) :
    flux r 0 0 n ≤ flux r J C n + (3*(J:ℤ)+C)*n := by
  let S := (range n).filter (fun i => r i ≤ i ∧ i < r i+C)
  have sub : S.image (fun i => i-r i) ⊆ range C := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have h := card_le_card sub
  have inj : Set.InjOn (fun i => i-r i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,card_range] at h
  have hb : (S.card:ℤ)*n ≤ (C:ℤ)*n := by exact_mod_cast Nat.mul_le_mul_right n h
  have b := sum_le_sum (s:=range n) (fun i _ => compare_zero r J C n i)
  rw [sum_add_distrib,sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
    ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C),sum_const,nsmul_eq_mul] at b
  dsimp only [S] at hb
  unfold flux
  linarith

lemma upper_missing {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ K : ℕ, ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  let A := ∑ n ∈ range H, (flux r 0 0 n).natAbs
  refine ⟨A+m.natAbs+z.natAbs+3*J+C,fun n => ?_⟩
  by_cases hn : n=0
  · simp [hn,flux]
  have hn' : (1:ℤ) ≤ n := by omega
  rcases le_or_gt H n with hn|hn
  · have b := upper_transfer r hr J C n
    rw [h n hn] at b
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hh : m+(3*(J:ℤ)+C) ≤ (A:ℤ)+m.natAbs+3*J+C := by omega
    linarith [mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg z.natAbs),
      show z ≤ (z.natAbs:ℤ) by omega]
  have hA : (flux r 0 0 n).natAbs ≤ A :=
    single_le_sum (f:=fun i => (flux r 0 0 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hn)
  have := mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg (A+m.natAbs+z.natAbs+3*J+C))
  omega

lemma small_tilt {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(tilt r n:ℝ)| ≤ δ*n+D := by
  obtain ⟨B,hb,h⟩ := growth_control r hr K upper (δ^2/10) (by positivity)
  let D := 2*B/δ + B + 1
  have hd' : 0 ≤ D := by dsimp [D]; positivity
  have hb' : 2*B ≤ δ*D := by
    dsimp [D]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    nlinarith
  have hb'' : 2*B ≤ D^2 := by
    have hD : B+1 ≤ D := by
      dsimp [D]
      linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
    nlinarith [sq_nonneg B]
  refine ⟨D,fun n => ?_⟩
  obtain ⟨m,hm,e⟩ := tangent_square r n
  have hm' : (m:ℝ) ≤ 3*n := by exact_mod_cast hm
  have hs : (m:ℝ)^2 ≤ (3*(n:ℝ))^2 := by gcongr
  have h₁ := (abs_le.mp (h m)).2
  have h₂ := (abs_le.mp (h n)).1
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hp : (tilt r n:ℝ)^2 ≤ (δ*n+D)^2 := by
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg δ),mul_le_mul_of_nonneg_left hm' hb,
      mul_le_mul_of_nonneg_right hb' hn]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

lemma upgrade {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (test : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n)
    (L : ℕ) (B : ℤ) (H : ℕ) :
    ∃ n ≥ H, flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ) := by
  obtain ⟨ε,he,t⟩ := test
  let δ := ε/(2*((L:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ*(2*((L:ℝ)+1)) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨D,hD⟩ := small_tilt r hr K upper δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((L*D+B)/(ε/2))
  obtain ⟨n,hn,h⟩ := t (H+N)
  refine ⟨n,by omega,?_⟩
  have hh : (L:ℝ)*D+B < (n:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n))
  have h₁ := mul_le_mul_of_nonneg_left (hD n) (Nat.cast_nonneg (α:=ℝ) L)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (L:ℝ)*δ ≤ ε/2 by linarith) (Nat.cast_nonneg (α:=ℝ) n)
  have out : (flux r 0 0 n:ℝ)+(L:ℝ)*|(tilt r n:ℝ)|+(B:ℝ) < n := by linarith
  exact_mod_cast out

/-- A subsequence of a single signed sum suffices, without any bound on the rate. -/
theorem single_test {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  by_contra h
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact h (occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ miss
  exact h (uniform r hr (upgrade r hr K hK test) c)

/-- Only F, computed from the strictly negative columns, remains to be estimated. -/
theorem permutation_of_single_sum
    (test : ∀ k : ℕ, 0 < k →
      (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
      ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n) :
    OMA.S_oeis_a286297.main := by
  have all (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k=0
      · subst k
        exact all_zero_columns_Q
      choose r hr using fun i => actual_left_rays i k
      exact single_test r hr (test k (by omega) ih r hr)
  apply OMA.R_oeis_a286297_R1.main OMA.solution
  apply OMA.R_oeis_a286297_R1_H2_R1.main
  · exact fun c _ => all 1 c
  exact fun k _ _ c _ _ => all k c

end Tri286
