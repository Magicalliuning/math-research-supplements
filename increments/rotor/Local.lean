import Additive

/-!
# A finite necessary and sufficient test for bounded two-site score

The set of sites may be chosen once, independently of every input size
and of the signed balance solution at that size. The universal input
quantifier is still required.

Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace RotorCycles
open Finset

def boundedScore : Prop := ∃ b : ℤ, ∀ n : ℕ, |score n| ≤ b

def mass (F : Finset (ℤ × ℤ)) (w : ZTable) : ℤ := ∑ v ∈ F, depth (w v)

def localControl : Prop :=
  ∃ F : Finset (ℤ × ℤ), ∀ (n : ℕ) (z : ZTable), Balanced n z →
    |score n| ≤ 2 * mass F z

lemma extrema (h : boundedScore) :
    ∃ a b : ℕ, (∀ n, score a ≤ score n) ∧ (∀ n, score n ≤ score b) := by
  classical
  obtain ⟨k,hk⟩ := h
  let s := (Icc (-k) k).filter (fun i => ∃ n, score n = i)
  have mem (n : ℕ) : score n ∈ s := mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (hk n)),n,rfl⟩
  have hs : s.Nonempty := ⟨_,mem 0⟩
  obtain ⟨a,e⟩ := (mem_filter.mp (min'_mem s hs)).2
  obtain ⟨b,f⟩ := (mem_filter.mp (max'_mem s hs)).2
  refine ⟨a,b,fun n => ?_,fun n => ?_⟩
  · rw [e]
    exact min'_le _ _ (mem n)
  · rw [f]
    exact le_max' _ _ (mem n)

lemma support_price {n m : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced m w)
    (F : Finset (ℤ × ℤ)) (hf : ∀ v, w v ≠ 0 → v ∈ F) :
    |score (n+m) - score n - score m| ≤ 2 * mass F z := by
  apply le_trans (score_overlap hz hw F (fun v _ h => hf v (by intro e; simp [e] at h)))
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ => min_le_left _ _)) (by norm_num)

theorem necessity (h : boundedScore) : localControl := by
  obtain ⟨a,b,lo,hi⟩ := extrema h
  obtain ⟨X,hX⟩ := (actual a).1
  obtain ⟨Y,hY⟩ := (actual b).1
  refine ⟨X ∪ Y,fun n z hz => ?_⟩
  have l := abs_le.mp (support_price hz (actual a) (X ∪ Y) (fun v h => mem_union.mpr (.inl (hX v h))))
  have u := abs_le.mp (support_price hz (actual b) (X ∪ Y) (fun v h => mem_union.mpr (.inr (hY v h))))
  rw [abs_le]
  constructor
  · linarith [lo (n+a)]
  · linarith [hi (n+b)]

lemma mass_bound (F : Finset (ℤ × ℤ)) (z : ZTable) : mass F z ≤ 2 * F.card := by
  unfold mass
  calc
    _ ≤ ∑ _v ∈ F, (2:ℤ) := sum_le_sum fun _ _ => depth_cap _
    _ = _ := by simp [mul_comm]

theorem localization : boundedScore ↔ localControl := by
  refine ⟨necessity,?_⟩
  rintro ⟨F, hF⟩
  refine ⟨4*F.card, fun n => ?_⟩
  linarith [hF n (realTable n) (actual n), mass_bound F (realTable n)]

theorem eventual_reset (h : boundedScore) :
    ∃ F : Finset (ℤ × ℤ), ∀ (n : ℕ) (z : ZTable), Balanced n z →
      (∀ v ∈ F, z v % 4 = 0) → score n = 0 := by
  obtain ⟨F,hF⟩ := necessity h
  refine ⟨F,fun n z hz h0 => ?_⟩
  have e : mass F z = 0 := sum_eq_zero (fun v hv => by simp [depth,h0 v hv])
  have r := hF n z hz
  rw [e,mul_zero,abs_nonpos_iff] at r
  exact r

theorem reset_obstruction
    (h : ∀ F : Finset (ℤ × ℤ), ∃ (n : ℕ) (z : ZTable), Balanced n z ∧
      (∀ v ∈ F, z v % 4 = 0) ∧ score n ≠ 0) : ¬ boundedScore := by
  intro hb
  obtain ⟨F,hF⟩ := eventual_reset hb
  obtain ⟨n,z,hz,e,s⟩ := h F
  exact s (hF n z hz e)

theorem refutation_test :
    ¬ boundedScore ↔
      ∀ F : Finset (ℤ × ℤ), ∃ (n : ℕ) (z : ZTable), Balanced n z ∧
        2 * mass F z < |score n| := by
  rw [localization,localControl]
  push Not
  rfl

end RotorCycles
end
#print axioms RotorCycles.localization
#print axioms RotorCycles.eventual_reset
#print axioms RotorCycles.reset_obstruction
#print axioms RotorCycles.refutation_test
