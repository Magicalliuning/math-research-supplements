import Padding

/-!
The odd target reduction is reversible for the whole c ≤ n subproblem.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

def LongRows : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
    ∑ v ∈ range (K+1), y v = n*m →
    ∑ v ∈ range (K+1), v*y v = c*m →
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y

def strip : Bag →+ Bag :=
  { toFun := Multiset.filter (fun v => 0 < v)
    map_zero' := by simp
    map_add' := by intros; simp }

lemma strip_sum (s : Bag) : (strip s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add,map_add,Multiset.sum_add,Multiset.sum_add,ih]
    have e : strip {i} = if 0 < i then {i} else 0 := by
      change Multiset.filter (fun j => 0 < j) (i ::ₘ 0) = _
      rw [Multiset.filter_cons]; simp
    rw [e]
    cases i <;> simp

lemma strip_keep (s : Bag) (h : ∀ v ∈ s, 0 < v) : strip s = s := by
  change Multiset.filter _ _ = _
  exact Multiset.filter_eq_self.mpr h

theorem long_iff_odd : LongRows ↔ ∀ d : ℕ, Core (2*d+1) := by
  rw [core_equiv]
  constructor
  · intro h c hc y hy hd
    obtain ⟨m,hm⟩ := hd
    by_cases mz : m = 0
    · have e := (row_length (band c y) (fun v hv => (band_mem hv).1)).1
      rw [mz,mul_zero] at hm
      rw [Multiset.card_eq_zero.mp (show (band c y).card = 0 by omega)]
      exact Pack.empty
    let n := (band c y).card + y 1 + c + 2
    let z (i : ℕ) := if i = 0 then n*m - (band c y).card else y i
    have zy (i) (hi : 0 < i) : z i = y i := if_neg hi.ne'
    have band_eq : band c z = band c y := by
      unfold band; exact sum_congr rfl fun i _ => by rw [zy _ (by omega)]
    have big : (band c y).card + y 1 ≤ n*m := by
      have le : n ≤ n*m := by simpa using Nat.mul_le_mul_left n (show 1 ≤ m by omega)
      dsimp [n] at *; omega
    have down (i) (hi : i < c) : z (i+1) ≤ z i := by
      rw [zy _ (by omega)]
      by_cases eq : i = 0
      · subst i; simp [z]; omega
      rw [zy i (by omega)]
      exact hy i (i+1) (by omega) (by omega) hi
    have mass : ∑ i ∈ range (c+1), z i = n*m := by
      rw [← mass_total,band_eq]
      have e : z 0 = n*m-(band c y).card := by simp [z]
      omega
    have wt : ∑ i ∈ range (c+1), i*z i = c*m := by rw [← weight_total,band_eq,hm]
    obtain ⟨B,hB,hcov⟩ := h n c m c (by dsimp [n]; omega) hc (by omega) le_rfl
      (by dsimp [n]; omega) z down mass wt
    have pack : Pack c (∑ i, strip (B i)) := by
      exact Pack.batch _ _ fun i _ => Pack.single ((strip_sum _).trans (hB i).2.2)
    have rem : strip (Multiset.replicate (z 0) 0) = 0 := by
      change Multiset.filter (fun v : ℕ => 0 < v) (Multiset.replicate (z 0) 0) = 0
      simp [Multiset.mem_replicate]
    rw [← map_sum,hcov,split,band_eq,map_add,rem,add_zero,strip_keep _ (fun _ h => (band_mem h).1)] at pack
    exact pack
  · intro h n K m c _ hK _ hk hn y hy mass wt
    exact complete (h c (by omega)) hK hk y (fun v _ hv => hy v hv) mass wt (.inl hn)

end PositiveBlocks
