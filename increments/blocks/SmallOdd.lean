import Padding

/-!
The odd part 1, 3 or 5 can be closed with a two-value inventory.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

lemma binary_positive {c : ℕ} (hc : 2 ≤ c) (z : ℕ → ℕ) (hz : Down 2 z)
    (hd : c ∣ (band 2 z).sum) : Pack c (band 2 z) := by
  have split : band 2 z = Multiset.replicate (z 1) 1 + Multiset.replicate (z 2) 2 := by
    simp [band,sum_range_succ]
  obtain ⟨m,hm⟩ := hd
  rw [split,Multiset.sum_add,Multiset.sum_replicate,Multiset.sum_replicate,
    smul_eq_mul,smul_eq_mul,mul_one] at hm
  have le := hz 1 2 le_rfl (by omega) le_rfl
  have lim : z 2 ≤ ∑ _i : Fin m, c / 2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have h := Nat.mul_le_mul_right m (show c ≤ 3*(c/2) by omega)
    rw [mul_comm m (c/2)]
    rw [mul_assoc] at h
    omega
  obtain ⟨f,bound,ef⟩ := Fill.interpolate (univ : Finset (Fin m)) (fun _ => 0)
    (fun _ => c/2) (z 2) (fun _ _ => Nat.zero_le _) (by simp) lim
  let g := fun i => c - 2*f i
  have wg (i) : g i + 2*f i = c := by
    have := (bound i (mem_univ _)).2
    dsimp [g]; omega
  have eg : ∑ i, g i = z 1 := by
    have eq := sum_congr (s₁:=univ) rfl fun i _ => wg i
    simp only [sum_add_distrib,← mul_sum,ef,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    rw [mul_comm m c] at eq
    omega
  rw [split,← eg,← ef,← Fill.pool,← Fill.pool,← sum_add_distrib]
  apply Pack.batch
  intro i _
  apply Pack.single
  rw [Multiset.sum_add,Multiset.sum_replicate,Multiset.sum_replicate,smul_eq_mul,smul_eq_mul,mul_one,
    Nat.mul_comm (f i) 2]
  exact wg i

theorem small_odd {d : ℕ} (hd : d ≤ 2) : All (2*d+1) := by
  by_cases dz : d = 0
  · subst d; exact unit
  apply odd_target
  intro k hk y hy dv
  obtain ⟨z,h,e⟩ := truncate (k:=k) (l:=2) y (by omega)
  rw [← e] at dv ⊢
  exact binary_positive (by omega) z (h hy) dv

theorem dyadic_multiple {K n m : ℕ} (j d : ℕ) (hd : d ≤ 2)
    (hK : 1 ≤ K) (hk : K ≤ 2^j*(2*d+1)) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = 2^j*(2*d+1)*m)
    (room : 2^j*(2*d+1) ≤ n ∨ 2^j*(2*d+1) + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K (2^j*(2*d+1)) (B i)) ∧
      ∑ i, B i = countMultiset K y :=
  complete (powers _ (by omega) (small_odd hd) j) hK hk y hy mass wt room

end PositiveBlocks
