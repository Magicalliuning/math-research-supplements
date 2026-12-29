import MatchingJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Complete classification of small-core clique-matching joins `K_r ∨ (t · K_2)` for
`r ∈ {1, 2, 3}` (including all friendship / windmill graphs `K_1 ∨ t K_2`), exact
modulo-`2^(t + minVal r + 2)` congruence via an 8-state Pascal recurrence, and
period-24 exclusion of `K_r ∨ (t · K_2)` on 17 of 24 unconditional residue classes
and 37 of 48 `(r % 24, t % 2)` pairs.

Main results:
* `friendship_connectingCount`, `friendship_half_iff`:
  `C(K_1 ∨ t K_2) = 4 ^ t` and `IsHalfConnected (K_1 ∨ t K_2) ↔ t = 1` (`K_3`).
* `k2_matching_connectingCount`, `k2_matching_half_iff`:
  `C(K_2 ∨ t K_2) = 2 * 24 ^ t - 10 ^ t` and `IsHalfConnected (K_2 ∨ t K_2) ↔ t = 0` (`K_2`).
* `k3_matching_connectingCount`, `k3_matching_half_iff`:
  `C(K_3 ∨ t K_2) = 8 * 112 ^ t - 6 * 34 ^ t + 2 * 18 ^ t` and
  `IsHalfConnected (K_3 ∨ t K_2) ↔ t = 0` (`K_3`).
* `pascalMod8_rec`: exact 1-step Pascal recurrence
  `S_j(r + 2) = S_{(j + 7) % 8}(r + 1) + S_{(j + 7) % 8}(r)` for
  `S_j(r) = ∑_{n ≤ r, n ≡ j (mod 8)} C(n, r - n)`.
* `matching_mod4_congr_even` and `matching_mod4_congr_odd`: exact closed-form congruences
  for `connectingCount (K_r ∨ t K_2)` modulo `2 ^ (t + minVal r + 2)` for all `r ≥ 3, t ≥ r`.
* `matching_mod24_not_dvd`: `¬ 2 ^ (t + minVal r + 2) ∣ connectingCount (K_r ∨ t K_2)` on
  37 of 48 `(r % 24, t % 2)` pairs (for all `r ≥ 4, t ≥ r`).
* `matching_mod24_not_half`: for all `r ≥ 4` with
  `r % 24 ∈ {2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22}` (17/24 classes)
  and all `t : ℕ`, `¬ IsHalfConnected (K_r ∨ t K_2)`.
* `matching_mod24_pairs_not_half`: for all `r ≥ 4` and all `t : ℕ` with `(r % 24, t % 2)`
  in the 37 excluded pairs (adding `r % 24 ∈ {10, 12}` with odd `t`, and `r % 24 = 13`
  with even `t`), `¬ IsHalfConnected (K_r ∨ t K_2)`. -/
namespace OMA.S_half_connected_spanning_subgraphs.MatchingJoinMod24
open SimpleGraph Finset Colors Stars Joins Bundle SplitClique SplitMod24 MatchingJoin
open scoped Classical

/-! ### Part 1: Complete classifications for `K_1 ∨ t K_2`, `K_2 ∨ t K_2`, `K_3 ∨ t K_2` -/

/-- Exact connected spanning subgraph count of the friendship / windmill graph
`K_1 ∨ (t · K_2)`: `C(K_1 ∨ t K_2) = 4 ^ t`. -/
theorem friendship_connectingCount (t : ℕ) :
    connectingCount (joinMatching (⊤ : SimpleGraph (Fin 1)) t) = 4 ^ t := by
  have hz := connectingCount_joinMatching_eq_sum_shapes (r := 1) (t := t) (by decide)
  have hsh : shapes 1 = {({1} : Multiset ℕ)} := by
    ext lam
    simp only [mem_shapes_iff, mem_singleton]
    constructor
    · rintro ⟨hsum, hpos⟩
      have hcard : lam.card = 1 := by
        by_contra hne
        by_cases h0 : lam.card = 0
        · rw [Multiset.card_eq_zero.mp h0] at hsum; simp at hsum
        · have hge2 : 2 ≤ lam.card := by omega
          have hsum_ge : lam.card ≤ lam.sum := by
            clear hsum hne h0 hge2
            induction lam using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hpos a (Multiset.mem_cons_self _ _)
              have hs := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
              omega
          omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.sum_singleton] at hsum
      rw [hsum]
    · rintro rfl; simp
  have hc1 : shapeCount 1 ({1} : Multiset ℕ) = 1 := by
    have hm := shapeCount_mul_denom (r := 1) ({1} : Multiset ℕ) (by simp) (by simp)
    have hd : shapeDenom ({1} : Multiset ℕ) = 1 := by unfold shapeDenom; simp [Nat.factorial]
    rw [hd] at hm; simpa using hm
  rw [hsh, sum_singleton] at hz
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2 at hz
  rw [hc1] at hz
  norm_num [Nat.factorial] at hz
  exact_mod_cast hz

/-- Complete classification of friendship / windmill graphs: `K_1 ∨ (t · K_2)` is
half-connected iff `t = 1` (`K_3`). -/
theorem friendship_half_iff (t : ℕ) :
    IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 1)) t) ↔ t = 1 := by
  unfold IsHalfConnected
  rw [friendship_connectingCount t, joinMatching_edge_card, top_edge_card]
  have he : 1 * (1 - 1) / 2 + t * (2 * 1 + 1) = 3 * t := by omega
  rw [he, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']
  constructor
  · intro h
    have hinj := Nat.pow_right_injective (by decide : 1 < 2) h
    omega
  · rintro rfl; decide

/-- Exact connected spanning subgraph count of `K_2 ∨ (t · K_2)`:
`C(K_2 ∨ t K_2) = 2 * 24 ^ t - 10 ^ t`. -/
theorem k2_matching_connectingCount (t : ℕ) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 2)) t) : ℤ) =
      2 * 24 ^ t - 10 ^ t := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by decide : 1 ≤ 2)]
  let s1 : Multiset ℕ := {2}
  let s2 : Multiset ℕ := {1, 1}
  have hsh : shapes 2 = {s1, s2} := by
    ext lam
    simp only [mem_shapes_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsum, hpos⟩
      have hle2 : ∀ x ∈ lam, x ≤ 2 := fun x hx => (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
      let c1 := lam.count 1; let c2 := lam.count 2
      have hrep : lam = Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
        ext x; simp only [Multiset.count_add, Multiset.count_replicate]
        by_cases h1 : x = 1; · subst h1; simp [c1]
        by_cases h2 : x = 2; · subst h2; simp [c2]
        simp only [Ne.symm h1, Ne.symm h2, ↓reduceIte, add_zero]
        by_contra hne
        have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
        have := hpos x hx; have := hle2 x hx; omega
      have hcs : 2 * c2 + c1 = 2 := by
        have hs := congrArg Multiset.sum hrep
        simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
        omega
      rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
      · right; rw [hrep, h2, show c1 = 2 by omega]; rfl
      · left; rw [hrep, h2, show c1 = 0 by omega]; rfl
    · rintro (rfl | rfl) <;> simp [s1, s2]
  have hc1 : shapeCount 2 s1 = 1 := by
    have hm := shapeCount_mul_denom (r := 2) s1 (by simp [s1]) (by simp [s1])
    have hd : shapeDenom s1 = 2 := by unfold shapeDenom s1; simp [Nat.factorial]
    rw [hd] at hm; norm_num [Nat.factorial] at hm; omega
  have hc2 : shapeCount 2 s2 = 1 := by
    have hm := shapeCount_mul_denom (r := 2) s2 (by simp [s2]) (by simp [s2])
    have hd : shapeDenom s2 = 2 := by unfold shapeDenom s2; simp [Nat.factorial]
    rw [hd] at hm; norm_num [Nat.factorial] at hm; omega
  rw [hsh, sum_insert (by intro h; rw [mem_singleton] at h; have := congrArg Multiset.card h; simp [s1, s2] at this),
    sum_singleton]
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2
  rw [hc1, hc2]
  norm_num [s1, s2, Nat.factorial]
  ring

/-- Complete classification of `K_2 ∨ (t · K_2)`: half-connected iff `t = 0` (`K_2`). -/
theorem k2_matching_half_iff (t : ℕ) :
    IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 2)) t) ↔ t = 0 := by
  constructor
  · intro hhalf
    by_contra ht0
    have ht1 : 1 ≤ t := by omega
    have hzc : (2 : ℤ) * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 2)) t) : ℤ) =
        (2 : ℤ) ^ (1 + 5 * t) := by
      have he : (joinMatching (⊤ : SimpleGraph (Fin 2)) t).edgeSet.ncard = 1 + 5 * t := by
        rw [joinMatching_edge_card, top_edge_card]; omega
      unfold IsHalfConnected at hhalf; rw [he] at hhalf; exact_mod_cast hhalf
    rw [k2_matching_connectingCount t] at hzc
    have hfac : (2 : ℤ) * (2 * 24 ^ t - 10 ^ t) =
        (2 : ℤ) ^ (t + 1) * (2 * 12 ^ t - 5 ^ t) := by
      rw [show (24 : ℤ) = 2 * 12 by norm_num, show (10 : ℤ) = 2 * 5 by norm_num,
        mul_pow, mul_pow, pow_succ']
      ring
    have hrhs : (2 : ℤ) ^ (1 + 5 * t) = (2 : ℤ) ^ (t + 1) * (2 : ℤ) ^ (4 * t) := by
      rw [← pow_add]; congr 1; omega
    rw [hfac, hrhs] at hzc
    have hcancel : 2 * (12 : ℤ) ^ t - (5 : ℤ) ^ t = (2 : ℤ) ^ (4 * t) :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hzc
    have h2dvd : (2 : ℤ) ∣ (5 : ℤ) ^ t := by
      have h1 : (2 : ℤ) ∣ (2 : ℤ) ^ (4 * t) := dvd_pow_self 2 (by omega)
      have h2 : (2 : ℤ) ∣ 2 * (12 : ℤ) ^ t := dvd_mul_right _ _
      have := dvd_sub h2 h1
      rwa [show 2 * (12 : ℤ) ^ t - (2 : ℤ) ^ (4 * t) = (5 : ℤ) ^ t by linarith] at this
    have hodd : (5 : ℤ) ^ t % 2 = 1 := by
      have hpow : ∀ m : ℕ, (5 : ℤ) ^ m % 2 = 1 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      exact hpow t
    omega
  · rintro rfl
    have he : (joinMatching (⊤ : SimpleGraph (Fin 2)) 0).edgeSet.ncard = 1 := by
      rw [joinMatching_edge_card, top_edge_card]
    have hc : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 2)) 0) : ℤ) = 1 := by
      rw [k2_matching_connectingCount 0]; norm_num
    unfold IsHalfConnected; rw [he]; omega

/-- Exact connected spanning subgraph count of `K_3 ∨ (t · K_2)`:
`C(K_3 ∨ t K_2) = 8 * 112 ^ t - 6 * 34 ^ t + 2 * 18 ^ t`. -/
theorem k3_matching_connectingCount (t : ℕ) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 3)) t) : ℤ) =
      8 * 112 ^ t - 6 * 34 ^ t + 2 * 18 ^ t := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by decide : 1 ≤ 3)]
  let s1 : Multiset ℕ := {3}
  let s2 : Multiset ℕ := {2, 1}
  let s3 : Multiset ℕ := {1, 1, 1}
  have hsh : shapes 3 = {s1, s2, s3} := by
    ext lam
    simp only [mem_shapes_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsum, hpos⟩
      have hle3 : ∀ x ∈ lam, x ≤ 3 := fun x hx => (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
      let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3
      have hrep : lam = Multiset.replicate c3 3 + Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
        ext x; simp only [Multiset.count_add, Multiset.count_replicate]
        by_cases h1 : x = 1; · subst h1; simp [c1]
        by_cases h2 : x = 2; · subst h2; simp [c2]
        by_cases h3 : x = 3; · subst h3; simp [c3]
        simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
        by_contra hne
        have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
        have := hpos x hx; have := hle3 x hx; omega
      have hcs : 3 * c3 + 2 * c2 + c1 = 3 := by
        have hs := congrArg Multiset.sum hrep
        simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
        omega
      rcases (show c3 = 0 ∨ c3 = 1 by omega) with h3 | h3
      · rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
        · right; right; rw [hrep, h3, h2, show c1 = 3 by omega]; rfl
        · right; left; rw [hrep, h3, h2, show c1 = 1 by omega]; rfl
      · left; rw [hrep, h3, show c2 = 0 by omega, show c1 = 0 by omega]; rfl
    · rintro (rfl | rfl | rfl) <;> simp [s1, s2, s3]
  have hc1 : shapeCount 3 s1 = 1 := by
    have hm := shapeCount_mul_denom (r := 3) s1 (by simp [s1]) (by simp [s1])
    have hd : shapeDenom s1 = 6 := by unfold shapeDenom s1; simp [Nat.factorial]
    rw [hd] at hm; norm_num [Nat.factorial] at hm; omega
  have hc2 : shapeCount 3 s2 = 3 := by
    have hm := shapeCount_mul_denom (r := 3) s2 (by simp [s2]) (by simp [s2])
    have hd : shapeDenom s2 = 2 := by unfold shapeDenom s2; simp [Nat.factorial]
    rw [hd] at hm; norm_num [Nat.factorial] at hm; omega
  have hc3 : shapeCount 3 s3 = 1 := by
    have hm := shapeCount_mul_denom (r := 3) s3 (by simp [s3]) (by simp [s3])
    have hd : shapeDenom s3 = 6 := by unfold shapeDenom s3; simp [Nat.factorial]
    rw [hd] at hm; norm_num [Nat.factorial] at hm; omega
  have hmne : ∀ a b : Multiset ℕ, a.card ≠ b.card → a ≠ b := fun _ _ h he => h (by rw [he])
  rw [hsh,
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s1, s2, s3]) h),
    sum_insert (by intro h; rw [mem_singleton] at h; exact hmne _ _ (by simp [s2, s3]) h),
    sum_singleton]
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2
  rw [hc1, hc2, hc3]
  norm_num [s1, s2, s3, Nat.factorial]
  ring

/-- Complete classification of `K_3 ∨ (t · K_2)`: half-connected iff `t = 0` (`K_3`). -/
theorem k3_matching_half_iff (t : ℕ) :
    IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 3)) t) ↔ t = 0 := by
  constructor
  · intro hhalf
    by_contra ht0
    have ht1 : 1 ≤ t := by omega
    have hzc : (2 : ℤ) * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 3)) t) : ℤ) =
        (2 : ℤ) ^ (3 + 7 * t) := by
      have he : (joinMatching (⊤ : SimpleGraph (Fin 3)) t).edgeSet.ncard = 3 + 7 * t := by
        rw [joinMatching_edge_card, top_edge_card]; omega
      unfold IsHalfConnected at hhalf; rw [he] at hhalf; exact_mod_cast hhalf
    rw [k3_matching_connectingCount t] at hzc
    have hfac : (2 : ℤ) * (8 * 112 ^ t - 6 * 34 ^ t + 2 * 18 ^ t) =
        (2 : ℤ) ^ (t + 1) * (8 * 56 ^ t - 6 * 17 ^ t + 2 * 9 ^ t) := by
      rw [show (112 : ℤ) = 2 * 56 by norm_num, show (34 : ℤ) = 2 * 17 by norm_num,
        show (18 : ℤ) = 2 * 9 by norm_num, mul_pow, mul_pow, mul_pow, pow_succ']
      ring
    have hrhs : (2 : ℤ) ^ (3 + 7 * t) = (2 : ℤ) ^ (t + 1) * (2 : ℤ) ^ (2 + 6 * t) := by
      rw [← pow_add]; congr 1; omega
    rw [hfac, hrhs] at hzc
    have hcancel : 8 * (56 : ℤ) ^ t - 6 * (17 : ℤ) ^ t + 2 * (9 : ℤ) ^ t =
        (2 : ℤ) ^ (2 + 6 * t) :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hzc
    have h8rhs : (8 : ℤ) ∣ (2 : ℤ) ^ (2 + 6 * t) := by
      rw [show 2 + 6 * t = 3 + (6 * t - 1) by omega, pow_add]
      exact ⟨(2 : ℤ) ^ (6 * t - 1), by ring⟩
    have h17 : (17 : ℤ) ^ t % 8 = 1 := by
      have hpow : ∀ m : ℕ, (17 : ℤ) ^ m % 8 = 1 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      exact hpow t
    have h9 : (9 : ℤ) ^ t % 8 = 1 := by
      have hpow : ∀ m : ℕ, (9 : ℤ) ^ m % 8 = 1 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      exact hpow t
    have hmod8 : (8 * (56 : ℤ) ^ t - 6 * (17 : ℤ) ^ t + 2 * (9 : ℤ) ^ t) % 8 = 4 := by
      have h1 : (8 * (56 : ℤ) ^ t) % 8 = 0 := Int.mul_emod_right 8 _
      have h2 : (6 * (17 : ℤ) ^ t) % 8 = 6 := by rw [Int.mul_emod, h17]; norm_num
      have h3 : (2 * (9 : ℤ) ^ t) % 8 = 2 := by rw [Int.mul_emod, h9]; norm_num
      omega
    rw [hcancel] at hmod8
    obtain ⟨q, hq⟩ := h8rhs
    omega
  · rintro rfl
    have he : (joinMatching (⊤ : SimpleGraph (Fin 3)) 0).edgeSet.ncard = 3 := by
      rw [joinMatching_edge_card, top_edge_card]
    have hc : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 3)) 0) : ℤ) = 4 := by
      rw [k3_matching_connectingCount 0]; norm_num
    unfold IsHalfConnected; rw [he]; omega

/-! ### Part 2: Vanishing of all non-A shapes modulo `2 ^ (t + minVal r + 2)` -/

lemma minVal_add_two_le_r {r : ℕ} (hr : 3 ≤ r) : minVal r + 2 ≤ r := by
  have hcb := cost_add_bitSum r
  unfold minVal
  by_cases hev : Even r
  · rw [if_pos hev]
    have hbp := bitSum_pos (show 0 < r by omega)
    have hcost : 1 ≤ cost r := by
      obtain ⟨u, rfl⟩ := hev
      rw [show u + u = 2 * u by omega]
      cases u with
      | zero => omega
      | succ u => rw [cost_even]; omega
    omega
  · rw [if_neg hev]
    have hodd : Odd r := Nat.not_even_iff_odd.mp hev
    have h2 : 2 ≤ bitSum r := bitSum_ge_two_of_odd_ge_three hodd hr
    omega

private lemma bitSum_four_mul_add_two_eq' (u : ℕ) :
    bitSum (4 * u + 2) = bitSum (4 * u + 1) := by
  rw [show 4 * u + 2 = 2 * (2 * u + 1) by omega, bitSum_even,
    show 4 * u + 1 = 2 * (2 * u) + 1 by omega, bitSum_odd,
    bitSum_odd, bitSum_even]

lemma shapeTermK2_dvd_of_card_01_mod4 {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (h01 : lam.card % 4 = 0 ∨ lam.card % 4 = 1) :
    (2 : ℤ) ^ (t + minVal r + 2) ∣ shapeTermK2 r t lam := by
  have ⟨_, hpos⟩ := mem_shapes_iff.mp hlam
  have hd4 : 4 ∣ shapeWeightK2 lam := (shapeWeightK2_mod_four lam hpos).1 h01
  have hpow : 2 ^ (2 * t) ∣ (shapeWeightK2 lam) ^ t := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by simpa using hd4) t
  have hle := minVal_add_two_le_r hr
  have hpow2 : 2 ^ (t + minVal r + 2) ∣ (shapeWeightK2 lam) ^ t :=
    (Nat.pow_dvd_pow 2 (by omega : t + minVal r + 2 ≤ 2 * t)).trans hpow
  have hpow_z : (2 : ℤ) ^ (t + minVal r + 2) ∣ ((shapeWeightK2 lam : ℤ) ^ t) := by
    exact_mod_cast hpow2
  unfold shapeTermK2
  exact dvd_mul_of_dvd_right hpow_z _

lemma shapeTermK2_dvd_of_ge3_mod4 {r t : ℕ} (hr : 3 ≤ r)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (h23 : lam.card % 4 = 2 ∨ lam.card % 4 = 3)
    (h3 : ∃ x ∈ lam, 3 ≤ x) :
    (2 : ℤ) ^ (t + minVal r + 2) ∣ shapeTermK2 r t lam := by
  have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
  have hw_mod4 := (shapeWeightK2_mod_four lam hpos).2 h23
  have hw_even : 2 ∣ shapeWeightK2 lam := ⟨shapeWeightK2 lam / 2, by omega⟩
  have hwt : 2 ^ t ∣ (shapeWeightK2 lam) ^ t := pow_dvd_pow_of_dvd hw_even t
  obtain ⟨x0, hx0, hx3⟩ := h3
  have hex2 : r + 2 ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
    simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
    have h1 := block_excess_ge_two x0 hx3
    have h2 : rest.sum ≤ (rest.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
      have hpos_rest : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
      clear hx0 hx3 hsum h1 hlam h23 hw_mod4 hw_even hwt hpos
      induction rest using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.sum_cons, Multiset.map_cons]
        have ha := block_excess_nonneg a (hpos_rest a (Multiset.mem_cons_self _ _))
        have hs := ih (fun y hy => hpos_rest y (Multiset.mem_cons_of_mem hy))
        omega
    omega
  have hkey := v2_shape_coeff (by omega) lam hsum hpos
  change v2 (shapeCoeff r lam) + bitSum r + bitSum (lam.card - 1) = _ at hkey
  have hsub : bitSum lam.card ≤ ∑ u ∈ lam.toFinset, bitSum (lam.count u) := by
    rw [← Multiset.toFinset_sum_count_eq lam]
    exact bitSum_finset_sum_le lam.toFinset (fun u => lam.count u)
  have hcard_bs : bitSum (lam.card - 1) ≤ bitSum lam.card := by
    rcases h23 with h2 | h3c
    · obtain ⟨u, hu⟩ : ∃ u, lam.card = 4 * u + 2 := ⟨lam.card / 4, by omega⟩
      rw [hu, show 4 * u + 2 - 1 = 4 * u + 1 by omega, bitSum_four_mul_add_two_eq']
    · obtain ⟨u, hu⟩ : ∃ u, lam.card = 4 * u + 3 := ⟨lam.card / 4, by omega⟩
      rw [hu, show 4 * u + 3 - 1 = 2 * (2 * u + 1) by omega,
        show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega,
        bitSum_odd (2 * u + 1), bitSum_even (2 * u + 1)]
      omega
  have hrc := cost_add_bitSum r
  have hcost_pos : 1 ≤ cost r := by
    have hbs_le : ∀ m : ℕ, bitSum m ≤ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rcases m with _ | m
        · simp [bitSum]
        · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · have h2k : m + 1 = 2 * k := by omega
            rw [h2k, bitSum_even]; have := ih k (by omega); omega
          · rw [hk, bitSum_odd]; have := ih k (by omega); omega
    have hne0 : r ≥ 3 := by
      obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
      simp only [Multiset.sum_cons] at hsum; omega
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2k : r = 2 * k := by omega
      have hbk : bitSum r = bitSum k := by rw [h2k, bitSum_even]
      have := hbs_le k; omega
    · have hbk : bitSum r = bitSum k + 1 := by rw [hk, bitSum_odd]; omega
      have := hbs_le k; omega
  have hv_le : minVal r + 2 ≤ v2 (shapeCoeff r lam) := by
    rcases Nat.even_or_odd r with hrev | hrodd
    · unfold minVal; rw [if_pos hrev]; omega
    · unfold minVal; rw [if_neg (Nat.not_even_iff_odd.mpr hrodd), Nat.sub_zero]
      rcases h23 with h2 | h3c
      · by_cases hcnt : 2 ≤ lam.count x0
        · obtain ⟨rest1, rfl⟩ := Multiset.exists_cons_of_mem hx0
          simp only [Multiset.count_cons_self] at hcnt
          have hx0_2 : x0 ∈ rest1 := Multiset.count_pos.mp (by omega)
          obtain ⟨rest2, rfl⟩ := Multiset.exists_cons_of_mem hx0_2
          have hex4 : r + 4 ≤ ((x0 ::ₘ x0 ::ₘ rest2).map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
            simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
            have h1 := block_excess_ge_two x0 hx3
            have h2' : rest2.sum ≤ (rest2.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
              have hp2 : ∀ y ∈ rest2, 0 < y :=
                fun y hy => hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
              clear hx0 hx0_2 hcnt hx3 hsum h1 hlam h2 hw_mod4 hw_even hwt hpos hkey hsub hcard_bs hex2
              induction rest2 using Multiset.induction_on with
              | empty => simp
              | cons a s ih =>
                simp only [Multiset.sum_cons, Multiset.map_cons]
                have ha := block_excess_nonneg a (hp2 a (Multiset.mem_cons_self _ _))
                have hs := ih (fun y hy => hp2 y (Multiset.mem_cons_of_mem hy))
                omega
            omega
          omega
        · have hcnt1 : lam.count x0 = 1 := by
            have := Multiset.count_pos.mpr hx0; omega
          obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
          simp only [Multiset.count_cons_self] at hcnt1
          have hx0_not : x0 ∉ rest := by
            intro hmem; have := Multiset.count_pos.mpr hmem; omega
          have htf : (x0 ::ₘ rest).toFinset = insert x0 rest.toFinset := by
            ext y; simp
          have hx0_not_tf : x0 ∉ rest.toFinset := by simpa using hx0_not
          have hsum_gt : bitSum ((x0 ::ₘ rest).card - 1) + 1 ≤
              ∑ u ∈ (x0 ::ₘ rest).toFinset, bitSum ((x0 ::ₘ rest).count u) := by
            rw [htf, sum_insert hx0_not_tf, Multiset.count_cons_self, show rest.count x0 = 0 by
              exact Multiset.count_eq_zero.mpr hx0_not]
            have hrest_eq : ∑ u ∈ rest.toFinset, bitSum ((x0 ::ₘ rest).count u) =
                ∑ u ∈ rest.toFinset, bitSum (rest.count u) := by
              refine sum_congr rfl fun u hu => ?_
              have hne : u ≠ x0 := fun h => hx0_not_tf (h ▸ hu)
              rw [Multiset.count_cons_of_ne hne]
            rw [hrest_eq, Multiset.card_cons, Nat.add_sub_cancel]
            have hle_r : bitSum rest.card ≤ ∑ u ∈ rest.toFinset, bitSum (rest.count u) := by
              rw [← Multiset.toFinset_sum_count_eq rest]
              exact bitSum_finset_sum_le rest.toFinset (fun u => rest.count u)
            have hb1 : bitSum (0 + 1) = 1 := by
              rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by omega, bitSum_odd]; simp [bitSum]
            omega
          omega
      · obtain ⟨u, hu⟩ : ∃ u, lam.card = 4 * u + 3 := ⟨lam.card / 4, by omega⟩
        have hstrict : bitSum (lam.card - 1) + 1 = bitSum lam.card := by
          rw [hu, show 4 * u + 3 - 1 = 2 * (2 * u + 1) by omega,
            show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega,
            bitSum_odd (2 * u + 1), bitSum_even (2 * u + 1)]
          omega
        omega
  have hd_c : 2 ^ (minVal r + 2) ∣ shapeCoeff r lam :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (shapeCoeff_ne_zero lam hsum hpos)).mpr hv_le
  have hprod : 2 ^ (t + minVal r + 2) ∣ shapeCoeff r lam * (shapeWeightK2 lam) ^ t := by
    rw [show t + minVal r + 2 = (minVal r + 2) + t by omega, pow_add]
    exact mul_dvd_mul hd_c hwt
  have hprod_z : (2 : ℤ) ^ (t + minVal r + 2) ∣ ((shapeCoeff r lam * (shapeWeightK2 lam) ^ t : ℕ) : ℤ) := by
    exact_mod_cast hprod
  unfold shapeTermK2
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (by simpa [Nat.cast_mul, Nat.cast_pow] using hprod_z) _

lemma shapeTermK2_outside_A_vanishes_mod4 {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (hnotA : ∀ a, lam = shapeA r a → (r - a) % 4 ≠ 2 ∧ (r - a) % 4 ≠ 3) :
    (2 : ℤ) ^ (t + minVal r + 2) ∣ shapeTermK2 r t lam := by
  by_cases h01 : lam.card % 4 = 0 ∨ lam.card % 4 = 1
  · exact shapeTermK2_dvd_of_card_01_mod4 hr ht hlam h01
  · have h23 : lam.card % 4 = 2 ∨ lam.card % 4 = 3 := by omega
    by_cases h3 : ∃ x ∈ lam, 3 ≤ x
    · exact shapeTermK2_dvd_of_ge3_mod4 hr hlam h23 h3
    · have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
      have hall12 : ∀ x ∈ lam, x = 1 ∨ x = 2 := fun x hx => by
        have := hpos x hx
        have : x < 3 := by by_contra hge; exact h3 ⟨x, hx, by omega⟩
        omega
      let c1 := lam.count 1
      let c2 := lam.count 2
      have hlam_eq : lam = shapeA r c2 := by
        have hrep : lam = Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
          ext x
          simp only [Multiset.count_add, Multiset.count_replicate]
          by_cases hx1 : x = 1; · subst hx1; simp [c1]
          by_cases hx2 : x = 2; · subst hx2; simp [c2]
          simp only [Ne.symm hx1, Ne.symm hx2, ↓reduceIte, add_zero]
          by_contra hne
          rcases hall12 x (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)) with rfl | rfl <;>
            contradiction
        have hsum_c : 2 * c2 + c1 = r := by
          have hs := congrArg Multiset.sum hrep
          simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
          omega
        rw [hrep, show c1 = r - 2 * c2 by omega]; rfl
      have hcard_eq : lam.card = r - c2 := by
        rw [hlam_eq]
        unfold shapeA
        have h2c2 : 2 * c2 ≤ r := by
          have := congrArg Multiset.sum hlam_eq
          unfold shapeA at this
          simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          omega
        simp only [Multiset.card_add, Multiset.card_replicate]
        omega
      have hbad := hnotA c2 hlam_eq
      rw [← hcard_eq] at hbad
      omega

private lemma connectingCount_joinMatching_mod4_A {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      ∑ a ∈ idxA23 r, shapeTermK2 r t (shapeA r a) [ZMOD (2 : ℤ) ^ (t + minVal r + 2)] := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by omega)]
  have hsub : (idxA23 r).image (shapeA r) ⊆ shapes r := by
    intro lam hlam
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hlam
    exact shapeA_mem_shapes_of_idxA23 ha
  have hsplit : ∑ lam ∈ shapes r, shapeTermK2 r t lam =
      (∑ lam ∈ (idxA23 r).image (shapeA r), shapeTermK2 r t lam) +
        ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
  have hdvd_rest : (2 : ℤ) ^ (t + minVal r + 2) ∣
      ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
    refine dvd_sum fun lam hmem => ?_
    have ⟨hs, hnot⟩ := mem_sdiff.mp hmem
    refine shapeTermK2_outside_A_vanishes_mod4 hr ht hs fun a ha => ?_
    have hlt : a < r / 2 + 1 := by
      have ⟨hsum, _⟩ := mem_shapes_iff.mp hs
      have := congrArg Multiset.sum ha
      unfold shapeA at this
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      omega
    constructor <;> intro hmod <;> apply hnot
    · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inl hmod⟩, ha.symm⟩
    · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inr hmod⟩, ha.symm⟩
  rw [hsplit, sum_image (fun x _ y _ h => shapeA_inj_local r h), Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := hdvd_rest
  exact ⟨-q, by linarith⟩

/-! ### Part 3: 8-state Pascal recurrence and exact mod-4 evaluation of A-shapes -/

/-- `S_j(r) = ∑_{n ≤ r, n % 8 = j} C(n, r - n)`. -/
def pascalMod8 (j r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = j), n.choose (r - n)

/-- Exact 1-step Pascal recurrence: `S_j(r + 2) = S_{(j + 7) % 8}(r + 1) + S_{(j + 7) % 8}(r)`. -/
theorem pascalMod8_rec (j r : ℕ) (hj : j < 8) :
    pascalMod8 j (r + 2) = pascalMod8 ((j + 7) % 8) (r + 1) + pascalMod8 ((j + 7) % 8) r := by
  unfold pascalMod8
  let j' := (j + 7) % 8
  -- Reindex n ∈ [0, r+2] with n%8=j via n = m+1 (n=0 contributes C(0, r+2)=0)
  have hshift :
      (∑ n ∈ (range (r + 3)).filter (fun n => n % 8 = j), n.choose (r + 2 - n)) =
      ∑ m ∈ (range (r + 2)).filter (fun m => m % 8 = j'), (m + 1).choose (r + 1 - m) := by
    let T1 := (range (r + 3)).filter (fun n => n % 8 = j)
    let T2 := (range (r + 2)).filter (fun m => m % 8 = j')
    have himg : T2.image (fun m => m + 1) ⊆ T1 := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      have hm_lt := mem_range.mp (mem_filter.mp hm).1
      have hm_mod := (mem_filter.mp hm).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    have hzero : ∀ n ∈ T1, n ∉ T2.image (fun m => m + 1) → n.choose (r + 2 - n) = 0 := by
      intro n hn hnot
      have hn_lt := mem_range.mp (mem_filter.mp hn).1
      have hn_mod := (mem_filter.mp hn).2
      cases n with
      | zero => exact Nat.choose_eq_zero_of_lt (by omega)
      | succ m =>
        exfalso; apply hnot
        exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, rfl⟩
    rw [← sum_subset himg hzero, sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine sum_congr rfl fun m _ => ?_
    congr 1; omega
  rw [hshift]
  -- Split off m = r + 1 from range (r + 2)
  have hrange : (range (r + 2)).filter (fun m => m % 8 = j') =
      (if (r + 1) % 8 = j' then insert (r + 1) ((range (r + 1)).filter (fun m => m % 8 = j'))
       else (range (r + 1)).filter (fun m => m % 8 = j')) := by
    ext m
    split_ifs with hmod
    · simp only [mem_filter, mem_range, mem_insert]
      constructor
      · intro ⟨hlt, hm⟩
        by_cases he : m = r + 1
        · exact Or.inl he
        · exact Or.inr ⟨by omega, hm⟩
      · rintro (rfl | ⟨hlt, hm⟩)
        · exact ⟨by omega, hmod⟩
        · exact ⟨by omega, hm⟩
    · simp only [mem_filter, mem_range]
      constructor
      · intro ⟨hlt, hm⟩
        have : m ≠ r + 1 := fun h => hmod (h ▸ hm)
        exact ⟨by omega, hm⟩
      · intro ⟨hlt, hm⟩; exact ⟨by omega, hm⟩
  have hnotmem : r + 1 ∉ (range (r + 1)).filter (fun m => m % 8 = j') := by
    simp [mem_filter, mem_range]
  have hpas : ∀ m ∈ (range (r + 1)).filter (fun m => m % 8 = j'),
      (m + 1).choose (r + 1 - m) = m.choose (r + 1 - m) + m.choose (r - m) := by
    intro m hm
    have hm_le : m ≤ r := by have := mem_range.mp (mem_filter.mp hm).1; omega
    have hsub : r + 1 - m = (r - m) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ m (r - m), Nat.succ_eq_add_one]
    omega
  rw [hrange]
  split_ifs with hmod
  · rw [sum_insert hnotmem, sum_insert hnotmem, sum_congr rfl hpas, sum_add_distrib]
    simp only [Nat.sub_self, Nat.choose_zero_right]
    ring
  · rw [sum_congr rfl hpas, sum_add_distrib]

private lemma shapeWeight_shapeA {r a : ℕ} (ha : 2 * a ≤ r) :
    shapeWeight (shapeA r a) = r + a := by
  unfold shapeWeight shapeA
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul]
  norm_num
  omega

private lemma shapeWeight2_shapeA {r a : ℕ} (ha : 2 * a ≤ r) :
    shapeWeight2 (shapeA r a) = 3 * r + 9 * a := by
  unfold shapeWeight2 shapeA
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul]
  norm_num
  omega

private lemma shapeWeightK2_shapeA {r a : ℕ} (ha : 2 * a ≤ r) :
    shapeWeightK2 (shapeA r a) = (r + a) ^ 2 + (3 * r + 9 * a) := by
  unfold shapeWeightK2
  rw [shapeWeight_shapeA ha, shapeWeight2_shapeA ha]

private lemma shapeWeightK2_shapeA_half_mod4 {r a : ℕ} (ha : 2 * a ≤ r) :
    let n := r - a
    ((n % 4 = 2) → (shapeWeightK2 (shapeA r a) / 2) % 4 = (if n % 8 = 2 then 1 else 3)) ∧
    ((n % 4 = 3 ∧ Odd r) → (shapeWeightK2 (shapeA r a) / 2) % 4 = (if n % 8 = 3 then 1 else 3)) := by
  intro n
  have hwk : shapeWeightK2 (shapeA r a) = (r + a) ^ 2 + (3 * r + 9 * a) := shapeWeightK2_shapeA ha
  have hr_eq : r + a = 2 * r - n := by omega
  have hw_alg : (shapeWeightK2 (shapeA r a) : ℤ) =
      4 * (r : ℤ) * ((r : ℤ) - (n : ℤ) + 3) + (n : ℤ) * ((n : ℤ) - 9) := by
    rw [hwk]; push_cast
    have ha_z : (a : ℤ) = (r : ℤ) - (n : ℤ) := by omega
    rw [ha_z]; ring
  constructor
  · intro hn2
    have hpar_r : (2 : ℤ) ∣ (r : ℤ) * ((r : ℤ) - (n : ℤ) + 3) := by
      rcases Nat.even_or_odd r with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨(u : ℤ) * ((r : ℤ) - (n : ℤ) + 3), by push_cast [hu]; ring⟩
      · have hn_even : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
        exact ⟨(r : ℤ) * ((u : ℤ) - ((n / 2 : ℕ) : ℤ) + 2), by
          have hr_z : (r : ℤ) = 2 * (u : ℤ) + 1 := by omega
          rw [hn_even, hr_z]; ring⟩
    obtain ⟨q, hq⟩ := hpar_r
    have hdiv8 : (shapeWeightK2 (shapeA r a) : ℤ) = 8 * q + (n : ℤ) * ((n : ℤ) - 9) := by
      rw [hw_alg, mul_assoc, hq]; ring
    by_cases h8 : n % 8 = 2
    · rw [if_pos h8]
      obtain ⟨b, hb⟩ : ∃ b : ℕ, n = 8 * b + 2 := ⟨n / 8, by omega⟩
      have hn_z : (n : ℤ) = 8 * (b : ℤ) + 2 := by omega
      rw [hn_z] at hdiv8
      have hmod8 : (shapeWeightK2 (shapeA r a) : ℤ) = 8 * (q + 8 * (b : ℤ) ^ 2 - 5 * (b : ℤ) - 2) + 2 := by
        linarith
      omega
    · rw [if_neg h8]
      obtain ⟨b, hb⟩ : ∃ b : ℕ, n = 8 * b + 6 := ⟨n / 8, by omega⟩
      have hn_z : (n : ℤ) = 8 * (b : ℤ) + 6 := by omega
      rw [hn_z] at hdiv8
      have hmod8 : (shapeWeightK2 (shapeA r a) : ℤ) = 8 * (q + 8 * (b : ℤ) ^ 2 + 3 * (b : ℤ) - 3) + 6 := by
        linarith
      omega
  · rintro ⟨hn3, ⟨u, hu⟩⟩
    have hr_z : (r : ℤ) = 2 * (u : ℤ) + 1 := by omega
    by_cases h8 : n % 8 = 3
    · rw [if_pos h8]
      obtain ⟨b, hb⟩ : ∃ b : ℕ, n = 8 * b + 3 := ⟨n / 8, by omega⟩
      have hn_z : (n : ℤ) = 8 * (b : ℤ) + 3 := by omega
      rw [hr_z, hn_z] at hw_alg
      have hmod8 : (shapeWeightK2 (shapeA r a) : ℤ) =
          8 * (2 * (u : ℤ) ^ 2 + 2 * (u : ℤ) - 8 * (u : ℤ) * (b : ℤ) - 7 * (b : ℤ) +
            8 * (b : ℤ) ^ 2 - 2) + 2 := by rw [hw_alg]; ring
      omega
    · rw [if_neg h8]
      obtain ⟨b, hb⟩ : ∃ b : ℕ, n = 8 * b + 7 := ⟨n / 8, by omega⟩
      have hn_z : (n : ℤ) = 8 * (b : ℤ) + 7 := by omega
      rw [hr_z, hn_z] at hw_alg
      have hmod8 : (shapeWeightK2 (shapeA r a) : ℤ) =
          8 * (2 * (u : ℤ) ^ 2 - 2 * (u : ℤ) - 8 * (u : ℤ) * (b : ℤ) + (b : ℤ) +
            8 * (b : ℤ) ^ 2 - 4) + 6 := by rw [hw_alg]; ring
      omega

private lemma odd_sq_mod8 (k : ℤ) (hk : ∃ u : ℤ, k = 2 * u + 1) : k ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨u, rfl⟩ := hk
  rw [Int.modEq_iff_dvd]
  have hpar : ∃ q : ℤ, u * (u + 1) = 2 * q := by
    rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a * (2 * a + 1), by rw [ha]; ring⟩
    · exact ⟨(2 * a + 1) * (a + 1), by rw [ha]; ring⟩
  obtain ⟨q, hq⟩ := hpar
  refine ⟨-q, ?_⟩
  have h1 : 1 - (2 * u + 1) ^ 2 = -4 * (u * (u + 1)) := by ring
  rw [h1, hq]; ring

private lemma finset_sum_modEq {α : Type*} (s : Finset α) {f g : α → ℤ} {m : ℤ}
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD m]) :
    (∑ a ∈ s, f a) ≡ (∑ a ∈ s, g a) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma even_choose_odd_dvd (m u : ℕ) : 2 ∣ (2 * m).choose (2 * u + 1) := by
  cases m with
  | zero => simp
  | succ m' =>
    have h := Nat.add_one_mul_choose_eq (2 * m' + 1) (2 * u)
    have heq : (2 * (m' + 1)) * (2 * m' + 1).choose (2 * u) =
        (2 * (m' + 1)).choose (2 * u + 1) * (2 * u + 1) := by
      simpa only [show 2 * m' + 1 + 1 = 2 * (m' + 1) by omega] using h
    have h2 : 2 ∣ (2 * (m' + 1)).choose (2 * u + 1) * (2 * u + 1) := by
      rw [← heq]; exact ⟨(m' + 1) * (2 * m' + 1).choose (2 * u), by ring⟩
    have hcop : Nat.Coprime 2 (2 * u + 1) := Nat.coprime_two_left.mpr ⟨u, rfl⟩
    exact hcop.dvd_of_dvd_mul_right h2

private lemma odd_pow_mod4 (h : ℤ) (hh : ∃ u : ℤ, h = 2 * u + 1) (t : ℕ) :
    h ^ t ≡ (if Even t then 1 else h) [ZMOD 4] := by
  have hsq : h ^ 2 ≡ 1 [ZMOD 4] := (odd_sq_mod8 h hh).of_dvd (by decide : (4 : ℤ) ∣ 8)
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos ⟨m, rfl⟩, show m + m = 2 * m by omega, pow_mul]
    simpa using hsq.pow m
  · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨a, ha⟩; omega
    rw [if_neg hnot, pow_succ, pow_mul]
    simpa using (hsq.pow m).mul_right h

private lemma int_modEq_scale_pow {a b m : ℤ} (k : ℕ) (h : a ≡ b [ZMOD m]) :
    (2 : ℤ) ^ k * a ≡ (2 : ℤ) ^ k * b [ZMOD (2 : ℤ) ^ k * m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [← mul_sub, hq]; ring⟩

private lemma reindex_idxA23_sum (r : ℕ) (g : ℕ → ℤ) (hg : ∀ n, n < r - n → g n = 0) :
    (∑ a ∈ idxA23 r, g (r - a)) =
      ∑ n ∈ (range (r + 1)).filter (fun n => n % 4 = 2 ∨ n % 4 = 3), g n := by
  have hinj : ∀ a1 ∈ idxA23 r, ∀ a2 ∈ idxA23 r, r - a1 = r - a2 → a1 = a2 := by
    intro a1 h1 a2 h2 he
    have h1' := mem_range.mp (mem_filter.mp h1).1
    have h2' := mem_range.mp (mem_filter.mp h2).1
    omega
  rw [← Finset.sum_image (f := g) hinj]
  have hsub : (idxA23 r).image (fun a => r - a) ⊆
      (range (r + 1)).filter (fun n => n % 4 = 2 ∨ n % 4 = 3) := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp ha).2⟩
  refine Finset.sum_subset hsub fun n hn hnot => ?_
  have hn_le : n ≤ r := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h23 := (mem_filter.mp hn).2
  have hlt : n < r - n := by
    by_contra hge
    apply hnot
    refine mem_image.mpr ⟨r - n, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    have : r - (r - n) = n := by omega
    rwa [this]
  exact hg n hlt

private lemma sum_filter_mod4_split (r : ℕ) (f : ℕ → ℤ) :
    (∑ n ∈ (range (r + 1)).filter (fun n => n % 4 = 2 ∨ n % 4 = 3), f n) =
      (∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 2), f n) +
      (∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 6), f n) +
      (∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 3), f n) +
      (∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 7), f n) := by
  let S2 := (range (r + 1)).filter (fun n => n % 8 = 2)
  let S6 := (range (r + 1)).filter (fun n => n % 8 = 6)
  let S3 := (range (r + 1)).filter (fun n => n % 8 = 3)
  let S7 := (range (r + 1)).filter (fun n => n % 8 = 7)
  have heq : (range (r + 1)).filter (fun n => n % 4 = 2 ∨ n % 4 = 3) =
      ((S2 ∪ S6) ∪ S3) ∪ S7 := by
    ext n; simp only [S2, S6, S3, S7, mem_union, mem_filter, mem_range]; omega
  have hd26 : Disjoint S2 S6 := Finset.disjoint_left.mpr fun n h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd26_3 : Disjoint (S2 ∪ S6) S3 := Finset.disjoint_left.mpr fun n h1 h2 => by
    have h3 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hd263_7 : Disjoint ((S2 ∪ S6) ∪ S3) S7 := Finset.disjoint_left.mpr fun n h1 h2 => by
    have h7 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h12 | h3
    · rcases mem_union.mp h12 with h | h <;> (have := (mem_filter.mp h).2; omega)
    · have := (mem_filter.mp h3).2; omega
  rw [heq, sum_union hd263_7, sum_union hd26_3, sum_union hd26]

/-- Exact mod-4 congruence for `K_r ∨ (t · K_2)` when `r` is even (`r ≥ 4, t ≥ r`). -/
theorem matching_mod4_congr_even {r t : ℕ} (hr : 4 ≤ r) (hrev : Even r) (ht : r ≤ t) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) * (oddFact r : ℤ) *
        (if Even t then
          -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
         else
          -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ)))
      [ZMOD (2 : ℤ) ^ (t + minVal r + 2)] := by
  have hcost_ge : 1 ≤ cost r := by
    obtain ⟨m, rfl⟩ := hrev
    rw [show m + m = 2 * m by omega]
    cases m with | zero => omega | succ m => rw [cost_even]; omega
  have hmin_eq : minVal r = cost r - 1 := by unfold minVal; rw [if_pos hrev]
  have hA := connectingCount_joinMatching_mod4_A (by omega) ht
  let g : ℕ → ℤ := fun n =>
    (if n % 4 = 2 then
      (if Even t then -(if n % 8 = 2 then (1 : ℤ) else -1) else -1)
     else 2) * ((n.choose (r - n) : ℕ) : ℤ)
  have hterm : ∀ a ∈ idxA23 r,
      shapeTermK2 r t (shapeA r a) ≡
        (2 : ℤ) ^ (t + minVal r) * ((oddFact r : ℤ) * g (r - a))
        [ZMOD (2 : ℤ) ^ (t + minVal r + 2)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have h23 := (mem_filter.mp ha).2
    have ha2 : 2 * a ≤ r := by omega
    let n := r - a
    have hn_pos : 1 ≤ n := by omega
    have hsub_a : r - n = a := by omega
    have hcm := shapeCoeff_shapeA_mul ha2 hn_pos
    change shapeCoeff r (shapeA r a) * n = r.factorial * n.choose a at hcm
    rw [← pow_cost_mul_oddFact r, mul_assoc] at hcm
    have hposA : ∀ x ∈ shapeA r a, 0 < x := (mem_shapes_iff.mp (shapeA_mem_shapes_of_idxA23 ha)).2
    have hcard : (shapeA r a).card = n := by
      unfold shapeA; simp only [Multiset.card_add, Multiset.card_replicate]; omega
    have hw_mod4 := (shapeWeightK2_mod_four (shapeA r a) hposA).2 (by rwa [hcard])
    let h := shapeWeightK2 (shapeA r a) / 2
    have hw_eq2 : shapeWeightK2 (shapeA r a) = 2 * h := by omega
    have hh_odd : Odd h := ⟨h / 2, by omega⟩
    have hh_odd_z : ∃ u : ℤ, (h : ℤ) = 2 * u + 1 := by obtain ⟨u, hu⟩ := hh_odd; exact ⟨u, by omega⟩
    rcases h23 with hn2 | hn3
    · have hodd_k : Odd (n / 2) := ⟨n / 4, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have hcost_eq : 2 ^ cost r = 2 * 2 ^ minVal r := by rw [hmin_eq, ← pow_succ']; congr 1; omega
      have hcm' : shapeCoeff r (shapeA r a) * (n / 2) = 2 ^ minVal r * (oddFact r * n.choose a) := by
        rw [hcost_eq] at hcm
        have h2 : 2 * (shapeCoeff r (shapeA r a) * (n / 2)) =
            2 * (2 ^ minVal r * (oddFact r * n.choose a)) := by
          calc 2 * (shapeCoeff r (shapeA r a) * (n / 2)) = shapeCoeff r (shapeA r a) * (2 * (n / 2)) := by ring
            _ = shapeCoeff r (shapeA r a) * n := by rw [← hn_eq]
            _ = 2 * 2 ^ minVal r * (oddFact r * n.choose a) := hcm
            _ = 2 * (2 ^ minVal r * (oddFact r * n.choose a)) := by ring
        omega
      have hcop : Nat.Coprime (2 ^ minVal r) (n / 2) :=
        (Nat.coprime_two_left.mpr hodd_k).pow_left (minVal r)
      have hdvd_c : 2 ^ minVal r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm'⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ minVal r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ minVal r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqk : (q : ℤ) * ((n / 2 : ℕ) : ℤ) = (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) := by
        have hnat : q * (n / 2) = oddFact r * n.choose a :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (minVal r))
            (by calc 2 ^ minVal r * (q * (n / 2)) = (2 ^ minVal r * q) * (n / 2) := by ring
                  _ = shapeCoeff r (shapeA r a) * (n / 2) := by rw [← hcq]
                  _ = 2 ^ minVal r * (oddFact r * n.choose a) := hcm')
        exact_mod_cast hnat
      have hsign : (-1 : ℤ) ^ (n - 1) = -1 := by
        rw [show n - 1 = 2 * (n / 2 - 1) + 1 by omega]
        exact Odd.neg_one_pow ⟨n / 2 - 1, by omega⟩
      have hst : shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * (-(q : ℤ) * (h : ℤ) ^ t) := by
        unfold shapeTermK2
        conv_lhs => rw [hcard, hsign, hcq, hw_eq2]
        rw [Nat.cast_mul, Nat.cast_mul, mul_pow, pow_add]
        push_cast; ring
      have hh_mod4 : (h : ℤ) ≡ (if n % 8 = 2 then (1 : ℤ) else -1) [ZMOD 4] := by
        have hm := (shapeWeightK2_shapeA_half_mod4 ha2).1 hn2
        change h % 4 = _ at hm
        by_cases h8 : n % 8 = 2
        · rw [if_pos h8] at hm ⊢; rw [Int.modEq_iff_dvd]; exact ⟨-((h / 4 : ℕ) : ℤ), by omega⟩
        · rw [if_neg h8] at hm ⊢; rw [Int.modEq_iff_dvd]; exact ⟨-(((h / 4 : ℕ) + 1 : ℤ)), by omega⟩
      have hk_mod4 : ((n / 2 : ℕ) : ℤ) ≡ (if n % 8 = 2 then (1 : ℤ) else -1) [ZMOD 4] := by
        by_cases h8 : n % 8 = 2
        · rw [if_pos h8, Int.modEq_iff_dvd]; exact ⟨-(((n / 2) / 4 : ℕ) : ℤ), by omega⟩
        · rw [if_neg h8, Int.modEq_iff_dvd]; exact ⟨-((((n / 2) / 4 : ℕ) + 1 : ℤ)), by omega⟩
      have hq_mod4 : (q : ℤ) ≡ (if n % 8 = 2 then (1 : ℤ) else -1) *
          ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) [ZMOD 4] := by
        have h1 : (if n % 8 = 2 then (1 : ℤ) else -1) * ((q : ℤ) * ((n / 2 : ℕ) : ℤ)) ≡
            (if n % 8 = 2 then (1 : ℤ) else -1) *
              ((q : ℤ) * (if n % 8 = 2 then (1 : ℤ) else -1)) [ZMOD 4] :=
          (hk_mod4.mul_left (q : ℤ)).mul_left _
        have hsq : (if n % 8 = 2 then (1 : ℤ) else -1) * (if n % 8 = 2 then (1 : ℤ) else -1) = 1 := by
          split_ifs <;> norm_num
        have h2 : (if n % 8 = 2 then (1 : ℤ) else -1) * ((q : ℤ) * (if n % 8 = 2 then (1 : ℤ) else -1)) = (q : ℤ) := by
          calc _ = (q : ℤ) * ((if n % 8 = 2 then (1 : ℤ) else -1) * (if n % 8 = 2 then (1 : ℤ) else -1)) := by ring
            _ = (q : ℤ) := by rw [hsq, mul_one]
        rw [hqk, h2] at h1
        exact h1.symm
      have hht : (h : ℤ) ^ t ≡ (if Even t then 1 else (if n % 8 = 2 then (1 : ℤ) else -1)) [ZMOD 4] := by
        have hp := odd_pow_mod4 (h : ℤ) hh_odd_z t
        by_cases het : Even t
        · rw [if_pos het] at hp ⊢; exact hp
        · rw [if_neg het] at hp ⊢; exact hp.trans hh_mod4
      have hprod4 : -(q : ℤ) * (h : ℤ) ^ t ≡ (oddFact r : ℤ) * g n [ZMOD 4] := by
        have h1 := (hq_mod4.neg).mul hht
        refine h1.trans ?_
        dsimp only [g]
        rw [if_pos hn2, hsub_a]
        by_cases het : Even t <;> by_cases h8 : n % 8 = 2 <;>
          simp only [het, h8, ↓reduceIte] <;> (rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
      rw [hst, show (2 : ℤ) ^ (t + minVal r + 2) = (2 : ℤ) ^ (t + minVal r) * 4 by rw [pow_add]; norm_num]
      exact int_modEq_scale_pow (t + minVal r) hprod4
    · have hodd_n : Odd n := ⟨2 * (n / 4) + 1, by omega⟩
      have hcop : Nat.Coprime (2 ^ cost r) n :=
        (Nat.coprime_two_left.mpr hodd_n).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ cost r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ cost r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqn : q * n = oddFact r * n.choose a :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
          (by calc 2 ^ cost r * (q * n) = (2 ^ cost r * q) * n := by ring
                _ = shapeCoeff r (shapeA r a) * n := by rw [← hcq]
                _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm)
      have hsign : (-1 : ℤ) ^ (n - 1) = 1 := by
        obtain ⟨w, hw⟩ := hodd_n
        rw [hw, show 2 * w + 1 - 1 = 2 * w by omega]
        exact Even.neg_one_pow ⟨w, by omega⟩
      have hst : shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * (2 * (q : ℤ) * (h : ℤ) ^ t) := by
        unfold shapeTermK2
        have hcost_eq : 2 ^ cost r = 2 * 2 ^ minVal r := by rw [hmin_eq, ← pow_succ']; congr 1; omega
        conv_lhs => rw [hcard, hsign, one_mul, hcq, hcost_eq, hw_eq2]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_pow, pow_add]
        push_cast; ring
      have hq_mod2 : (q : ℤ) ≡ (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) [ZMOD 2] := by
        have hqn_z : (q : ℤ) * (n : ℤ) = (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) := by exact_mod_cast hqn
        have hn1 : (n : ℤ) ≡ 1 [ZMOD 2] := by
          obtain ⟨w, hw⟩ := hodd_n; rw [Int.modEq_iff_dvd]; exact ⟨-(w : ℤ), by omega⟩
        have h1 := hn1.mul_left (q : ℤ)
        rw [hqn_z, mul_one] at h1
        exact h1.symm
      have hht2 : (h : ℤ) ^ t ≡ 1 [ZMOD 2] := by
        have hh1 : (h : ℤ) ≡ 1 [ZMOD 2] := by
          obtain ⟨w, hw⟩ := hh_odd_z; rw [Int.modEq_iff_dvd]; exact ⟨-w, by linarith⟩
        simpa using hh1.pow t
      have hprod4 : 2 * (q : ℤ) * (h : ℤ) ^ t ≡ (oddFact r : ℤ) * g n [ZMOD 4] := by
        have h1 : (q : ℤ) * (h : ℤ) ^ t ≡ (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) [ZMOD 2] := by
          simpa [mul_one] using hq_mod2.mul hht2
        rw [Int.modEq_iff_dvd] at h1 ⊢
        obtain ⟨u, hu⟩ := h1
        dsimp only [g]
        rw [if_neg (by omega), hsub_a]
        exact ⟨u, by linarith⟩
      rw [hst, show (2 : ℤ) ^ (t + minVal r + 2) = (2 : ℤ) ^ (t + minVal r) * 4 by rw [pow_add]; norm_num]
      exact int_modEq_scale_pow (t + minVal r) hprod4
  have hsum := finset_sum_modEq (idxA23 r) hterm
  refine hA.trans (hsum.trans ?_)
  rw [← mul_sum, ← mul_sum]
  have hre : (∑ a ∈ idxA23 r, g (r - a)) =
      (if Even t then
        -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
       else
        -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))) := by
    rw [reindex_idxA23_sum r g (fun n hlt => by simp [g, Nat.choose_eq_zero_of_lt hlt]),
      sum_filter_mod4_split r g]
    have h2 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 2), g n =
        -(pascalMod8 2 r : ℤ) := by
      unfold pascalMod8; push_cast; rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun n hn => ?_
      have h8 := (mem_filter.mp hn).2
      dsimp only [g]; rw [if_pos (by omega), if_pos h8]; split_ifs <;> ring
    have h6 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 6), g n =
        (if Even t then (pascalMod8 6 r : ℤ) else -(pascalMod8 6 r : ℤ)) := by
      unfold pascalMod8; push_cast
      split_ifs with het
      · refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_pos (by omega), if_pos het, if_neg (by omega)]; ring
      · rw [← Finset.sum_neg_distrib]
        refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_pos (by omega), if_neg het]; ring
    have h3 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 3), g n =
        2 * (pascalMod8 3 r : ℤ) := by
      unfold pascalMod8; push_cast; rw [Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have h8 := (mem_filter.mp hn).2
      dsimp only [g]; rw [if_neg (by omega)]
    have h7 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 7), g n =
        2 * (pascalMod8 7 r : ℤ) := by
      unfold pascalMod8; push_cast; rw [Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have h8 := (mem_filter.mp hn).2
      dsimp only [g]; rw [if_neg (by omega)]
    rw [h2, h6, h3, h7]
    split_ifs <;> ring
  rw [hre, mul_assoc]

/-- Exact mod-4 congruence (scaled by `2`) for `K_r ∨ (t · K_2)` when `r` is odd (`r ≥ 5, t ≥ r`). -/
theorem matching_mod4_congr_odd {r t : ℕ} (hr : 5 ≤ r) (hrodd : Odd r) (ht : r ≤ t) :
    2 * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) * (oddFact r : ℤ) *
        (if Even t then
          -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
         else
          -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) - (pascalMod8 7 r : ℤ)))
      [ZMOD (2 : ℤ) ^ (t + minVal r + 3)] := by
  have hmin_eq : minVal r = cost r := by
    unfold minVal; rw [if_neg (Nat.not_even_iff_odd.mpr hrodd), Nat.sub_zero]
  have hA2 : 2 * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      ∑ a ∈ idxA23 r, 2 * shapeTermK2 r t (shapeA r a) [ZMOD (2 : ℤ) ^ (t + minVal r + 3)] := by
    have hA := connectingCount_joinMatching_mod4_A (by omega) ht
    have hsc := int_modEq_scale_pow 1 hA
    rw [pow_one, ← pow_succ', show (t + minVal r + 2) + 1 = t + minVal r + 3 by omega,
      Finset.mul_sum] at hsc
    exact hsc
  let g : ℕ → ℤ := fun n =>
    (if n % 4 = 2 then
      (if Even t then -(if n % 8 = 2 then (1 : ℤ) else -1) else -1)
     else
      (if Even t then -2 else -2 * (if n % 8 = 3 then (1 : ℤ) else -1))) *
      ((n.choose (r - n) : ℕ) : ℤ)
  have hterm : ∀ a ∈ idxA23 r,
      2 * shapeTermK2 r t (shapeA r a) ≡
        (2 : ℤ) ^ (t + minVal r) * ((oddFact r : ℤ) * g (r - a))
        [ZMOD (2 : ℤ) ^ (t + minVal r + 3)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have h23 := (mem_filter.mp ha).2
    have ha2 : 2 * a ≤ r := by omega
    let n := r - a
    have hn_pos : 1 ≤ n := by omega
    have hsub_a : r - n = a := by omega
    have hcm := shapeCoeff_shapeA_mul ha2 hn_pos
    change shapeCoeff r (shapeA r a) * n = r.factorial * n.choose a at hcm
    rw [← pow_cost_mul_oddFact r, mul_assoc] at hcm
    have hposA : ∀ x ∈ shapeA r a, 0 < x := (mem_shapes_iff.mp (shapeA_mem_shapes_of_idxA23 ha)).2
    have hcard : (shapeA r a).card = n := by
      unfold shapeA; simp only [Multiset.card_add, Multiset.card_replicate]; omega
    have hw_mod4 := (shapeWeightK2_mod_four (shapeA r a) hposA).2 (by rwa [hcard])
    let h := shapeWeightK2 (shapeA r a) / 2
    have hw_eq2 : shapeWeightK2 (shapeA r a) = 2 * h := by omega
    have hh_odd : Odd h := ⟨h / 2, by omega⟩
    have hh_odd_z : ∃ u : ℤ, (h : ℤ) = 2 * u + 1 := by obtain ⟨u, hu⟩ := hh_odd; exact ⟨u, by omega⟩
    rcases h23 with hn2 | hn3
    · have hodd_k : Odd (n / 2) := ⟨n / 4, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have ha_odd : Odd a := by obtain ⟨w, hw⟩ := hrodd; exact ⟨w - n / 2, by omega⟩
      have hch_even : 2 ∣ n.choose a := by
        obtain ⟨u, hu⟩ := ha_odd
        rw [hn_eq, hu]
        exact even_choose_odd_dvd (n / 2) u
      have hcm' : (2 * shapeCoeff r (shapeA r a)) * (n / 2) = 2 ^ cost r * (oddFact r * n.choose a) := by
        calc (2 * shapeCoeff r (shapeA r a)) * (n / 2) = shapeCoeff r (shapeA r a) * (2 * (n / 2)) := by ring
          _ = shapeCoeff r (shapeA r a) * n := by rw [← hn_eq]
          _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm
      have hcop : Nat.Coprime (2 ^ cost r) (n / 2) :=
        (Nat.coprime_two_left.mpr hodd_k).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ 2 * shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm'⟩
      let q2 := (2 * shapeCoeff r (shapeA r a)) / 2 ^ cost r
      have hcq2 : 2 * shapeCoeff r (shapeA r a) = 2 ^ cost r * q2 := (Nat.mul_div_cancel' hdvd_c).symm
      have hq2k : (q2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) := by
        have hnat : q2 * (n / 2) = oddFact r * n.choose a :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
            (by calc 2 ^ cost r * (q2 * (n / 2)) = (2 ^ cost r * q2) * (n / 2) := by ring
                  _ = (2 * shapeCoeff r (shapeA r a)) * (n / 2) := by rw [← hcq2]
                  _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm')
        exact_mod_cast hnat
      have hq2_even : (2 : ℤ) ∣ (q2 : ℤ) := by
        have hd2 : 2 ∣ q2 * (n / 2) := by
          have : q2 * (n / 2) = oddFact r * n.choose a := by exact_mod_cast hq2k
          rw [this]; exact dvd_mul_of_dvd_right hch_even _
        have hcop2 : Nat.Coprime 2 (n / 2) := Nat.coprime_two_left.mpr hodd_k
        exact_mod_cast hcop2.dvd_of_dvd_mul_right hd2
      have hsign : (-1 : ℤ) ^ (n - 1) = -1 := by
        rw [show n - 1 = 2 * (n / 2 - 1) + 1 by omega]
        exact Odd.neg_one_pow ⟨n / 2 - 1, by omega⟩
      have hst : 2 * shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * (-(q2 : ℤ) * (h : ℤ) ^ t) := by
        unfold shapeTermK2
        have hcq2_z : 2 * (shapeCoeff r (shapeA r a) : ℤ) = (2 : ℤ) ^ cost r * (q2 : ℤ) := by exact_mod_cast hcq2
        conv_lhs => rw [hcard, hsign, hw_eq2]
        rw [Nat.cast_mul, mul_pow, hmin_eq, pow_add]
        push_cast
        have hre : 2 * (-1 * (shapeCoeff r (shapeA r a) : ℤ) * ((2 : ℤ) ^ t * (h : ℤ) ^ t)) =
            -(2 * (shapeCoeff r (shapeA r a) : ℤ)) * ((2 : ℤ) ^ t * (h : ℤ) ^ t) := by ring
        rw [hre, hcq2_z]; ring
      have hh_mod4 : (h : ℤ) ≡ ((n / 2 : ℕ) : ℤ) [ZMOD 4] := by
        have hm := (shapeWeightK2_shapeA_half_mod4 ha2).1 hn2
        change h % 4 = _ at hm
        by_cases h8 : n % 8 = 2
        · rw [if_pos h8] at hm; rw [Int.modEq_iff_dvd]; exact ⟨(((n / 2) / 4 : ℕ) - (h / 4 : ℕ) : ℤ), by omega⟩
        · rw [if_neg h8] at hm; rw [Int.modEq_iff_dvd]; exact ⟨(((n / 2) / 4 : ℕ) - (h / 4 : ℕ) : ℤ), by omega⟩
      have hht4 : (h : ℤ) ^ t ≡ (if Even t then 1 else ((n / 2 : ℕ) : ℤ)) [ZMOD 4] := by
        have hp := odd_pow_mod4 (h : ℤ) hh_odd_z t
        by_cases het : Even t
        · rw [if_pos het] at hp ⊢; exact hp
        · rw [if_neg het] at hp ⊢; exact hp.trans hh_mod4
      have hprod8 : -(q2 : ℤ) * (h : ℤ) ^ t ≡ (oddFact r : ℤ) * g n [ZMOD 8] := by
        obtain ⟨q', hq'⟩ := hq2_even
        have hq2_ht : -(q2 : ℤ) * (h : ℤ) ^ t ≡
            -(q2 : ℤ) * (if Even t then 1 else ((n / 2 : ℕ) : ℤ)) [ZMOD 8] := by
          rw [Int.modEq_iff_dvd] at hht4 ⊢
          obtain ⟨u, hu⟩ := hht4
          refine ⟨-q' * u, ?_⟩
          have h1 : -(q2 : ℤ) * (if Even t then 1 else ((n / 2 : ℕ) : ℤ)) - -(q2 : ℤ) * (h : ℤ) ^ t =
              -q2 * ((if Even t then 1 else ((n / 2 : ℕ) : ℤ)) - (h : ℤ) ^ t) := by ring
          rw [h1, hq', hu]; ring
        refine hq2_ht.trans ?_
        dsimp only [g]
        rw [if_pos hn2, hsub_a]
        by_cases het : Even t
        · simp only [if_pos het, mul_one]
          -- -q2 ≡ -(if n%8=2 then 1 else -1) * oddFact r * C(n, a) (mod 8)
          have hk_sq : ((n / 2 : ℕ) : ℤ) ^ 2 ≡ 1 [ZMOD 8] :=
            odd_sq_mod8 _ (by obtain ⟨w, hw⟩ := hodd_k; exact ⟨w, by omega⟩)
          have hq2_eq : (q2 : ℤ) ≡ ((n / 2 : ℕ) : ℤ) * ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) [ZMOD 8] := by
            have h1 := hk_sq.mul_left (q2 : ℤ)
            rw [mul_one, sq, ← mul_assoc, hq2k, mul_comm] at h1
            exact h1.symm
          have hch_z : (2 : ℤ) ∣ ((n.choose a : ℕ) : ℤ) := by exact_mod_cast hch_even
          obtain ⟨c, hc⟩ := hch_z
          have hk4 : ((n / 2 : ℕ) : ℤ) ≡ (if n % 8 = 2 then (1 : ℤ) else -1) [ZMOD 4] := by
            by_cases h8 : n % 8 = 2
            · rw [if_pos h8, Int.modEq_iff_dvd]; exact ⟨-(((n / 2) / 4 : ℕ) : ℤ), by omega⟩
            · rw [if_neg h8, Int.modEq_iff_dvd]; exact ⟨-((((n / 2) / 4 : ℕ) + 1 : ℤ)), by omega⟩
          have h2k : ((n / 2 : ℕ) : ℤ) * ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) ≡
              (if n % 8 = 2 then (1 : ℤ) else -1) * ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) [ZMOD 8] := by
            rw [Int.modEq_iff_dvd] at hk4 ⊢
            obtain ⟨u, hu⟩ := hk4
            refine ⟨(oddFact r : ℤ) * c * u, ?_⟩
            have h1 : (if n % 8 = 2 then (1 : ℤ) else -1) * ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) -
                ((n / 2 : ℕ) : ℤ) * ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) =
                ((if n % 8 = 2 then (1 : ℤ) else -1) - ((n / 2 : ℕ) : ℤ)) *
                  ((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) := by ring
            rw [h1, hu, hc]; ring
          have hfin := (hq2_eq.trans h2k).neg
          simpa [mul_assoc, mul_left_comm, mul_comm] using hfin
        · simp only [if_neg het]
          have heq_exact : -(q2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (oddFact r : ℤ) * (-1 * ((n.choose a : ℕ) : ℤ)) := by
            have : -(q2 : ℤ) * ((n / 2 : ℕ) : ℤ) = -((q2 : ℤ) * ((n / 2 : ℕ) : ℤ)) := by ring
            rw [this, hq2k]; ring
          rw [heq_exact]
      rw [hst, show (2 : ℤ) ^ (t + minVal r + 3) = (2 : ℤ) ^ (t + minVal r) * 8 by rw [pow_add]; norm_num]
      exact int_modEq_scale_pow (t + minVal r) hprod8
    · have hodd_n : Odd n := ⟨2 * (n / 4) + 1, by omega⟩
      have hcop : Nat.Coprime (2 ^ cost r) n :=
        (Nat.coprime_two_left.mpr hodd_n).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ cost r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ cost r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqn : (q : ℤ) * (n : ℤ) = (oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ) := by
        have hnat : q * n = oddFact r * n.choose a :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
            (by calc 2 ^ cost r * (q * n) = (2 ^ cost r * q) * n := by ring
                  _ = shapeCoeff r (shapeA r a) * n := by rw [← hcq]
                  _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm)
        exact_mod_cast hnat
      have hsign : (-1 : ℤ) ^ (n - 1) = 1 := by
        obtain ⟨w, hw⟩ := hodd_n
        rw [hw, show 2 * w + 1 - 1 = 2 * w by omega]
        exact Even.neg_one_pow ⟨w, by omega⟩
      have hst : 2 * shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * (2 * (q : ℤ) * (h : ℤ) ^ t) := by
        unfold shapeTermK2
        conv_lhs => rw [hcard, hsign, one_mul, hcq, hw_eq2]
        rw [Nat.cast_mul, Nat.cast_mul, mul_pow, ← hmin_eq, pow_add]
        push_cast; ring
      have hq_mod4 : (q : ℤ) ≡ -((oddFact r : ℤ) * ((n.choose a : ℕ) : ℤ)) [ZMOD 4] := by
        have hn_neg1 : (n : ℤ) ≡ -1 [ZMOD 4] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-((n / 4 : ℕ) + 1 : ℤ), by omega⟩
        have h1 := hn_neg1.mul_left (q : ℤ)
        rw [hqn] at h1
        simpa using h1.neg.symm
      have hh_mod4 : (h : ℤ) ≡ (if n % 8 = 3 then (1 : ℤ) else -1) [ZMOD 4] := by
        have hm := (shapeWeightK2_shapeA_half_mod4 ha2).2 ⟨hn3, hrodd⟩
        change h % 4 = _ at hm
        by_cases h8 : n % 8 = 3
        · rw [if_pos h8] at hm ⊢; rw [Int.modEq_iff_dvd]; exact ⟨-((h / 4 : ℕ) : ℤ), by omega⟩
        · rw [if_neg h8] at hm ⊢; rw [Int.modEq_iff_dvd]; exact ⟨-(((h / 4 : ℕ) + 1 : ℤ)), by omega⟩
      have hht4 : (h : ℤ) ^ t ≡ (if Even t then 1 else (if n % 8 = 3 then (1 : ℤ) else -1)) [ZMOD 4] := by
        have hp := odd_pow_mod4 (h : ℤ) hh_odd_z t
        by_cases het : Even t
        · rw [if_pos het] at hp ⊢; exact hp
        · rw [if_neg het] at hp ⊢; exact hp.trans hh_mod4
      have hprod8 : 2 * (q : ℤ) * (h : ℤ) ^ t ≡ (oddFact r : ℤ) * g n [ZMOD 8] := by
        have h4 := hq_mod4.mul hht4
        rw [Int.modEq_iff_dvd] at h4 ⊢
        obtain ⟨u, hu⟩ := h4
        dsimp only [g]
        rw [if_neg (by omega), hsub_a]
        exact ⟨u, by split_ifs at hu ⊢ <;> linarith⟩
      rw [hst, show (2 : ℤ) ^ (t + minVal r + 3) = (2 : ℤ) ^ (t + minVal r) * 8 by rw [pow_add]; norm_num]
      exact int_modEq_scale_pow (t + minVal r) hprod8
  have hsum := finset_sum_modEq (idxA23 r) hterm
  refine hA2.trans (hsum.trans ?_)
  rw [← mul_sum, ← mul_sum]
  have hre : (∑ a ∈ idxA23 r, g (r - a)) =
      (if Even t then
        -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
       else
        -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) - (pascalMod8 7 r : ℤ))) := by
    rw [reindex_idxA23_sum r g (fun n hlt => by simp [g, Nat.choose_eq_zero_of_lt hlt]),
      sum_filter_mod4_split r g]
    have h2 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 2), g n =
        -(pascalMod8 2 r : ℤ) := by
      unfold pascalMod8; push_cast; rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun n hn => ?_
      have h8 := (mem_filter.mp hn).2
      dsimp only [g]; rw [if_pos (by omega), if_pos h8]; split_ifs <;> ring
    have h6 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 6), g n =
        (if Even t then (pascalMod8 6 r : ℤ) else -(pascalMod8 6 r : ℤ)) := by
      unfold pascalMod8; push_cast
      split_ifs with het
      · refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_pos (by omega), if_pos het, if_neg (by omega)]; ring
      · rw [← Finset.sum_neg_distrib]
        refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_pos (by omega), if_neg het]; ring
    have h3 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 3), g n =
        -2 * (pascalMod8 3 r : ℤ) := by
      unfold pascalMod8; push_cast; rw [Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have h8 := (mem_filter.mp hn).2
      dsimp only [g]; rw [if_neg (by omega), if_pos h8]; split_ifs <;> ring
    have h7 : ∑ n ∈ (range (r + 1)).filter (fun n => n % 8 = 7), g n =
        (if Even t then -2 * (pascalMod8 7 r : ℤ) else 2 * (pascalMod8 7 r : ℤ)) := by
      unfold pascalMod8; push_cast
      split_ifs with het
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_neg (by omega), if_pos het]
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have h8 := (mem_filter.mp hn).2
        dsimp only [g]; rw [if_neg (by omega), if_neg het, if_neg (by omega)]; ring
    rw [h2, h6, h3, h7]
    split_ifs <;> ring
  rw [hre, mul_assoc]

/-! ### Part 4: 8-state finite automaton (period 96 mod 8) and period-24 exclusion -/

structure Vec8 where
  v0 : Fin 8
  v1 : Fin 8
  v2 : Fin 8
  v3 : Fin 8
  v4 : Fin 8
  v5 : Fin 8
  v6 : Fin 8
  v7 : Fin 8
  deriving DecidableEq

abbrev PState8 := Vec8 × Vec8

def stepP8 : PState8 → PState8
  | (p, c) =>
    (c, ⟨c.v7 + p.v7, c.v0 + p.v0, c.v1 + p.v1, c.v2 + p.v2,
         c.v3 + p.v3, c.v4 + p.v4, c.v5 + p.v5, c.v6 + p.v6⟩)

def initP8 : PState8 :=
  (⟨1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0, 0⟩)

def pStateAt : ℕ → PState8
  | 0 => initP8
  | r + 1 => stepP8 (pStateAt r)

private lemma pStateAt_succ (r : ℕ) : pStateAt (r + 1) = stepP8 (pStateAt r) := rfl

private def f8 (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt n (by decide)⟩

private lemma f8_add (a b : ℕ) : f8 (a + b) = f8 a + f8 b := by
  apply Fin.ext; simp [f8, Fin.add_def, Nat.add_mod]

private def vec8At (r : ℕ) : Vec8 :=
  ⟨f8 (pascalMod8 0 r), f8 (pascalMod8 1 r), f8 (pascalMod8 2 r), f8 (pascalMod8 3 r),
   f8 (pascalMod8 4 r), f8 (pascalMod8 5 r), f8 (pascalMod8 6 r), f8 (pascalMod8 7 r)⟩

private lemma pStateAt_eq (r : ℕ) : pStateAt r = (vec8At r, vec8At (r + 1)) := by
  induction r with
  | zero =>
    unfold pStateAt initP8 vec8At f8 pascalMod8
    decide
  | succ r ih =>
    rw [pStateAt_succ, ih]
    dsimp only [stepP8, vec8At]
    congr 1
    have h0 := pascalMod8_rec 0 r (by decide)
    have h1 := pascalMod8_rec 1 r (by decide)
    have h2 := pascalMod8_rec 2 r (by decide)
    have h3 := pascalMod8_rec 3 r (by decide)
    have h4 := pascalMod8_rec 4 r (by decide)
    have h5 := pascalMod8_rec 5 r (by decide)
    have h6 := pascalMod8_rec 6 r (by decide)
    have h7 := pascalMod8_rec 7 r (by decide)
    simp only [show (0 + 7) % 8 = 7 by decide, show (1 + 7) % 8 = 0 by decide,
      show (2 + 7) % 8 = 1 by decide, show (3 + 7) % 8 = 2 by decide,
      show (4 + 7) % 8 = 3 by decide, show (5 + 7) % 8 = 4 by decide,
      show (6 + 7) % 8 = 5 by decide, show (7 + 7) % 8 = 6 by decide] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7,
      f8_add, f8_add, f8_add, f8_add, f8_add, f8_add, f8_add, f8_add]

private def vec8Row96 (i : ℕ) : Vec8 :=
  match i % 96 with
  |  0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ |  1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ |  2 => ⟨0, 1, 1, 0, 0, 0, 0, 0⟩
  |  3 => ⟨0, 0, 2, 1, 0, 0, 0, 0⟩ |  4 => ⟨0, 0, 1, 3, 1, 0, 0, 0⟩ |  5 => ⟨0, 0, 0, 3, 4, 1, 0, 0⟩
  |  6 => ⟨0, 0, 0, 1, 6, 5, 1, 0⟩ |  7 => ⟨0, 0, 0, 0, 4, 2, 6, 1⟩ |  8 => ⟨1, 0, 0, 0, 1, 2, 7, 7⟩
  |  9 => ⟨0, 1, 0, 0, 0, 5, 4, 5⟩ | 10 => ⟨4, 1, 1, 0, 0, 1, 7, 3⟩ | 11 => ⟨0, 4, 2, 1, 0, 0, 6, 3⟩
  | 12 => ⟨6, 4, 5, 3, 1, 0, 1, 5⟩ | 13 => ⟨0, 6, 0, 7, 4, 1, 0, 7⟩ | 14 => ⟨4, 6, 2, 5, 2, 5, 1, 1⟩
  | 15 => ⟨0, 4, 4, 2, 4, 6, 6, 1⟩ | 16 => ⟨2, 4, 2, 6, 7, 6, 3, 7⟩ | 17 => ⟨0, 2, 0, 6, 0, 3, 4, 1⟩
  | 18 => ⟨0, 2, 6, 2, 4, 7, 1, 7⟩ | 19 => ⟨0, 0, 4, 6, 0, 4, 2, 5⟩ | 20 => ⟨4, 0, 2, 2, 0, 4, 3, 3⟩
  | 21 => ⟨0, 4, 0, 6, 0, 0, 0, 5⟩ | 22 => ⟨0, 4, 4, 2, 0, 0, 4, 3⟩ | 23 => ⟨0, 0, 0, 4, 0, 0, 0, 4⟩
  | 24 => ⟨7, 0, 4, 4, 6, 0, 0, 4⟩ | 25 => ⟨0, 7, 0, 4, 0, 6, 0, 0⟩ | 26 => ⟨4, 7, 7, 4, 0, 6, 6, 0⟩
  | 27 => ⟨0, 4, 6, 7, 0, 0, 4, 6⟩ | 28 => ⟨6, 4, 3, 5, 3, 0, 6, 2⟩ | 29 => ⟨0, 6, 0, 1, 4, 3, 0, 2⟩
  | 30 => ⟨4, 6, 2, 3, 6, 7, 3, 6⟩ | 31 => ⟨0, 4, 4, 2, 4, 2, 2, 3⟩ | 32 => ⟨1, 4, 2, 6, 5, 2, 1, 5⟩
  | 33 => ⟨0, 1, 0, 6, 0, 1, 4, 3⟩ | 34 => ⟨0, 1, 5, 2, 4, 5, 3, 5⟩ | 35 => ⟨0, 0, 2, 5, 0, 4, 6, 7⟩
  | 36 => ⟨4, 0, 1, 7, 7, 4, 1, 1⟩ | 37 => ⟨0, 4, 0, 3, 4, 7, 0, 7⟩ | 38 => ⟨0, 4, 4, 1, 2, 3, 3, 1⟩
  | 39 => ⟨0, 0, 0, 4, 4, 6, 2, 3⟩ | 40 => ⟨4, 0, 4, 4, 5, 6, 1, 5⟩ | 41 => ⟨0, 4, 0, 4, 0, 1, 4, 3⟩
  | 42 => ⟨0, 4, 4, 4, 0, 5, 7, 5⟩ | 43 => ⟨0, 0, 0, 4, 0, 0, 6, 3⟩ | 44 => ⟨0, 0, 4, 4, 0, 0, 5, 5⟩
  | 45 => ⟨0, 0, 0, 4, 0, 0, 0, 3⟩ | 46 => ⟨0, 0, 0, 4, 0, 0, 0, 5⟩ | 47 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | 48 => ⟨5, 0, 0, 0, 4, 0, 0, 0⟩ | 49 => ⟨0, 5, 0, 0, 0, 4, 0, 0⟩ | 50 => ⟨0, 5, 5, 0, 0, 4, 4, 0⟩
  | 51 => ⟨0, 0, 2, 5, 0, 0, 0, 4⟩ | 52 => ⟨4, 0, 5, 7, 5, 0, 4, 4⟩ | 53 => ⟨0, 4, 0, 7, 4, 5, 0, 4⟩
  | 54 => ⟨0, 4, 4, 5, 6, 1, 5, 4⟩ | 55 => ⟨0, 0, 0, 4, 4, 2, 6, 5⟩ | 56 => ⟨1, 0, 4, 4, 1, 2, 3, 3⟩
  | 57 => ⟨0, 1, 0, 4, 0, 5, 4, 1⟩ | 58 => ⟨4, 1, 1, 4, 0, 1, 7, 7⟩ | 59 => ⟨0, 4, 2, 1, 0, 0, 6, 3⟩
  | 60 => ⟨2, 4, 5, 3, 5, 0, 1, 5⟩ | 61 => ⟨0, 2, 0, 7, 4, 5, 0, 7⟩ | 62 => ⟨4, 2, 6, 5, 2, 1, 5, 1⟩
  | 63 => ⟨0, 4, 4, 6, 4, 6, 6, 5⟩ | 64 => ⟨6, 4, 6, 2, 3, 6, 7, 3⟩ | 65 => ⟨0, 6, 0, 2, 0, 7, 4, 5⟩
  | 66 => ⟨0, 6, 2, 6, 4, 3, 5, 3⟩ | 67 => ⟨0, 0, 4, 2, 0, 4, 2, 1⟩ | 68 => ⟨4, 0, 6, 6, 0, 4, 7, 7⟩
  | 69 => ⟨0, 4, 0, 2, 0, 0, 0, 1⟩ | 70 => ⟨0, 4, 4, 6, 0, 0, 4, 7⟩ | 71 => ⟨0, 0, 0, 4, 0, 0, 0, 4⟩
  | 72 => ⟨3, 0, 4, 4, 2, 0, 0, 4⟩ | 73 => ⟨0, 3, 0, 4, 0, 2, 0, 0⟩ | 74 => ⟨4, 3, 3, 4, 0, 2, 2, 0⟩
  | 75 => ⟨0, 4, 6, 3, 0, 0, 4, 2⟩ | 76 => ⟨2, 4, 7, 1, 7, 0, 2, 6⟩ | 77 => ⟨0, 2, 0, 5, 4, 7, 0, 6⟩
  | 78 => ⟨4, 2, 6, 7, 6, 3, 7, 2⟩ | 79 => ⟨0, 4, 4, 6, 4, 2, 2, 7⟩ | 80 => ⟨1, 4, 6, 2, 5, 2, 5, 1⟩
  | 81 => ⟨0, 1, 0, 2, 0, 1, 4, 7⟩ | 82 => ⟨0, 1, 5, 6, 4, 5, 3, 1⟩ | 83 => ⟨0, 0, 2, 5, 0, 4, 6, 7⟩
  | 84 => ⟨0, 0, 1, 7, 3, 4, 1, 1⟩ | 85 => ⟨0, 0, 0, 3, 4, 3, 0, 7⟩ | 86 => ⟨0, 0, 0, 1, 2, 7, 7, 1⟩
  | 87 => ⟨0, 0, 0, 0, 4, 6, 2, 7⟩ | 88 => ⟨0, 0, 0, 0, 1, 6, 5, 1⟩ | 89 => ⟨0, 0, 0, 0, 0, 5, 4, 7⟩
  | 90 => ⟨0, 0, 0, 0, 0, 1, 3, 1⟩ | 91 => ⟨0, 0, 0, 0, 0, 0, 6, 7⟩ | 92 => ⟨0, 0, 0, 0, 0, 0, 1, 1⟩
  | 93 => ⟨0, 0, 0, 0, 0, 0, 0, 7⟩ | 94 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ | _  => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def pTblState (i : ℕ) : PState8 :=
  (vec8Row96 i, vec8Row96 (i + 1))

private lemma pTblState_step :
    ∀ i : Fin 96, stepP8 (pTblState i.val) = pTblState ((i.val + 1) % 96) := by
  decide

private lemma pStateAt_eq_tbl (r : ℕ) : pStateAt r = pTblState (r % 96) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pStateAt_succ, ih]
    have h := pTblState_step ⟨r % 96, Nat.mod_lt r (by decide)⟩
    have hmod : (r % 96 + 1) % 96 = (r + 1) % 96 := by omega
    simpa only [hmod] using h

private lemma pStateAt_mod_96 (r : ℕ) : pStateAt r = pStateAt (r % 96) := by
  rw [pStateAt_eq_tbl r, pStateAt_eq_tbl (r % 96), Nat.mod_mod]

def isSurvivingPair24 (r24 t2 : ℕ) : Bool :=
  (r24 == 0) || (r24 == 1) || (r24 == 19) || (r24 == 23) ||
  (r24 == 10 && t2 == 0) || (r24 == 12 && t2 == 0) || (r24 == 13 && t2 == 1)

def evalMatchState (r : ℕ) (tEven : Bool) (v : Vec8) : ℤ :=
  let s2 : ℤ := (v.v2.val : ℤ)
  let s3 : ℤ := (v.v3.val : ℤ)
  let s6 : ℤ := (v.v6.val : ℤ)
  let s7 : ℤ := (v.v7.val : ℤ)
  if r % 2 = 0 then
    (if tEven then -(s2 - s6) + 2 * (s3 + s7) else -(s2 + s6) + 2 * (s3 + s7)) % 4
  else
    (if tEven then -(s2 - s6) - 2 * (s3 + s7) else -(s2 + s6) - 2 * (s3 - s7)) % 8

def evalMatchNat (r : ℕ) (tEven : Bool) (v : Vec8) : ℕ :=
  let s2 := v.v2.val
  let s3 := v.v3.val
  let s6 := v.v6.val
  let s7 := v.v7.val
  if r % 2 = 0 then
    (if tEven then 3 * s2 + s6 + 2 * (s3 + s7) else 3 * (s2 + s6) + 2 * (s3 + s7)) % 4
  else
    (if tEven then 7 * s2 + s6 + 6 * (s3 + s7) else 7 * (s2 + s6) + 6 * s3 + 2 * s7) % 8

private lemma evalMatchState_eq_nat (r : ℕ) (tEven : Bool) (v : Vec8) :
    evalMatchState r tEven v = (evalMatchNat r tEven v : ℤ) := by
  unfold evalMatchState evalMatchNat
  split_ifs
  · have hm : (((3 * v.v2.val + v.v6.val + 2 * (v.v3.val + v.v7.val)) % 4 : ℕ) : ℤ) =
        (((3 * v.v2.val + v.v6.val + 2 * (v.v3.val + v.v7.val) : ℕ) : ℤ)) % 4 := by omega
    rw [hm]; change _ ≡ _ [ZMOD 4]; rw [Int.modEq_iff_dvd]
    exact ⟨(v.v2.val : ℤ), by push_cast; ring⟩
  · have hm : (((3 * (v.v2.val + v.v6.val) + 2 * (v.v3.val + v.v7.val)) % 4 : ℕ) : ℤ) =
        (((3 * (v.v2.val + v.v6.val) + 2 * (v.v3.val + v.v7.val) : ℕ) : ℤ)) % 4 := by omega
    rw [hm]; change _ ≡ _ [ZMOD 4]; rw [Int.modEq_iff_dvd]
    exact ⟨(v.v2.val : ℤ) + (v.v6.val : ℤ), by push_cast; ring⟩
  · have hm : (((7 * v.v2.val + v.v6.val + 6 * (v.v3.val + v.v7.val)) % 8 : ℕ) : ℤ) =
        (((7 * v.v2.val + v.v6.val + 6 * (v.v3.val + v.v7.val) : ℕ) : ℤ)) % 8 := by omega
    rw [hm]; change _ ≡ _ [ZMOD 8]; rw [Int.modEq_iff_dvd]
    exact ⟨(v.v2.val : ℤ) + (v.v3.val : ℤ) + (v.v7.val : ℤ), by push_cast; ring⟩
  · have hm : (((7 * (v.v2.val + v.v6.val) + 6 * v.v3.val + 2 * v.v7.val) % 8 : ℕ) : ℤ) =
        (((7 * (v.v2.val + v.v6.val) + 6 * v.v3.val + 2 * v.v7.val : ℕ) : ℤ)) % 8 := by omega
    rw [hm]; change _ ≡ _ [ZMOD 8]; rw [Int.modEq_iff_dvd]
    exact ⟨(v.v2.val : ℤ) + (v.v6.val : ℤ) + (v.v3.val : ℤ), by push_cast; ring⟩

def checkOne96 (r : ℕ) (s : PState8) : Bool :=
  (isSurvivingPair24 (r % 24) 0 || (evalMatchNat r true s.1 != 0)) &&
  (isSurvivingPair24 (r % 24) 1 || (evalMatchNat r false s.1 != 0))

private lemma checkOne96_tbl_all : ∀ r : Fin 96, checkOne96 r.val (pTblState r.val) = true := by
  decide

private lemma checkOne96_all (r : ℕ) (hr : r < 96) : checkOne96 r (pStateAt r) = true := by
  rw [pStateAt_eq_tbl, Nat.mod_eq_of_lt hr]
  exact checkOne96_tbl_all ⟨r, hr⟩

/-- Exact 2-adic non-divisibility `¬ 2 ^ (t + minVal r + 2) ∣ connectingCount (K_r ∨ t K_2)`
on 37 of the 48 residue pairs `(r % 24, t % 2)` for all `r ≥ 4` and `t ≥ r`. -/
theorem matching_mod24_not_dvd {r t : ℕ} (hr : 4 ≤ r) (ht : r ≤ t)
    (hcond : isSurvivingPair24 (r % 24) (t % 2) = false) :
    ¬ 2 ^ (t + minVal r + 2) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  intro hd
  have hst := pStateAt_mod_96 r
  rw [pStateAt_eq r] at hst
  have hv_eq : vec8At r = (pStateAt (r % 96)).1 := congrArg Prod.fst hst
  let v := (pStateAt (r % 96)).1
  have hs2 : (pascalMod8 2 r : ℤ) ≡ (v.v2.val : ℤ) [ZMOD 8] := by
    have h1 := congrArg (fun x : Vec8 => x.v2.val) hv_eq
    dsimp only [vec8At, f8] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hs3 : (pascalMod8 3 r : ℤ) ≡ (v.v3.val : ℤ) [ZMOD 8] := by
    have h1 := congrArg (fun x : Vec8 => x.v3.val) hv_eq
    dsimp only [vec8At, f8] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hs6 : (pascalMod8 6 r : ℤ) ≡ (v.v6.val : ℤ) [ZMOD 8] := by
    have h1 := congrArg (fun x : Vec8 => x.v6.val) hv_eq
    dsimp only [vec8At, f8] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hs7 : (pascalMod8 7 r : ℤ) ≡ (v.v7.val : ℤ) [ZMOD 8] := by
    have h1 := congrArg (fun x : Vec8 => x.v7.val) hv_eq
    dsimp only [vec8At, f8] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hchk := checkOne96_all (r % 96) (Nat.mod_lt r (by decide))
  have hr24 : (r % 96) % 24 = r % 24 := by omega
  have hr2 : (r % 96) % 2 = r % 2 := by omega
  simp only [checkOne96, hr24, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hchk
  have hchk1 : isSurvivingPair24 (r % 24) 0 = true ∨ evalMatchState (r % 96) true v ≠ 0 := by
    rcases hchk.1 with hs | hn
    · exact Or.inl hs
    · right; rw [evalMatchState_eq_nat]; exact_mod_cast hn
  have hchk2 : isSurvivingPair24 (r % 24) 1 = true ∨ evalMatchState (r % 96) false v ≠ 0 := by
    rcases hchk.2 with hs | hn
    · exact Or.inl hs
    · right; rw [evalMatchState_eq_nat]; exact_mod_cast hn
  obtain ⟨u_of, hu_of⟩ := odd_oddFact r
  have hof_sq : (oddFact r : ℤ) ^ 2 ≡ 1 [ZMOD 8] := odd_sq_mod8 _ ⟨(u_of : ℤ), by omega⟩
  rcases Nat.even_or_odd r with hrev | hrodd
  · have hcongr := matching_mod4_congr_even hr hrev ht
    let z : ℤ := if Even t then
        -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
      else
        -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) + 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
    have hd_z : (2 : ℤ) ^ (t + minVal r + 2) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      exact_mod_cast hd
    have hd_mul : (2 : ℤ) ^ (t + minVal r + 2) ∣ (2 : ℤ) ^ (t + minVal r) * ((oddFact r : ℤ) * z) := by
      have hsub := Int.modEq_iff_dvd.mp hcongr
      simpa [z, mul_assoc] using dvd_add hsub hd_z
    rw [show (2 : ℤ) ^ (t + minVal r + 2) = (2 : ℤ) ^ (t + minVal r) * 4 by rw [pow_add]; norm_num] at hd_mul
    have h4 : (4 : ℤ) ∣ (oddFact r : ℤ) * z :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))).mp hd_mul
    have h4z : (4 : ℤ) ∣ z := by
      have hof4 : (oddFact r : ℤ) ^ 2 ≡ 1 [ZMOD 4] := hof_sq.of_dvd (by decide : (4 : ℤ) ∣ 8)
      have h1 : (4 : ℤ) ∣ (oddFact r : ℤ) ^ 2 * z := by
        rw [sq, mul_assoc]; exact dvd_mul_of_dvd_right h4 _
      have h2 : (4 : ℤ) ∣ (1 - (oddFact r : ℤ) ^ 2) * z :=
        dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hof4) z
      simpa [sub_mul] using dvd_add h1 h2
    have hz0 : z % 4 = 0 := Int.emod_eq_zero_of_dvd h4z
    have hr0 : r % 2 = 0 := by obtain ⟨m, hm⟩ := hrev; omega
    rcases Nat.even_or_odd t with het | hot
    · have ht0 : t % 2 = 0 := by obtain ⟨m, hm⟩ := het; omega
      rw [ht0] at hcond
      have hnz : evalMatchState (r % 96) true v ≠ 0 := by
        rcases hchk1 with hs | hn
        · rw [hcond] at hs; cases hs
        · exact hn
      have hz_eq : z ≡ -((v.v2.val : ℤ) - (v.v6.val : ℤ)) + 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ)) [ZMOD 4] := by
        dsimp only [z]; rw [if_pos het]
        exact (((hs2.sub hs6).neg).add ((hs3.add hs7).mul_left 2)).of_dvd (by decide : (4 : ℤ) ∣ 8)
      have heval : evalMatchState (r % 96) true v =
          (-((v.v2.val : ℤ) - (v.v6.val : ℤ)) + 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ))) % 4 := by
        unfold evalMatchState; rw [hr2, if_pos hr0]; rfl
      rw [heval, ← hz_eq, hz0] at hnz
      exact hnz rfl
    · have ht1 : t % 2 = 1 := by obtain ⟨m, hm⟩ := hot; omega
      have hnot_et : ¬ Even t := Nat.not_even_iff_odd.mpr hot
      rw [ht1] at hcond
      have hnz : evalMatchState (r % 96) false v ≠ 0 := by
        rcases hchk2 with hs | hn
        · rw [hcond] at hs; cases hs
        · exact hn
      have hz_eq : z ≡ -((v.v2.val : ℤ) + (v.v6.val : ℤ)) + 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ)) [ZMOD 4] := by
        dsimp only [z]; rw [if_neg hnot_et]
        exact (((hs2.add hs6).neg).add ((hs3.add hs7).mul_left 2)).of_dvd (by decide : (4 : ℤ) ∣ 8)
      have heval : evalMatchState (r % 96) false v =
          (-((v.v2.val : ℤ) + (v.v6.val : ℤ)) + 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ))) % 4 := by
        unfold evalMatchState; rw [hr2, if_pos hr0]; rfl
      rw [heval, ← hz_eq, hz0] at hnz
      exact hnz rfl
  · have hr5 : 5 ≤ r := by obtain ⟨m, hm⟩ := hrodd; omega
    have hcongr := matching_mod4_congr_odd hr5 hrodd ht
    let z : ℤ := if Even t then
        -((pascalMod8 2 r : ℤ) - (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) + (pascalMod8 7 r : ℤ))
      else
        -((pascalMod8 2 r : ℤ) + (pascalMod8 6 r : ℤ)) - 2 * ((pascalMod8 3 r : ℤ) - (pascalMod8 7 r : ℤ))
    have hd_z : (2 : ℤ) ^ (t + minVal r + 3) ∣ 2 * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      have hd' : (2 : ℤ) ^ (t + minVal r + 2) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
        exact_mod_cast hd
      rw [show t + minVal r + 3 = (t + minVal r + 2) + 1 by omega, pow_succ']
      exact mul_dvd_mul_left 2 hd'
    have hd_mul : (2 : ℤ) ^ (t + minVal r + 3) ∣ (2 : ℤ) ^ (t + minVal r) * ((oddFact r : ℤ) * z) := by
      have hsub := Int.modEq_iff_dvd.mp hcongr
      simpa [z, mul_assoc] using dvd_add hsub hd_z
    rw [show (2 : ℤ) ^ (t + minVal r + 3) = (2 : ℤ) ^ (t + minVal r) * 8 by rw [pow_add]; norm_num] at hd_mul
    have h8 : (8 : ℤ) ∣ (oddFact r : ℤ) * z :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))).mp hd_mul
    have h8z : (8 : ℤ) ∣ z := by
      have h1 : (8 : ℤ) ∣ (oddFact r : ℤ) ^ 2 * z := by
        rw [sq, mul_assoc]; exact dvd_mul_of_dvd_right h8 _
      have h2 : (8 : ℤ) ∣ (1 - (oddFact r : ℤ) ^ 2) * z :=
        dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hof_sq) z
      simpa [sub_mul] using dvd_add h1 h2
    have hz0 : z % 8 = 0 := Int.emod_eq_zero_of_dvd h8z
    have hr1 : r % 2 ≠ 0 := by obtain ⟨m, hm⟩ := hrodd; omega
    rcases Nat.even_or_odd t with het | hot
    · have ht0 : t % 2 = 0 := by obtain ⟨m, hm⟩ := het; omega
      rw [ht0] at hcond
      have hnz : evalMatchState (r % 96) true v ≠ 0 := by
        rcases hchk1 with hs | hn
        · rw [hcond] at hs; cases hs
        · exact hn
      have hz_eq : z ≡ -((v.v2.val : ℤ) - (v.v6.val : ℤ)) - 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ)) [ZMOD 8] := by
        dsimp only [z]; rw [if_pos het]
        exact ((hs2.sub hs6).neg).sub ((hs3.add hs7).mul_left 2)
      have heval : evalMatchState (r % 96) true v =
          (-((v.v2.val : ℤ) - (v.v6.val : ℤ)) - 2 * ((v.v3.val : ℤ) + (v.v7.val : ℤ))) % 8 := by
        unfold evalMatchState; rw [hr2, if_neg hr1]; rfl
      rw [heval, ← hz_eq, hz0] at hnz
      exact hnz rfl
    · have ht1 : t % 2 = 1 := by obtain ⟨m, hm⟩ := hot; omega
      have hnot_et : ¬ Even t := Nat.not_even_iff_odd.mpr hot
      rw [ht1] at hcond
      have hnz : evalMatchState (r % 96) false v ≠ 0 := by
        rcases hchk2 with hs | hn
        · rw [hcond] at hs; cases hs
        · exact hn
      have hz_eq : z ≡ -((v.v2.val : ℤ) + (v.v6.val : ℤ)) - 2 * ((v.v3.val : ℤ) - (v.v7.val : ℤ)) [ZMOD 8] := by
        dsimp only [z]; rw [if_neg hnot_et]
        exact ((hs2.add hs6).neg).sub ((hs3.sub hs7).mul_left 2)
      have heval : evalMatchState (r % 96) false v =
          (-((v.v2.val : ℤ) + (v.v6.val : ℤ)) - 2 * ((v.v3.val : ℤ) - (v.v7.val : ℤ))) % 8 := by
        unfold evalMatchState; rw [hr2, if_neg hr1]; rfl
      rw [heval, ← hz_eq, hz0] at hnz
      exact hnz rfl

/-- For every `r ≥ 4` and every `t : ℕ` with `(r % 24, t % 2)` in the 37 excluded pairs
(77.1% of all residue pairs), `K_r ∨ (t · K_2)` is not half-connected. -/
theorem matching_mod24_pairs_not_half {r t : ℕ} (hr : 4 ≤ r)
    (hcond : isSurvivingPair24 (r % 24) (t % 2) = false) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  by_cases ht : r ≤ t
  · intro hc
    have hle_r := minVal_add_two_le_r (by omega : 3 ≤ r)
    have hm : t + minVal r + 3 ≤ (joinMatching (⊤ : SimpleGraph (Fin r)) t).edgeSet.ncard := by
      rw [joinMatching_edge_card, top_edge_card]
      have hkr : 6 ≤ r * (r - 1) / 2 := by
        have : 12 ≤ r * (r - 1) := Nat.mul_le_mul hr (by omega : 3 ≤ r - 1)
        omega
      have htr : t + r ≤ t * (2 * r + 1) := by
        calc t + r ≤ t + t := Nat.add_le_add_left ht t
          _ = t * 2 := by omega
          _ ≤ t * (2 * r + 1) := Nat.mul_le_mul_left t (by omega)
      omega
    have h2 : 2 ^ (t + minVal r + 3) ∣
        2 * connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
      rw [hc]; exact Nat.pow_dvd_pow 2 hm
    rw [show t + minVal r + 3 = (t + minVal r + 2) + 1 by omega, pow_succ',
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
    exact matching_mod24_not_dvd hr ht hcond h2
  · by_cases hr7 : 7 ≤ r
    · exact matching_conn_gt_half hr7 (by omega)
    · have hr456 : r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr456 with rfl | rfl | rfl
      · exact matching_mod12_not_half (by decide) (by decide)
      · exact matching_mod12_not_half (by decide) (by decide)
      · exact matching_mod12_not_half (by decide) (by decide)

/-- For all `r ≥ 4` with `r % 24 ∈ {2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22}`
(17 of 24 residue classes) and all `t : ℕ`, `K_r ∨ (t · K_2)` is not half-connected. -/
theorem matching_mod24_not_half {r t : ℕ} (hr : 4 ≤ r)
    (hr24 : r % 24 ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22} : Finset ℕ)) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  refine matching_mod24_pairs_not_half hr ?_
  have hfin : ∀ a : Fin 24, ∀ b : Fin 2,
      a.val ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22} : Finset ℕ) →
      isSurvivingPair24 a.val b.val = false := by decide
  exact hfin ⟨r % 24, Nat.mod_lt r (by decide)⟩ ⟨t % 2, Nat.mod_lt t (by decide)⟩ hr24

#print axioms friendship_connectingCount
#print axioms friendship_half_iff
#print axioms k2_matching_connectingCount
#print axioms k2_matching_half_iff
#print axioms k3_matching_connectingCount
#print axioms k3_matching_half_iff
#print axioms pascalMod8_rec
#print axioms matching_mod4_congr_even
#print axioms matching_mod4_congr_odd
#print axioms matching_mod24_not_dvd
#print axioms matching_mod24_pairs_not_half
#print axioms matching_mod24_not_half
end OMA.S_half_connected_spanning_subgraphs.MatchingJoinMod24
