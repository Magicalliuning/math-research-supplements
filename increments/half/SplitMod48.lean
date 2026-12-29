import SplitMod24

/-! Exact closed-form modulo-`2^(cost r + 4)` formula and period-48 2-adic valuation
classification for complete split graphs `K_r ∨ I_k` (`joinInd (⊤ : SimpleGraph (Fin r)) k`),
extending `SplitMod24` from 21/24 (87.5%) to **43/48 residue classes unconditionally**
(newly closing `r ≡ 0 (mod 48)` for all `k`) and **186/192 = 31/32 (96.875%) of all
`(r mod 48, k mod 4)` pairs**.

Main results:
* `even_card_dvd_shapeTerm_mod16`: for `r ≥ 5`, `k ≥ r`, every even-block shape is
  divisible by `2 ^ (cost r + 4)`.
* `connectingCount_mod_ABC`: for `r ≥ 5`, `k ≥ r`, `connectingCount (K_r ∨ I_k)` modulo
  `2 ^ (cost r + 4)` is determined solely by the three odd-block shape families
  `A = (2^a, 1^{r-2a})`, `B = (3, 2^a, 1^{r-3-2a})`, and `C = (4, 2^a, 1^{r-4-2a})`.
* `split_mod16_congr`: exact congruence modulo `2 ^ (cost r + 4)` factoring out
  `2 ^ cost r * oddFact r` cleanly from all three families via `V, U, S2, S3, E0, E1`.
* `S2_coupled_rec`, `S3_coupled_rec`, `E0_rec`, `E1_coupled_rec`: exact integer
  recurrences giving pure period `48` modulo `16` for `(V, U, S2, S3)` and pure period
  `12` modulo `4` for `(E0, E1)`.
* `split_mod48_zero_not_half`: `¬ IsHalfConnected (K_r ∨ I_k)` for all `r ≥ 4` with
  `r % 48 = 0` and all `k : ℕ`.
* `split_mod48_not_half`: `¬ IsHalfConnected (K_r ∨ I_k)` for all `r ≥ 4` with
  `r % 48 ∉ {11, 12, 24, 35, 36}` (43 of 48 residue classes) and all `k : ℕ`.
* `split_mod48_pairs_not_half`: `¬ IsHalfConnected (K_r ∨ I_k)` for all `r ≥ 4` and all
  `k : ℕ` outside the 6 surviving `(r % 48, k % 4)` pairs
  `{(11, 2), (12, 0), (24, 1), (24, 3), (35, 0), (36, 0)}` (186/192 = 31/32 pairs). -/
namespace OMA.S_half_connected_spanning_subgraphs.SplitMod48
open SimpleGraph Finset Colors Stars Joins SplitClique SplitMod24
open scoped Classical

/-! ### Part 1: Even-block and high-excess odd-block vanishing modulo `2 ^ (cost r + 4)` -/

private lemma multiset_edge_sum_ge_sum_sub_card (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.sum - s.card ≤ (s.map (fun x => x * (x - 1) / 2)).sum := by
  have hstep : ∀ x : ℕ, 0 < x → x ≤ x * (x - 1) / 2 + 1 := by
    intro x hx
    rcases x with _ | _ | x
    · omega
    · simp
    · have : 2 * (x + 1) ≤ (x + 2) * (x + 1) := by nlinarith
      have : x + 1 ≤ (x + 2) * (x + 1) / 2 := by omega
      simpa only [Nat.add_sub_cancel] using Nat.add_le_add_right this 1
  have hsum_le : s.sum ≤ (s.map (fun x => x * (x - 1) / 2)).sum + s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.card_cons]
      have ha := hstep a (hpos a (Multiset.mem_cons_self _ _))
      have ht := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      omega
  omega

/-- For `r ≥ 5` and `k ≥ r`, every even-block shape term is divisible by `2 ^ (cost r + 4)`. -/
lemma even_card_dvd_shapeTerm_mod16 {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r) (hev : Even lam.card) :
    (2 : ℤ) ^ (cost r + 4) ∣ shapeTerm r k lam := by
  have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
  have hw_mod := shapeWeight_mod_two lam hpos
  have hw_even : 2 ∣ shapeWeight lam := by
    obtain ⟨u, hu⟩ := hev
    unfold Nat.ModEq at hw_mod
    omega
  have hwk : 2 ^ k ∣ (shapeWeight lam) ^ k := pow_dvd_pow_of_dvd hw_even k
  have hcard_ne : lam.card ≠ 0 := by
    intro h0
    have : lam = 0 := Multiset.card_eq_zero.mp h0
    subst this; simp at hsum; omega
  suffices hd_nat : 2 ^ (cost r + 4) ∣ shapeCoeff r lam * (shapeWeight lam) ^ k by
    have hd_int : (2 : ℤ) ^ (cost r + 4) ∣ ((shapeCoeff r lam * (shapeWeight lam) ^ k : ℕ) : ℤ) := by
      exact_mod_cast hd_nat
    unfold shapeTerm
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    simpa [Nat.cast_mul, Nat.cast_pow] using hd_int
  have hcost_bs := cost_add_bitSum r
  have hbs_pos : 1 ≤ bitSum r := bitSum_pos (by omega)
  have hedge := multiset_edge_sum_ge_sum_sub_card lam hpos
  rw [hsum] at hedge
  by_cases hc6 : 6 ≤ lam.card
  · -- (lam.card - 1)! is divisible by 5! = 120, hence by 8 = 2^3
    have h8f : 2 ^ 3 ∣ (lam.card - 1).factorial := by
      have h5 : (5 : ℕ).factorial ∣ (lam.card - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      exact dvd_trans (by decide : 2 ^ 3 ∣ (5 : ℕ).factorial) h5
    have h8c : 2 ^ 3 ∣ shapeCoeff r lam := by
      unfold shapeCoeff
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h8f _) _
    have hpow : 2 ^ (cost r + 4) ∣ 2 ^ (3 + k) :=
      Nat.pow_dvd_pow 2 (by omega)
    exact dvd_trans hpow (by rw [pow_add]; exact mul_dvd_mul h8c hwk)
  · obtain ⟨u, hu⟩ := hev
    have hc24 : lam.card = 2 ∨ lam.card = 4 := by omega
    rcases hc24 with hc2 | hc4
    · -- lam.card = 2: edge sum ≥ r - 2 ≥ 3, so 2^3 ∣ shapeCoeff
      have h8e : 2 ^ 3 ∣ 2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum :=
        Nat.pow_dvd_pow 2 (by omega)
      have h8c : 2 ^ 3 ∣ shapeCoeff r lam := by
        unfold shapeCoeff; exact dvd_mul_of_dvd_right h8e _
      have hpow : 2 ^ (cost r + 4) ∣ 2 ^ (3 + k) := Nat.pow_dvd_pow 2 (by omega)
      exact dvd_trans hpow (by rw [pow_add]; exact mul_dvd_mul h8c hwk)
    · -- lam.card = 4: 2 ∣ 3! and edge sum ≥ r - 4
      have h2f : 2 ∣ (lam.card - 1).factorial := by
        rw [hc4]; decide
      by_cases hr6 : 6 ≤ r
      · have h4e : 2 ^ 2 ∣ 2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum :=
          Nat.pow_dvd_pow 2 (by omega)
        have h8c : 2 ^ 3 ∣ shapeCoeff r lam := by
          unfold shapeCoeff
          rw [mul_assoc, show (2 : ℕ) ^ 3 = 2 * 2 ^ 2 by decide]
          exact dvd_mul_of_dvd_right (mul_dvd_mul h2f h4e) _
        have hpow : 2 ^ (cost r + 4) ∣ 2 ^ (3 + k) := Nat.pow_dvd_pow 2 (by omega)
        exact dvd_trans hpow (by rw [pow_add]; exact mul_dvd_mul h8c hwk)
      · -- r = 5: bitSum 5 = 2, edge sum ≥ 1, so 2^2 ∣ shapeCoeff and 2 + k ≥ cost 5 + 4
        have hr5 : r = 5 := by omega
        have hbs5 : bitSum 5 = 2 := by
          rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, bitSum_odd, bitSum_two]
        have h2e : 2 ∣ 2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum :=
          dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
        have h4c : 2 ^ 2 ∣ shapeCoeff r lam := by
          unfold shapeCoeff
          rw [mul_assoc, show (2 : ℕ) ^ 2 = 2 * 2 by decide]
          exact dvd_mul_of_dvd_right (mul_dvd_mul h2f h2e) _
        have hpow : 2 ^ (cost r + 4) ∣ 2 ^ (2 + k) := by
          rw [hr5] at hcost_bs ⊢
          exact Nat.pow_dvd_pow 2 (by omega)
        exact dvd_trans hpow (by rw [pow_add]; exact mul_dvd_mul h4c hwk)

/-- Family C: odd-block partitions of `r` with one block of size `4`, `a` blocks of size `2`,
and `r - 4 - 2a` blocks of size `1`. -/
def shapeC (r a : ℕ) : Multiset ℕ :=
  4 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 4 - 2 * a) 1)

def idxC (r : ℕ) : Finset ℕ :=
  (range ((r - 4) / 2 + 1)).filter (fun a => Odd (r - 3 - a))

lemma shapeC_count_two (r a : ℕ) : (shapeC r a).count 2 = a := by
  simp [shapeC, Multiset.count_replicate]

lemma shapeC_count_three (r a : ℕ) : (shapeC r a).count 3 = 0 := by
  simp [shapeC, Multiset.count_replicate]

lemma shapeC_count_four (r a : ℕ) : (shapeC r a).count 4 = 1 := by
  simp [shapeC, Multiset.count_replicate]

lemma shapeA_count_four (r a : ℕ) : (shapeA r a).count 4 = 0 := by
  simp [shapeA, Multiset.count_replicate]

lemma shapeB_count_four (r a : ℕ) : (shapeB r a).count 4 = 0 := by
  simp [shapeB, Multiset.count_replicate]

lemma shapeC_inj (r : ℕ) : Function.Injective (shapeC r) := by
  intro a b h
  have := congrArg (fun m : Multiset ℕ => m.count 2) h
  simpa [shapeC_count_two] using this

lemma disjoint_image_AC (r : ℕ) :
    Disjoint ((idxA r).image (shapeA r)) ((idxC r).image (shapeC r)) := by
  rw [Finset.disjoint_left]
  intro lam hA hC
  obtain ⟨a, _, rfl⟩ := mem_image.mp hA
  obtain ⟨b, _, hEq⟩ := mem_image.mp hC
  have := congrArg (fun m : Multiset ℕ => m.count 4) hEq
  simp [shapeA_count_four, shapeC_count_four] at this

lemma disjoint_image_BC (r : ℕ) :
    Disjoint ((idxB r).image (shapeB r)) ((idxC r).image (shapeC r)) := by
  rw [Finset.disjoint_left]
  intro lam hB hC
  obtain ⟨a, _, rfl⟩ := mem_image.mp hB
  obtain ⟨b, _, hEq⟩ := mem_image.mp hC
  have := congrArg (fun m : Multiset ℕ => m.count 4) hEq
  simp [shapeB_count_four, shapeC_count_four] at this

lemma shapeC_mem_shapes {r a : ℕ} (hr : 4 ≤ r) (ha : a ∈ idxC r) :
    shapeC r a ∈ shapes r := by
  have ha' : a < (r - 4) / 2 + 1 := mem_range.mp (mem_filter.mp ha).1
  rw [mem_shapes_iff]
  refine ⟨?_, ?_⟩
  · unfold shapeC
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · intro x hx
    unfold shapeC at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · decide
    · rcases Multiset.mem_add.mp hx' with h | h <;>
        rw [(Multiset.mem_replicate.mp h).2] <;> decide

private lemma block_excess_ge_four (x : ℕ) (hx : 5 ≤ x) :
    x + 4 ≤ x * (x - 1) / 2 + bitSum x := by
  rcases x with _ | _ | _ | _ | _ | x
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hmul : 2 * (x + 5 + 4) ≤ (x + 5) * (x + 4) := by nlinarith
    have hdiv : x + 5 + 4 ≤ (x + 5) * (x + 4) / 2 := by omega
    simpa only [Nat.add_sub_cancel] using hdiv.trans (Nat.le_add_right _ _)

private lemma multiset_excess_ge_sum' (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.sum ≤ (s.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    have h1 := block_excess_nonneg a (hpos a (Multiset.mem_cons_self _ _))
    have h2 := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    omega

private lemma odd_high_excess_dvd_shapeTerm_mod16 {r k : ℕ} (hr : 1 ≤ r)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r) (hodd : Odd lam.card)
    (hex : (∃ x ∈ lam, 5 ≤ x) ∨ 2 ≤ lam.count 4 ∨ (1 ≤ lam.count 4 ∧ 1 ≤ lam.count 3) ∨ 2 ≤ lam.count 3) :
    (2 : ℤ) ^ (cost r + 4) ∣ shapeTerm r k lam := by
  have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
  have hex4 : r + 4 ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
    rcases hex with ⟨x0, hx0, hx5⟩ | hc4 | ⟨hc4, hc3⟩ | hc3
    · obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_four x0 hx5
      have h2 := multiset_excess_ge_sum' rest (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      omega
    · have h4_1 : 4 ∈ lam := Multiset.count_pos.mp (by omega)
      obtain ⟨rest1, rfl⟩ := Multiset.exists_cons_of_mem h4_1
      simp only [Multiset.count_cons_self] at hc4
      have h4_2 : 4 ∈ rest1 := Multiset.count_pos.mp (by omega)
      obtain ⟨rest2, rfl⟩ := Multiset.exists_cons_of_mem h4_2
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_three 4 (by decide)
      have h2 := multiset_excess_ge_sum' rest2
        (fun y hy => hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)))
      omega
    · have h4_1 : 4 ∈ lam := Multiset.count_pos.mp (by omega)
      obtain ⟨rest1, rfl⟩ := Multiset.exists_cons_of_mem h4_1
      have h3_1 : 3 ∈ rest1 := Multiset.count_pos.mp (by
        have hne : (3 : ℕ) ≠ 4 := by decide
        rw [Multiset.count_cons_of_ne hne] at hc3
        omega)
      obtain ⟨rest2, rfl⟩ := Multiset.exists_cons_of_mem h3_1
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_three 4 (by decide)
      have h1b := block_excess_ge_two 3 (by decide)
      have h2 := multiset_excess_ge_sum' rest2
        (fun y hy => hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)))
      omega
    · have h3_1 : 3 ∈ lam := Multiset.count_pos.mp (by omega)
      obtain ⟨rest1, rfl⟩ := Multiset.exists_cons_of_mem h3_1
      simp only [Multiset.count_cons_self] at hc3
      have h3_2 : 3 ∈ rest1 := Multiset.count_pos.mp (by omega)
      obtain ⟨rest2, rfl⟩ := Multiset.exists_cons_of_mem h3_2
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_two 3 (by decide)
      have h2 := multiset_excess_ge_sum' rest2
        (fun y hy => hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)))
      omega
  have hv := v2_shapeCoeff_odd_ge hr lam hsum hpos hodd
  have hne := shapeCoeff_ne_zero lam hsum hpos
  have hv_fac : cost r + 4 ≤ (shapeCoeff r lam).factorization 2 := by
    change cost r + 4 ≤ v2 (shapeCoeff r lam)
    omega
  have hd_nat : 2 ^ (cost r + 4) ∣ shapeCoeff r lam :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hv_fac
  have hd_int : (2 : ℤ) ^ (cost r + 4) ∣ (shapeCoeff r lam : ℤ) := by exact_mod_cast hd_nat
  unfold shapeTerm
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_int _) _

private lemma multiset_eq_rep1234 (s : Multiset ℕ)
    (hpos : ∀ x ∈ s, 0 < x) (hle : ∀ x ∈ s, x ≤ 4) :
    s = Multiset.replicate (s.count 4) 4 + Multiset.replicate (s.count 3) 3 +
        Multiset.replicate (s.count 2) 2 + Multiset.replicate (s.count 1) 1 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases hx : x ∈ s
  · have h1 := hpos x hx
    have h4 := hle x hx
    rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl <;> simp
  · have hc0 : s.count x = 0 := Multiset.count_eq_zero.mpr hx
    by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> by_cases h3 : x = 3 <;> by_cases h4 : x = 4 <;>
      simp_all

private lemma shape_outside_ABC_vanishes {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (hnotA : lam ∉ (idxA r).image (shapeA r))
    (hnotB : lam ∉ (idxB r).image (shapeB r))
    (hnotC : lam ∉ (idxC r).image (shapeC r)) :
    (2 : ℤ) ^ (cost r + 4) ∣ shapeTerm r k lam := by
  by_cases hev : Even lam.card
  · exact even_card_dvd_shapeTerm_mod16 hr hk hlam hev
  · have hodd : Odd lam.card := Nat.not_even_iff_odd.mp hev
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    by_cases hge5 : ∃ x ∈ lam, 5 ≤ x
    · exact odd_high_excess_dvd_shapeTerm_mod16 (by omega) hlam hodd (Or.inl hge5)
    by_cases hc4 : 2 ≤ lam.count 4
    · exact odd_high_excess_dvd_shapeTerm_mod16 (by omega) hlam hodd (Or.inr (Or.inl hc4))
    by_cases hc43 : 1 ≤ lam.count 4 ∧ 1 ≤ lam.count 3
    · exact odd_high_excess_dvd_shapeTerm_mod16 (by omega) hlam hodd (Or.inr (Or.inr (Or.inl hc43)))
    by_cases hc3 : 2 ≤ lam.count 3
    · exact odd_high_excess_dvd_shapeTerm_mod16 (by omega) hlam hodd (Or.inr (Or.inr (Or.inr hc3)))
    exfalso
    have hle4 : ∀ x ∈ lam, x ≤ 4 := by
      intro x hx; by_contra hgt; exact hge5 ⟨x, hx, by omega⟩
    have hlam_eq := multiset_eq_rep1234 lam hpos hle4
    set c4 := lam.count 4
    set c3 := lam.count 3
    set c2 := lam.count 2
    set c1 := lam.count 1
    have hsum_eq : 4 * c4 + 3 * c3 + 2 * c2 + c1 = r := by
      have hs := congrArg Multiset.sum hlam_eq
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      omega
    have hcard_eq : c4 + c3 + c2 + c1 = lam.card := by
      have hc := congrArg Multiset.card hlam_eq
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      omega
    rcases (show c4 = 0 ∨ c4 = 1 by omega) with hc4_0 | hc4_1
    · rcases (show c3 = 0 ∨ c3 = 1 by omega) with hc3_0 | hc3_1
      · apply hnotA
        refine mem_image.mpr ⟨c2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
        · have : r - c2 = lam.card := by omega
          rwa [this]
        · rw [hlam_eq, hc4_0, hc3_0, show c1 = r - 2 * c2 by omega]
          simp [shapeA]
      · apply hnotB
        refine mem_image.mpr ⟨c2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
        · have : r - 2 - c2 = lam.card := by omega
          rwa [this]
        · rw [hlam_eq, hc4_0, hc3_1, show c1 = r - 3 - 2 * c2 by omega]
          simp [shapeB]
    · have hc3_0 : c3 = 0 := by omega
      apply hnotC
      refine mem_image.mpr ⟨c2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have : r - 3 - c2 = lam.card := by omega
        rwa [this]
      · rw [hlam_eq, hc4_1, hc3_0, show c1 = r - 4 - 2 * c2 by omega]
        simp [shapeC]

/-- Exact shape truncation modulo `2 ^ (cost r + 4)`: only Families A, B, and C survive. -/
lemma connectingCount_mod_ABC {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
    (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) +
      (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) +
      (∑ a ∈ idxC r, shapeTerm r k (shapeC r a))
    [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  rw [connectingCount_eq_sum_shapes (by omega)]
  let Aset := (idxA r).image (shapeA r)
  let Bset := (idxB r).image (shapeB r)
  let Cset := (idxC r).image (shapeC r)
  let ABC := Aset ∪ Bset ∪ Cset
  have hsub : ABC ⊆ shapes r := by
    intro lam hmem
    rcases mem_union.mp hmem with hAB | hC
    · rcases mem_union.mp hAB with hA | hB
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA; exact shapeA_mem_shapes ha
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hB; exact shapeB_mem_shapes (by omega) ha
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hC; exact shapeC_mem_shapes (by omega) ha
  have hsplit : ∑ lam ∈ shapes r, shapeTerm r k lam =
      (∑ lam ∈ ABC, shapeTerm r k lam) + ∑ lam ∈ shapes r \ ABC, shapeTerm r k lam := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
  have hdvd_rest : (2 : ℤ) ^ (cost r + 4) ∣ ∑ lam ∈ shapes r \ ABC, shapeTerm r k lam := by
    refine dvd_sum fun lam hmem => ?_
    have ⟨hs, hnot⟩ := mem_sdiff.mp hmem
    simp only [ABC, Aset, Bset, Cset, mem_union, not_or] at hnot
    exact shape_outside_ABC_vanishes hr hk hs hnot.1.1 hnot.1.2 hnot.2
  have hdisj_ABC : Disjoint (Aset ∪ Bset) Cset :=
    Finset.disjoint_union_left.mpr ⟨disjoint_image_AC r, disjoint_image_BC r⟩
  have hABC_sum : ∑ lam ∈ ABC, shapeTerm r k lam =
      (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) +
        (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) +
        (∑ a ∈ idxC r, shapeTerm r k (shapeC r a)) := by
    dsimp only [ABC]
    rw [sum_union hdisj_ABC, sum_union (disjoint_image_AB r),
      sum_image (fun x _ y _ h => shapeA_inj r h),
      sum_image (fun x _ y _ h => shapeB_inj r h),
      sum_image (fun x _ y _ h => shapeC_inj r h)]
  rw [hsplit, hABC_sum, Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := hdvd_rest
  exact ⟨-q, by linarith⟩

/-! ### Part 2: Exact mod-16 closed forms for Families A, B, and C -/

def S2 (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Odd, n ^ 2 * n.choose (r - n)

def S3 (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Odd, n ^ 3 * n.choose (r - n)

def E0 (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Even, n.choose (r - n)

def E1 (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Even, n * n.choose (r - n)

def famA16 (r k : ℕ) : ℤ :=
  match k % 4 with
  | 0 => (S3 r : ℤ)
  | 1 => 2 * (r : ℤ) * (S3 r : ℤ) - (V r : ℤ)
  | 2 => 4 * (r : ℤ) ^ 2 * (S3 r : ℤ) - 4 * (r : ℤ) * (V r : ℤ) + (U r : ℤ)
  | _ => 8 * (r : ℤ) ^ 3 * (S3 r : ℤ) - 12 * (r : ℤ) ^ 2 * (V r : ℤ) +
          6 * (r : ℤ) * (U r : ℤ) - (S2 r : ℤ)

def famB16 (r k : ℕ) : ℤ :=
  if k % 2 = 0 then -4 * (E0 (r - 3) : ℤ)
  else -4 * ((2 * (r : ℤ) + 1) * (E0 (r - 3) : ℤ) - (E1 (r - 3) : ℤ))

private lemma odd_pow4_mod_16 {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) :
    w ^ 4 ≡ 1 [ZMOD 16] := by
  obtain ⟨m, rfl⟩ := hw
  rw [Int.modEq_iff_dvd]
  have h1 : (1 : ℤ) - (2 * m + 1) ^ 4 = -8 * m * (m + 1) * (2 * m ^ 2 + 2 * m + 1) := by ring
  rw [h1]
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨-t * (2 * t + 1) * (2 * (2 * t) ^ 2 + 2 * (2 * t) + 1), by ring⟩
  · exact ⟨-(2 * t + 1) * (t + 1) * (2 * (2 * t + 1) ^ 2 + 2 * (2 * t + 1) + 1), by ring⟩

private lemma odd_pow_mod_16 {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) (k : ℕ) :
    w ^ k ≡ w ^ (k % 4) [ZMOD 16] := by
  have h4 := odd_pow4_mod_16 hw
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have hq : (w ^ 4) ^ (k / 4) ≡ (1 : ℤ) ^ (k / 4) [ZMOD 16] := h4.pow (k / 4)
  rw [one_pow] at hq
  simpa using hq.mul_right (w ^ (k % 4))

private lemma odd_sq_mod_4 {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) :
    w ^ 2 ≡ 1 [ZMOD 4] := by
  obtain ⟨m, rfl⟩ := hw
  rw [Int.modEq_iff_dvd]
  exact ⟨-(m * (m + 1)), by ring⟩

private lemma odd_pow_mod_4 {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) (k : ℕ) :
    w ^ k ≡ (if k % 2 = 0 then 1 else w) [ZMOD 4] := by
  have h2 := odd_sq_mod_4 hw
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have hq : (w ^ 2) ^ (k / 2) ≡ (1 : ℤ) ^ (k / 2) [ZMOD 4] := h2.pow (k / 2)
  rw [one_pow] at hq
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h0 | h1
  · rw [h0, if_pos rfl, pow_zero]; simpa using hq
  · rw [h1, if_neg (by omega), pow_one]; simpa using hq.mul_right w

private lemma odd_pow_mod_2 {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) (k : ℕ) :
    w ^ k ≡ 1 [ZMOD 2] := by
  obtain ⟨m, rfl⟩ := hw
  have h1 : (2 * m + 1 : ℤ) ≡ 1 [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-m, by ring⟩
  simpa using h1.pow k

private lemma modEq_scale_pow_cost_16 {r : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD 16]) :
    (2 : ℤ) ^ cost r * x ≡ (2 : ℤ) ^ cost r * y [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  have hpow : (2 : ℤ) ^ (cost r + 4) = (2 : ℤ) ^ cost r * 16 := by rw [pow_add]; norm_num
  rw [hpow]
  calc (2 : ℤ) ^ cost r * y - (2 : ℤ) ^ cost r * x
      = (2 : ℤ) ^ cost r * (y - x) := by ring
    _ = (2 : ℤ) ^ cost r * (16 * q) := by rw [hq]
    _ = (2 : ℤ) ^ cost r * 16 * q := by ring

private lemma shapeA_term_mod16 {r k a : ℕ} (ha : a ∈ idxA r) :
    shapeTerm r k (shapeA r a) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) *
        (((r - a : ℕ) : ℤ) ^ 3 * ((2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ (k % 4)) *
          (((r - a).choose a : ℕ) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  have ha_lt : a < r / 2 + 1 := mem_range.mp (mem_filter.mp ha).1
  have hodd_n : Odd (r - a) := (mem_filter.mp ha).2
  have h2a : 2 * a ≤ r := by omega
  have hpos_n : 1 ≤ r - a := by obtain ⟨t, ht⟩ := hodd_n; omega
  have hcard : (shapeA r a).card = r - a := by
    unfold shapeA; simp only [Multiset.card_add, Multiset.card_replicate]; omega
  have hsgn : (-1 : ℤ) ^ ((shapeA r a).card - 1) = 1 := by
    rw [hcard]; obtain ⟨t, ht⟩ := hodd_n
    rw [ht, show 2 * t + 1 - 1 = 2 * t by omega, pow_mul]; norm_num
  have hw_eq : shapeWeight (shapeA r a) = r + a := by
    unfold shapeWeight shapeA; simp; omega
  have hcoeff_mul := shapeCoeff_shapeA_mul h2a hpos_n
  have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) := by
    have hmul_dvd : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) * (r - a) := by
      rw [hcoeff_mul]; exact dvd_mul_of_dvd_left (cost_dvd r) _
    have hcop : Nat.Coprime (2 ^ cost r) (r - a) := by
      refine Nat.Coprime.pow_left _ ?_
      rw [Nat.coprime_two_left]; exact hodd_n
    exact hcop.dvd_of_dvd_mul_right hmul_dvd
  set qA := shapeCoeff r (shapeA r a) / 2 ^ cost r
  have hqA_eq : 2 ^ cost r * qA = shapeCoeff r (shapeA r a) := Nat.mul_div_cancel' hdvd_c
  have hqA_mul : qA * (r - a) = oddFact r * (r - a).choose a := by
    have h1 : 2 ^ cost r * (qA * (r - a)) = 2 ^ cost r * (oddFact r * (r - a).choose a) := by
      calc 2 ^ cost r * (qA * (r - a))
          = (2 ^ cost r * qA) * (r - a) := by ring
        _ = shapeCoeff r (shapeA r a) * (r - a) := by rw [hqA_eq]
        _ = r.factorial * (r - a).choose a := hcoeff_mul
        _ = (2 ^ cost r * oddFact r) * (r - a).choose a := by rw [pow_cost_mul_oddFact]
        _ = 2 ^ cost r * (oddFact r * (r - a).choose a) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r)) h1
  have hn_odd_z : ∃ m : ℤ, ((r - a : ℕ) : ℤ) = 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hodd_n; exact ⟨t, by exact_mod_cast ht⟩
  have hqA_mod16 : (qA : ℤ) ≡ (oddFact r : ℤ) * ((r - a : ℕ) : ℤ) ^ 3 * (((r - a).choose a : ℕ) : ℤ) [ZMOD 16] := by
    have h4 := odd_pow4_mod_16 hn_odd_z
    have h1 : (qA : ℤ) * 1 ≡ (qA : ℤ) * ((r - a : ℕ) : ℤ) ^ 4 [ZMOD 16] := h4.symm.mul_left (qA : ℤ)
    have h2 : (qA : ℤ) * ((r - a : ℕ) : ℤ) ^ 4 =
        ((qA * (r - a) : ℕ) : ℤ) * ((r - a : ℕ) : ℤ) ^ 3 := by push_cast; ring
    rw [mul_one, h2, hqA_mul] at h1
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h1
  have hw_z : ((shapeWeight (shapeA r a) : ℕ) : ℤ) = 2 * (r : ℤ) - ((r - a : ℕ) : ℤ) := by
    rw [hw_eq]; omega
  have hw_odd_z : ∃ m : ℤ, (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) = 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hodd_n; exact ⟨(r : ℤ) - (t : ℤ) - 1, by omega⟩
  have hwk_mod16 := odd_pow_mod_16 hw_odd_z k
  have hprod_mod16 : (qA : ℤ) * (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ k ≡
      (oddFact r : ℤ) * (((r - a : ℕ) : ℤ) ^ 3 * (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ (k % 4) *
        (((r - a).choose a : ℕ) : ℤ)) [ZMOD 16] := by
    have h := hqA_mod16.mul hwk_mod16
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hscale := modEq_scale_pow_cost_16 (r := r) hprod_mod16
  unfold shapeTerm
  rw [hsgn, one_mul, hw_z, ← hqA_eq]
  simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hscale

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

/-- Family A exact congruence modulo `2 ^ (cost r + 4)`. -/
lemma sum_familyA_mod16 {r k : ℕ} :
    (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * famA16 r k
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  have hsum1 : ∑ a ∈ idxA r, shapeTerm r k (shapeA r a) ≡
      ∑ a ∈ idxA r, (2 : ℤ) ^ cost r * (oddFact r : ℤ) *
        (((r - a : ℕ) : ℤ) ^ 3 * (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ (k % 4) *
          (((r - a).choose a : ℕ) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] :=
    finset_sum_modEq (idxA r) (fun _ ha => shapeA_term_mod16 ha)
  -- Reindex a ∈ idxA r <-> n = r - a ∈ (range (r + 1)).filter Odd (terms with r - n > n have choose = 0)
  have hreindex :
      (∑ a ∈ idxA r, (((r - a : ℕ) : ℤ) ^ 3 * (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ (k % 4) *
        (((r - a).choose a : ℕ) : ℤ))) =
      ∑ n ∈ (range (r + 1)).filter Odd,
        ((n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ (k % 4) * ((n.choose (r - n) : ℕ) : ℤ)) := by
    let g : ℕ → ℤ := fun n =>
      (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ (k % 4) * ((n.choose (r - n) : ℕ) : ℤ)
    have h1 : (∑ a ∈ idxA r, (((r - a : ℕ) : ℤ) ^ 3 * (2 * (r : ℤ) - ((r - a : ℕ) : ℤ)) ^ (k % 4) *
        (((r - a).choose a : ℕ) : ℤ))) = ∑ a ∈ idxA r, g (r - a) := by
      refine sum_congr rfl fun a ha => ?_
      have ha_lt : a < r / 2 + 1 := mem_range.mp (mem_filter.mp ha).1
      have hsub : r - (r - a) = a := by omega
      simp [g, hsub]
    rw [h1]
    have hinj : Set.InjOn (fun a => r - a) ↑(idxA r) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      omega
    rw [← sum_image (fun a ha b hb h => hinj ha hb h)]
    have hsub : (idxA r).image (fun a => r - a) ⊆ (range (r + 1)).filter Odd := by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp ha).2⟩
    refine sum_subset hsub fun n hn hnot => ?_
    have hn_le : n ≤ r := by have := mem_range.mp (mem_filter.mp hn).1; omega
    have hodd : Odd n := (mem_filter.mp hn).2
    have hgt : n < r - n := by
      by_contra hle
      apply hnot
      refine mem_image.mpr ⟨r - n, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      have : r - (r - n) = n := by omega
      rwa [this]
    simp [g, Nat.choose_eq_zero_of_lt hgt]
  rw [← mul_sum, hreindex] at hsum1
  -- Reduce the inner sum modulo 16 to famA16 r k using n^4 ≡ 1 mod 16 for odd n
  have hinner :
      (∑ n ∈ (range (r + 1)).filter Odd,
        ((n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ (k % 4) * ((n.choose (r - n) : ℕ) : ℤ))) ≡
      famA16 r k [ZMOD 16] := by
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h0 | h1 | h2 | h3
    · simp only [famA16, h0, pow_zero, mul_one, S3, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      rfl
    · simp only [famA16, h1, pow_one, S3, V, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hterm : ∀ n ∈ (range (r + 1)).filter Odd,
          (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) * ((n.choose (r - n) : ℕ) : ℤ) ≡
          2 * (r : ℤ) * ((n : ℤ) ^ 3 * ((n.choose (r - n) : ℕ) : ℤ)) -
            ((n.choose (r - n) : ℕ) : ℤ) [ZMOD 16] := by
        intro n hn
        obtain ⟨t, ht⟩ := (mem_filter.mp hn).2
        have h4 := odd_pow4_mod_16 (w := (n : ℤ)) ⟨(t : ℤ), by omega⟩
        have hsub : (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) = 2 * (r : ℤ) * (n : ℤ) ^ 3 - (n : ℤ) ^ 4 := by ring
        rw [hsub]
        have hdiff : 2 * (r : ℤ) * (n : ℤ) ^ 3 - (n : ℤ) ^ 4 ≡ 2 * (r : ℤ) * (n : ℤ) ^ 3 - 1 [ZMOD 16] :=
          Int.ModEq.sub_left _ h4
        simpa [sub_mul, mul_assoc] using hdiff.mul_right ((n.choose (r - n) : ℕ) : ℤ)
      have hs := finset_sum_modEq ((range (r + 1)).filter Odd) hterm
      simpa [sum_sub_distrib, ← mul_sum] using hs
    · simp only [famA16, h2, S3, V, U, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hterm : ∀ n ∈ (range (r + 1)).filter Odd,
          (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ 2 * ((n.choose (r - n) : ℕ) : ℤ) ≡
          4 * (r : ℤ) ^ 2 * ((n : ℤ) ^ 3 * ((n.choose (r - n) : ℕ) : ℤ)) -
            4 * (r : ℤ) * ((n.choose (r - n) : ℕ) : ℤ) +
            ((n : ℤ) * ((n.choose (r - n) : ℕ) : ℤ)) [ZMOD 16] := by
        intro n hn
        obtain ⟨t, ht⟩ := (mem_filter.mp hn).2
        have h4 := odd_pow4_mod_16 (w := (n : ℤ)) ⟨(t : ℤ), by omega⟩
        have hexp : (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ 2 =
            4 * (r : ℤ) ^ 2 * (n : ℤ) ^ 3 - 4 * (r : ℤ) * (n : ℤ) ^ 4 + (n : ℤ) * (n : ℤ) ^ 4 := by ring
        rw [hexp]
        have h4a : 4 * (r : ℤ) * (n : ℤ) ^ 4 ≡ 4 * (r : ℤ) * 1 [ZMOD 16] := h4.mul_left _
        have h4b : (n : ℤ) * (n : ℤ) ^ 4 ≡ (n : ℤ) * 1 [ZMOD 16] := h4.mul_left _
        have hcomb := (Int.ModEq.sub_left (4 * (r : ℤ) ^ 2 * (n : ℤ) ^ 3) h4a).add h4b
        simpa [add_mul, sub_mul, mul_assoc] using hcomb.mul_right ((n.choose (r - n) : ℕ) : ℤ)
      have hs := finset_sum_modEq ((range (r + 1)).filter Odd) hterm
      simpa [sum_add_distrib, sum_sub_distrib, ← mul_sum] using hs
    · simp only [famA16, h3, S3, V, U, S2, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hterm : ∀ n ∈ (range (r + 1)).filter Odd,
          (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ 3 * ((n.choose (r - n) : ℕ) : ℤ) ≡
          8 * (r : ℤ) ^ 3 * ((n : ℤ) ^ 3 * ((n.choose (r - n) : ℕ) : ℤ)) -
            12 * (r : ℤ) ^ 2 * ((n.choose (r - n) : ℕ) : ℤ) +
            6 * (r : ℤ) * ((n : ℤ) * ((n.choose (r - n) : ℕ) : ℤ)) -
            ((n : ℤ) ^ 2 * ((n.choose (r - n) : ℕ) : ℤ)) [ZMOD 16] := by
        intro n hn
        obtain ⟨t, ht⟩ := (mem_filter.mp hn).2
        have h4 := odd_pow4_mod_16 (w := (n : ℤ)) ⟨(t : ℤ), by omega⟩
        have hexp : (n : ℤ) ^ 3 * (2 * (r : ℤ) - (n : ℤ)) ^ 3 =
            8 * (r : ℤ) ^ 3 * (n : ℤ) ^ 3 - 12 * (r : ℤ) ^ 2 * (n : ℤ) ^ 4 +
            6 * (r : ℤ) * (n : ℤ) * (n : ℤ) ^ 4 - (n : ℤ) ^ 2 * (n : ℤ) ^ 4 := by ring
        rw [hexp]
        have h4a : 12 * (r : ℤ) ^ 2 * (n : ℤ) ^ 4 ≡ 12 * (r : ℤ) ^ 2 * 1 [ZMOD 16] := h4.mul_left _
        have h4b : 6 * (r : ℤ) * (n : ℤ) * (n : ℤ) ^ 4 ≡ 6 * (r : ℤ) * (n : ℤ) * 1 [ZMOD 16] := h4.mul_left _
        have h4c : (n : ℤ) ^ 2 * (n : ℤ) ^ 4 ≡ (n : ℤ) ^ 2 * 1 [ZMOD 16] := h4.mul_left _
        have hcomb := ((Int.ModEq.sub_left (8 * (r : ℤ) ^ 3 * (n : ℤ) ^ 3) h4a).add h4b).sub h4c
        simpa [add_mul, sub_mul, mul_assoc] using hcomb.mul_right ((n.choose (r - n) : ℕ) : ℤ)
      have hs := finset_sum_modEq ((range (r + 1)).filter Odd) hterm
      simpa [sum_add_distrib, sum_sub_distrib, ← mul_sum] using hs
  have hscale := modEq_scale_pow_cost_16 (r := r) (hinner.mul_left (oddFact r : ℤ))
  simpa [mul_assoc] using hsum1.trans (by simpa [mul_assoc] using hscale)

/-- Family B exact congruence modulo `2 ^ (cost r + 4)`. -/
lemma sum_familyB_mod16 {r k : ℕ} (hr : 3 ≤ r) :
    (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * famB16 r k
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  have hterm : ∀ a ∈ idxB r,
      shapeTerm r k (shapeB r a) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) *
        (-4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) *
          (((r - 3 - a).choose a : ℕ) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
    intro a ha
    have ha_lt : a < (r - 3) / 2 + 1 := mem_range.mp (mem_filter.mp ha).1
    have hodd_l : Odd (r - 2 - a) := (mem_filter.mp ha).2
    have h2a3 : 2 * a + 3 ≤ r := by omega
    have hcard : (shapeB r a).card = r - 2 - a := by
      unfold shapeB; simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
    have hsgn : (-1 : ℤ) ^ ((shapeB r a).card - 1) = 1 := by
      rw [hcard]; obtain ⟨t, ht⟩ := hodd_l
      rw [ht, show 2 * t + 1 - 1 = 2 * t by omega, pow_mul]; norm_num
    have hw_eq : shapeWeight (shapeB r a) = r + 4 + a := by
      unfold shapeWeight shapeB; simp; omega
    have hmul3 := three_mul_shapeCoeff_shapeB h2a3
    have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeB r a) := by
      have h3dvd : 2 ^ cost r ∣ 3 * shapeCoeff r (shapeB r a) := by
        rw [hmul3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (cost_dvd r) 4) _
      have hcop : Nat.Coprime (2 ^ cost r) 3 := (by decide : Nat.Coprime 2 3).pow_left _
      exact hcop.dvd_of_dvd_mul_left h3dvd
    set qB := shapeCoeff r (shapeB r a) / 2 ^ cost r
    have hqB_eq : 2 ^ cost r * qB = shapeCoeff r (shapeB r a) := Nat.mul_div_cancel' hdvd_c
    have hqB_mul3 : 3 * qB = 4 * oddFact r * (r - 3 - a).choose a := by
      have h1 : 2 ^ cost r * (3 * qB) = 2 ^ cost r * (4 * oddFact r * (r - 3 - a).choose a) := by
        calc 2 ^ cost r * (3 * qB)
            = 3 * (2 ^ cost r * qB) := by ring
          _ = 3 * shapeCoeff r (shapeB r a) := by rw [hqB_eq]
          _ = 4 * r.factorial * (r - 3 - a).choose a := hmul3
          _ = 4 * (2 ^ cost r * oddFact r) * (r - 3 - a).choose a := by rw [pow_cost_mul_oddFact]
          _ = 2 ^ cost r * (4 * oddFact r * (r - 3 - a).choose a) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r)) h1
    have hqB_mod16 : (qB : ℤ) ≡ -4 * (oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ) [ZMOD 16] := by
      have h11 : (qB : ℤ) ≡ 11 * (3 * (qB : ℤ)) [ZMOD 16] := by
        rw [Int.modEq_iff_dvd]; exact ⟨2 * (qB : ℤ), by ring⟩
      have h3z : 3 * (qB : ℤ) = 4 * (oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ) := by
        exact_mod_cast hqB_mul3
      rw [h3z] at h11
      have h44 : 11 * (4 * (oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ)) ≡
          -4 * (oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ) [ZMOD 16] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-3 * (oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ), by ring⟩
      exact h11.trans h44
    have hw_z : ((shapeWeight (shapeB r a) : ℕ) : ℤ) = 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ) := by
      rw [hw_eq]; omega
    have hw_odd_z : ∃ m : ℤ, (2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) = 2 * m + 1 := by
      obtain ⟨t, ht⟩ := hodd_l
      exact ⟨(r : ℤ) - (t : ℤ), by omega⟩
    have hwk4 := odd_pow_mod_4 hw_odd_z k
    have hmul4 : -4 * ((2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) ^ k) ≡
        -4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) [ZMOD 16] := by
      rw [Int.modEq_iff_dvd] at hwk4 ⊢
      obtain ⟨t, ht⟩ := hwk4
      exact ⟨-t, by linarith⟩
    have hprod_mod16 : (qB : ℤ) * (2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) ^ k ≡
        (oddFact r : ℤ) * (-4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) *
          (((r - 3 - a).choose a : ℕ) : ℤ)) [ZMOD 16] := by
      have h1 := hqB_mod16.mul_right ((2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) ^ k)
      have h2 := hmul4.mul_left ((oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ))
      have h1' : (qB : ℤ) * (2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) ^ k ≡
          ((oddFact r : ℤ) * (((r - 3 - a).choose a : ℕ) : ℤ)) *
            (-4 * (2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) ^ k) [ZMOD 16] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1'.trans h2
    have hscale := modEq_scale_pow_cost_16 (r := r) hprod_mod16
    unfold shapeTerm
    rw [hsgn, one_mul, hw_z, ← hqB_eq]
    simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hscale
  have hsum1 := finset_sum_modEq (idxB r) hterm
  rw [← mul_sum] at hsum1
  -- Reindex a ∈ idxB r <-> u = r - 3 - a ∈ (range (r - 3 + 1)).filter Even
  have hreindex :
      (∑ a ∈ idxB r, (-4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) *
        (((r - 3 - a).choose a : ℕ) : ℤ))) = famB16 r k := by
    let m := r - 3
    let g : ℕ → ℤ := fun u =>
      -4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - (u : ℤ)) * ((u.choose (m - u) : ℕ) : ℤ)
    have h1 : (∑ a ∈ idxB r, (-4 * (if k % 2 = 0 then 1 else 2 * (r : ℤ) + 1 - ((r - 3 - a : ℕ) : ℤ)) *
        (((r - 3 - a).choose a : ℕ) : ℤ))) = ∑ a ∈ idxB r, g (m - a) := by
      refine sum_congr rfl fun a ha => ?_
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      have hsub : m - (m - a) = a := by omega
      simp [g, m, hsub]
    rw [h1]
    have hinj : Set.InjOn (fun a => m - a) ↑(idxB r) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      omega
    rw [← sum_image (fun a ha b hb h => hinj ha hb h)]
    have hsub : (idxB r).image (fun a => m - a) ⊆ (range (m + 1)).filter Even := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      obtain ⟨t, ht⟩ := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨t, by omega⟩⟩
    have hsum_even : ∑ u ∈ (idxB r).image (fun a => m - a), g u =
        ∑ u ∈ (range (m + 1)).filter Even, g u := by
      refine sum_subset hsub fun u hu hnot => ?_
      have hu_le : u ≤ m := by have := mem_range.mp (mem_filter.mp hu).1; omega
      obtain ⟨t, ht⟩ := (mem_filter.mp hu).2
      have hgt : u < m - u := by
        by_contra hle
        apply hnot
        refine mem_image.mpr ⟨m - u, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨t, by omega⟩⟩, by omega⟩
      simp [g, Nat.choose_eq_zero_of_lt hgt]
    rw [hsum_even]
    unfold famB16
    by_cases hk2 : k % 2 = 0
    · simp only [hk2, ↓reduceIte, g, mul_one, E0, Nat.cast_sum, m]
      rw [← mul_sum]
    · simp only [hk2, ↓reduceIte, g, E0, E1, Nat.cast_sum, Nat.cast_mul, m]
      have hsplit : ∑ u ∈ (range (r - 3 + 1)).filter Even,
          -4 * (2 * (r : ℤ) + 1 - (u : ℤ)) * ((u.choose (r - 3 - u) : ℕ) : ℤ) =
          -4 * ((2 * (r : ℤ) + 1) * (∑ u ∈ (range (r - 3 + 1)).filter Even, ((u.choose (r - 3 - u) : ℕ) : ℤ)) -
            ∑ u ∈ (range (r - 3 + 1)).filter Even, (u : ℤ) * ((u.choose (r - 3 - u) : ℕ) : ℤ)) := by
        rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => by ring
      exact hsplit
  rw [hreindex] at hsum1
  simpa [mul_assoc] using hsum1

lemma shapeDenom_shapeC {r a : ℕ} (_ha : 2 * a + 4 ≤ r) :
    shapeDenom (shapeC r a) = 24 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial := by
  unfold shapeDenom shapeC
  have hprod1 :
      (((4 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 4 - 2 * a) 1)).map
        Nat.factorial)).prod = 24 * 2 ^ a := by
    simp [Nat.factorial]
  let lam := 4 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 4 - 2 * a) 1)
  have htf_sub : lam.toFinset ⊆ ({1, 2, 4} : Finset ℕ) := by
    intro x hx
    rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hx) with rfl | hx'
    · simp
    · rcases Multiset.mem_add.mp hx' with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; simp
      · rw [(Multiset.mem_replicate.mp h).2]; simp
  have hprod2 : ∏ t ∈ lam.toFinset, (lam.count t).factorial =
      (r - 4 - 2 * a).factorial * a.factorial := by
    rw [Finset.prod_subset htf_sub (fun t _ ht => by
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ht)]
      rfl)]
    rw [prod_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      prod_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)), prod_singleton]
    simp [lam, Multiset.count_replicate]
  change (lam.map Nat.factorial).prod * (∏ t ∈ lam.toFinset, (lam.count t).factorial) = _
  rw [hprod1, hprod2]
  ring

lemma three_mul_shapeCoeff_shapeC {r a : ℕ} (ha : 2 * a + 4 ≤ r) :
    3 * shapeCoeff r (shapeC r a) = 8 * r.factorial * (r - 4 - a).choose a := by
  have hsum : (shapeC r a).sum = r := by
    unfold shapeC
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  have hpos : ∀ x ∈ shapeC r a, 0 < x := by
    intro x hx; unfold shapeC at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · decide
    · rcases Multiset.mem_add.mp hx' with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hmul := shapeCount_mul_denom (shapeC r a) hsum hpos
  rw [shapeDenom_shapeC ha] at hmul
  have hcard : (shapeC r a).card - 1 = r - 4 - a := by
    unfold shapeC
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    omega
  have he : ((shapeC r a).map (fun x => x * (x - 1) / 2)).sum = 6 + a := by
    unfold shapeC; simp
  have hch : (r - 4 - a).choose a * a.factorial * (r - 4 - 2 * a).factorial =
      (r - 4 - a).factorial := by
    have hsub : r - 4 - a - a = r - 4 - 2 * a := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show a ≤ r - 4 - a by omega)
  have hkey : (3 * shapeCoeff r (shapeC r a)) * (8 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial) =
      (8 * r.factorial * (r - 4 - a).choose a) * (8 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial) := by
    unfold shapeCoeff
    rw [hcard, he, pow_add]
    calc (3 * (shapeCount r (shapeC r a) * (r - 4 - a).factorial * (2 ^ 6 * 2 ^ a))) *
            (8 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial)
        = (shapeCount r (shapeC r a) * (24 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial)) *
            (64 * 2 ^ a * (r - 4 - a).factorial) := by ring
      _ = r.factorial * (64 * 2 ^ a * (r - 4 - a).factorial) := by rw [hmul]
      _ = r.factorial * (64 * 2 ^ a * ((r - 4 - a).choose a * a.factorial * (r - 4 - 2 * a).factorial)) := by
            rw [← hch]
      _ = (8 * r.factorial * (r - 4 - a).choose a) *
            (8 * 2 ^ a * a.factorial * (r - 4 - 2 * a).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (by positivity) hkey

/-- Family C exact congruence modulo `2 ^ (cost r + 4)`. -/
lemma sum_familyC_mod16 {r k : ℕ} (hr : 4 ≤ r) :
    (∑ a ∈ idxC r, shapeTerm r k (shapeC r a)) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * (8 * (E0 (r - 4) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  have hterm : ∀ a ∈ idxC r,
      shapeTerm r k (shapeC r a) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * (8 * (((r - 4 - a).choose a : ℕ) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
    intro a ha
    have ha_lt : a < (r - 4) / 2 + 1 := mem_range.mp (mem_filter.mp ha).1
    have hodd_l : Odd (r - 3 - a) := (mem_filter.mp ha).2
    have h2a4 : 2 * a + 4 ≤ r := by omega
    have hcard : (shapeC r a).card = r - 3 - a := by
      unfold shapeC; simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
    have hsgn : (-1 : ℤ) ^ ((shapeC r a).card - 1) = 1 := by
      rw [hcard]; obtain ⟨t, ht⟩ := hodd_l
      rw [ht, show 2 * t + 1 - 1 = 2 * t by omega, pow_mul]; norm_num
    have hw_eq : shapeWeight (shapeC r a) = r + 11 + a := by
      unfold shapeWeight shapeC; simp; omega
    have hmul3 := three_mul_shapeCoeff_shapeC h2a4
    have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeC r a) := by
      have h3dvd : 2 ^ cost r ∣ 3 * shapeCoeff r (shapeC r a) := by
        rw [hmul3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (cost_dvd r) 8) _
      have hcop : Nat.Coprime (2 ^ cost r) 3 := (by decide : Nat.Coprime 2 3).pow_left _
      exact hcop.dvd_of_dvd_mul_left h3dvd
    set qC := shapeCoeff r (shapeC r a) / 2 ^ cost r
    have hqC_eq : 2 ^ cost r * qC = shapeCoeff r (shapeC r a) := Nat.mul_div_cancel' hdvd_c
    have hqC_mul3 : 3 * qC = 8 * oddFact r * (r - 4 - a).choose a := by
      have h1 : 2 ^ cost r * (3 * qC) = 2 ^ cost r * (8 * oddFact r * (r - 4 - a).choose a) := by
        calc 2 ^ cost r * (3 * qC)
            = 3 * (2 ^ cost r * qC) := by ring
          _ = 3 * shapeCoeff r (shapeC r a) := by rw [hqC_eq]
          _ = 8 * r.factorial * (r - 4 - a).choose a := hmul3
          _ = 8 * (2 ^ cost r * oddFact r) * (r - 4 - a).choose a := by rw [pow_cost_mul_oddFact]
          _ = 2 ^ cost r * (8 * oddFact r * (r - 4 - a).choose a) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r)) h1
    have hqC_mod16 : (qC : ℤ) ≡ 8 * (oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ) [ZMOD 16] := by
      have h11 : (qC : ℤ) ≡ 11 * (3 * (qC : ℤ)) [ZMOD 16] := by
        rw [Int.modEq_iff_dvd]; exact ⟨2 * (qC : ℤ), by ring⟩
      have h3z : 3 * (qC : ℤ) = 8 * (oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ) := by
        exact_mod_cast hqC_mul3
      rw [h3z] at h11
      have h88 : 11 * (8 * (oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ)) ≡
          8 * (oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ) [ZMOD 16] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-5 * (oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ), by ring⟩
      exact h11.trans h88
    have hw_odd_z : ∃ m : ℤ, ((shapeWeight (shapeC r a) : ℕ) : ℤ) = 2 * m + 1 := by
      rw [hw_eq]; obtain ⟨t, ht⟩ := hodd_l
      exact ⟨(t : ℤ) + (a : ℤ) + 7, by omega⟩
    have hwk2 := odd_pow_mod_2 hw_odd_z k
    have hmul8 : 8 * ((shapeWeight (shapeC r a) : ℕ) : ℤ) ^ k ≡ 8 [ZMOD 16] := by
      rw [Int.modEq_iff_dvd] at hwk2 ⊢
      obtain ⟨t, ht⟩ := hwk2
      exact ⟨t, by linarith⟩
    have hprod_mod16 : (qC : ℤ) * ((shapeWeight (shapeC r a) : ℕ) : ℤ) ^ k ≡
        (oddFact r : ℤ) * (8 * (((r - 4 - a).choose a : ℕ) : ℤ)) [ZMOD 16] := by
      have h1 := hqC_mod16.mul_right (((shapeWeight (shapeC r a) : ℕ) : ℤ) ^ k)
      have h2 := hmul8.mul_left ((oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ))
      have h1' : (qC : ℤ) * ((shapeWeight (shapeC r a) : ℕ) : ℤ) ^ k ≡
          ((oddFact r : ℤ) * (((r - 4 - a).choose a : ℕ) : ℤ)) *
            (8 * ((shapeWeight (shapeC r a) : ℕ) : ℤ) ^ k) [ZMOD 16] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1'.trans h2
    have hscale := modEq_scale_pow_cost_16 (r := r) hprod_mod16
    unfold shapeTerm
    rw [hsgn, one_mul, ← hqC_eq]
    simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hscale
  have hsum1 := finset_sum_modEq (idxC r) hterm
  rw [← mul_sum] at hsum1
  have hreindex :
      (∑ a ∈ idxC r, (8 * (((r - 4 - a).choose a : ℕ) : ℤ))) = 8 * (E0 (r - 4) : ℤ) := by
    let m := r - 4
    let g : ℕ → ℤ := fun u => 8 * ((u.choose (m - u) : ℕ) : ℤ)
    have h1 : (∑ a ∈ idxC r, (8 * (((r - 4 - a).choose a : ℕ) : ℤ))) = ∑ a ∈ idxC r, g (m - a) := by
      refine sum_congr rfl fun a ha => ?_
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      have hsub : m - (m - a) = a := by omega
      simp [g, m, hsub]
    rw [h1]
    have hinj : Set.InjOn (fun a => m - a) ↑(idxC r) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      omega
    rw [← sum_image (fun a ha b hb h => hinj ha hb h)]
    have hsub : (idxC r).image (fun a => m - a) ⊆ (range (m + 1)).filter Even := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      obtain ⟨t, ht⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨t, by omega⟩⟩
    have hsum_even : ∑ u ∈ (idxC r).image (fun a => m - a), g u =
        ∑ u ∈ (range (m + 1)).filter Even, g u := by
      refine sum_subset hsub fun u hu hnot => ?_
      have hu_le : u ≤ m := by have := mem_range.mp (mem_filter.mp hu).1; omega
      obtain ⟨t, ht⟩ := (mem_filter.mp hu).2
      have hgt : u < m - u := by
        by_contra hle
        apply hnot
        refine mem_image.mpr ⟨m - u, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨t, by omega⟩⟩, by omega⟩
      simp [g, Nat.choose_eq_zero_of_lt hgt]
    rw [hsum_even]
    simp only [g, E0, Nat.cast_sum, m]
    rw [← mul_sum]
  rw [hreindex] at hsum1
  simpa [mul_assoc] using hsum1

/-- Master modulo-`2 ^ (cost r + 4)` congruence for `K_r ∨ I_k` (`r ≥ 5, k ≥ r`). -/
theorem split_mod16_congr {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) *
        (famA16 r k + famB16 r k + 8 * (E0 (r - 4) : ℤ))
      [ZMOD (2 : ℤ) ^ (cost r + 4)] := by
  have hABC := connectingCount_mod_ABC hr hk
  have hA := sum_familyA_mod16 (r := r) (k := k)
  have hB := sum_familyB_mod16 (r := r) (k := k) (by omega)
  have hC := sum_familyC_mod16 (r := r) (k := k) (by omega)
  have hsum := (hA.add hB).add hC
  have hrhs : (2 : ℤ) ^ cost r * (oddFact r : ℤ) * famA16 r k +
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * famB16 r k +
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * (8 * (E0 (r - 4) : ℤ)) =
      (2 : ℤ) ^ cost r * (oddFact r : ℤ) * (famA16 r k + famB16 r k + 8 * (E0 (r - 4) : ℤ)) := by ring
  rw [hrhs] at hsum
  exact hABC.trans hsum

/-! ### Part 3: Coupled 4-term recurrences and period-48 / period-12 periodicity -/

private def bTerm48 (n m : ℕ) : ℕ :=
  if n ≤ m then n.choose (m - n) else 0

private lemma bTerm48_step2 (n m : ℕ) :
    bTerm48 (n + 2) (m + 4) = bTerm48 n (m + 2) + 2 * bTerm48 n (m + 1) + bTerm48 n m := by
  unfold bTerm48
  by_cases h0 : n ≤ m
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos h0]
    have h1 : m + 4 - (n + 2) = (m - n) + 2 := by omega
    have h2 : m + 2 - n = (m - n) + 2 := by omega
    have h3 : m + 1 - n = (m - n) + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (n + 1), Nat.choose_succ_succ n, Nat.choose_succ_succ n]
    ring
  · by_cases h1 : n = m + 1
    · subst h1
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      simp [show m + 1 + 1 - (m + 1) = 1 by omega, show m + 4 - (m + 1 + 2) = 1 by omega]
    · by_cases h2 : n = m + 2
      · subst h2
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma oddPow_eq_sum_bTerm (j m N : ℕ) (hN : m ≤ 2 * N) :
    (∑ n ∈ (range (m + 1)).filter Odd, n ^ j * n.choose (m - n)) =
    ∑ i ∈ range N, (2 * i + 1) ^ j * bTerm48 (2 * i + 1) m := by
  have hinj : ∀ i1 ∈ range N, ∀ i2 ∈ range N, 2 * i1 + 1 = 2 * i2 + 1 → i1 = i2 := by
    intro i1 _ i2 _ he; omega
  have hsub : (range (m + 1)).filter Odd ⊆ (range N).image (fun i => 2 * i + 1) := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    obtain ⟨i, rfl⟩ := (mem_filter.mp hn).2
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have hzero : ∀ n ∈ (range N).image (fun i => 2 * i + 1),
      n ∉ (range (m + 1)).filter Odd → n ^ j * bTerm48 n m = 0 := by
    intro n hn hnot
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    have hgt : m < 2 * i + 1 := by
      by_contra hle; exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨i, rfl⟩⟩)
    simp [bTerm48, show ¬ (2 * i + 1 ≤ m) by omega]
  have hmatch : ∀ n ∈ (range (m + 1)).filter Odd, n ^ j * n.choose (m - n) = n ^ j * bTerm48 n m := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    simp [bTerm48, hn_le]
  rw [sum_congr rfl hmatch, sum_subset hsub hzero, sum_image hinj]

private lemma evenPow_eq_sum_bTerm (j m N : ℕ) (hN : m < 2 * N) :
    (∑ n ∈ (range (m + 1)).filter Even, n ^ j * n.choose (m - n)) =
    ∑ i ∈ range N, (2 * i) ^ j * bTerm48 (2 * i) m := by
  have hinj : ∀ i1 ∈ range N, ∀ i2 ∈ range N, 2 * i1 = 2 * i2 → i1 = i2 := by
    intro i1 _ i2 _ he; omega
  have hsub : (range (m + 1)).filter Even ⊆ (range N).image (fun i => 2 * i) := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    obtain ⟨i, rfl⟩ := (mem_filter.mp hn).2
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), by omega⟩
  have hzero : ∀ n ∈ (range N).image (fun i => 2 * i),
      n ∉ (range (m + 1)).filter Even → n ^ j * bTerm48 n m = 0 := by
    intro n hn hnot
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    have hgt : m < 2 * i := by
      by_contra hle; exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨i, by omega⟩⟩)
    simp [bTerm48, show ¬ (2 * i ≤ m) by omega]
  have hmatch : ∀ n ∈ (range (m + 1)).filter Even, n ^ j * n.choose (m - n) = n ^ j * bTerm48 n m := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    simp [bTerm48, hn_le]
  rw [sum_congr rfl hmatch, sum_subset hsub hzero, sum_image hinj]

theorem S2_coupled_rec (r : ℕ) :
    S2 (r + 4) =
      (S2 (r + 2) + 2 * S2 (r + 1) + S2 r) +
      4 * (U (r + 2) + 2 * U (r + 1) + U r) +
      4 * V (r + 4) := by
  have hV := fun m N hN => by simpa [V] using oddPow_eq_sum_bTerm 0 m N hN
  have hU := fun m N hN => by simpa [U] using oddPow_eq_sum_bTerm 1 m N hN
  have hS2 := fun m N hN => oddPow_eq_sum_bTerm 2 m N hN
  change (∑ n ∈ (range (r + 4 + 1)).filter Odd, n ^ 2 * n.choose (r + 4 - n)) = _
  rw [hS2 (r + 4) (r + 5) (by omega), sum_range_succ' _ (r + 4)]
  have hb0 : bTerm48 1 (r + 4) = 0 := by
    unfold bTerm48; rw [if_pos (by omega), show r + 4 - 1 = r + 3 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [show (2 * 0 + 1) ^ 2 * bTerm48 (2 * 0 + 1) (r + 4) = 0 by simpa using hb0, add_zero]
  have hstep : ∀ i ∈ range (r + 4),
      (2 * (i + 1) + 1) ^ 2 * bTerm48 (2 * (i + 1) + 1) (r + 4) =
      ((2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) (r + 2) +
        2 * ((2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) (r + 1)) +
        (2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) r) +
      4 * ((2 * i + 1) * bTerm48 (2 * i + 1) (r + 2) +
        2 * ((2 * i + 1) * bTerm48 (2 * i + 1) (r + 1)) +
        (2 * i + 1) * bTerm48 (2 * i + 1) r) +
      4 * (bTerm48 (2 * i + 1) (r + 2) + 2 * bTerm48 (2 * i + 1) (r + 1) +
        bTerm48 (2 * i + 1) r) := by
    intro i _
    have hs := bTerm48_step2 (2 * i + 1) r
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, hs]; ring
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum]
  rw [← hS2 (r + 2) (r + 4) (by omega), ← hS2 (r + 1) (r + 4) (by omega), ← hS2 r (r + 4) (by omega),
    ← hU (r + 2) (r + 4) (by omega), ← hU (r + 1) (r + 4) (by omega), ← hU r (r + 4) (by omega),
    ← hV (r + 2) (r + 4) (by omega), ← hV (r + 1) (r + 4) (by omega), ← hV r (r + 4) (by omega),
    V_rec r]
  rfl

theorem S3_coupled_rec (r : ℕ) :
    S3 (r + 4) =
      (S3 (r + 2) + 2 * S3 (r + 1) + S3 r) +
      6 * (S2 (r + 2) + 2 * S2 (r + 1) + S2 r) +
      12 * (U (r + 2) + 2 * U (r + 1) + U r) +
      8 * V (r + 4) := by
  have hV := fun m N hN => by simpa [V] using oddPow_eq_sum_bTerm 0 m N hN
  have hU := fun m N hN => by simpa [U] using oddPow_eq_sum_bTerm 1 m N hN
  have hS2 := fun m N hN => oddPow_eq_sum_bTerm 2 m N hN
  have hS3 := fun m N hN => oddPow_eq_sum_bTerm 3 m N hN
  change (∑ n ∈ (range (r + 4 + 1)).filter Odd, n ^ 3 * n.choose (r + 4 - n)) = _
  rw [hS3 (r + 4) (r + 5) (by omega), sum_range_succ' _ (r + 4)]
  have hb0 : bTerm48 1 (r + 4) = 0 := by
    unfold bTerm48; rw [if_pos (by omega), show r + 4 - 1 = r + 3 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [show (2 * 0 + 1) ^ 3 * bTerm48 (2 * 0 + 1) (r + 4) = 0 by simpa using hb0, add_zero]
  have hstep : ∀ i ∈ range (r + 4),
      (2 * (i + 1) + 1) ^ 3 * bTerm48 (2 * (i + 1) + 1) (r + 4) =
      ((2 * i + 1) ^ 3 * bTerm48 (2 * i + 1) (r + 2) +
        2 * ((2 * i + 1) ^ 3 * bTerm48 (2 * i + 1) (r + 1)) +
        (2 * i + 1) ^ 3 * bTerm48 (2 * i + 1) r) +
      6 * ((2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) (r + 2) +
        2 * ((2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) (r + 1)) +
        (2 * i + 1) ^ 2 * bTerm48 (2 * i + 1) r) +
      12 * ((2 * i + 1) * bTerm48 (2 * i + 1) (r + 2) +
        2 * ((2 * i + 1) * bTerm48 (2 * i + 1) (r + 1)) +
        (2 * i + 1) * bTerm48 (2 * i + 1) r) +
      8 * (bTerm48 (2 * i + 1) (r + 2) + 2 * bTerm48 (2 * i + 1) (r + 1) +
        bTerm48 (2 * i + 1) r) := by
    intro i _
    have hs := bTerm48_step2 (2 * i + 1) r
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, hs]; ring
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum]
  rw [← hS3 (r + 2) (r + 4) (by omega), ← hS3 (r + 1) (r + 4) (by omega), ← hS3 r (r + 4) (by omega),
    ← hS2 (r + 2) (r + 4) (by omega), ← hS2 (r + 1) (r + 4) (by omega), ← hS2 r (r + 4) (by omega),
    ← hU (r + 2) (r + 4) (by omega), ← hU (r + 1) (r + 4) (by omega), ← hU r (r + 4) (by omega),
    ← hV (r + 2) (r + 4) (by omega), ← hV (r + 1) (r + 4) (by omega), ← hV r (r + 4) (by omega),
    V_rec r]
  rfl

theorem E0_rec (m : ℕ) : E0 (m + 4) = E0 (m + 2) + 2 * E0 (m + 1) + E0 m := by
  have hE0 := fun a N hN => by simpa [E0] using evenPow_eq_sum_bTerm 0 a N hN
  unfold E0
  rw [hE0 (m + 4) (m + 5) (by omega), sum_range_succ' _ (m + 4)]
  have hb0 : bTerm48 0 (m + 4) = 0 := by
    unfold bTerm48; rw [if_pos (by omega), Nat.sub_zero]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [show bTerm48 (2 * 0) (m + 4) = 0 by simpa using hb0, add_zero]
  have hstep : ∀ i ∈ range (m + 4),
      bTerm48 (2 * (i + 1)) (m + 4) =
      bTerm48 (2 * i) (m + 2) + 2 * bTerm48 (2 * i) (m + 1) + bTerm48 (2 * i) m := by
    intro i _
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using bTerm48_step2 (2 * i) m
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← hE0 (m + 2) (m + 4) (by omega), ← hE0 (m + 1) (m + 4) (by omega), ← hE0 m (m + 4) (by omega)]

theorem E1_coupled_rec (m : ℕ) :
    E1 (m + 4) = E1 (m + 2) + 2 * E1 (m + 1) + E1 m + 2 * E0 (m + 4) := by
  have hE0 := fun a N hN => by simpa [E0] using evenPow_eq_sum_bTerm 0 a N hN
  have hE1 := fun a N hN => by simpa [E1] using evenPow_eq_sum_bTerm 1 a N hN
  unfold E1 E0
  rw [hE1 (m + 4) (m + 5) (by omega), sum_range_succ' _ (m + 4)]
  rw [show 2 * 0 * bTerm48 (2 * 0) (m + 4) = 0 by simp, add_zero]
  have hstep : ∀ i ∈ range (m + 4),
      (2 * (i + 1)) * bTerm48 (2 * (i + 1)) (m + 4) =
      ((2 * i) * bTerm48 (2 * i) (m + 2) +
        2 * ((2 * i) * bTerm48 (2 * i) (m + 1)) +
        (2 * i) * bTerm48 (2 * i) m) +
      2 * (bTerm48 (2 * i) (m + 2) + 2 * bTerm48 (2 * i) (m + 1) + bTerm48 (2 * i) m) := by
    intro i _
    have hs := bTerm48_step2 (2 * i) m
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, hs]; ring
  have hE0r := E0_rec m
  unfold E0 at hE0r
  rw [sum_congr rfl hstep, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← hE1 (m + 2) (m + 4) (by omega), ← hE1 (m + 1) (m + 4) (by omega), ← hE1 m (m + 4) (by omega),
    ← hE0 (m + 2) (m + 4) (by omega), ← hE0 (m + 1) (m + 4) (by omega), ← hE0 m (m + 4) (by omega),
    hE0r]

/-! ### Part 4: Finite state machines, pure period 48 / 12, and complete mod-48 exclusion -/

abbrev OddState16 :=
  (Fin 16 × Fin 16 × Fin 16 × Fin 16) ×
  (Fin 16 × Fin 16 × Fin 16 × Fin 16) ×
  (Fin 16 × Fin 16 × Fin 16 × Fin 16) ×
  (Fin 16 × Fin 16 × Fin 16 × Fin 16)

def stepOdd16 : OddState16 → OddState16
  | ((v0, v1, v2, v3), (u0, u1, u2, u3), (p0, p1, p2, p3), (q0, q1, q2, q3)) =>
    let dv : Fin 16 := v2 + 2 * v1 + v0
    let du : Fin 16 := u2 + 2 * u1 + u0
    let dp : Fin 16 := p2 + 2 * p1 + p0
    let dq : Fin 16 := q2 + 2 * q1 + q0
    let v4 := dv
    let u4 := du + 2 * dv
    let p4 := dp + 4 * du + 4 * dv
    let q4 := dq + 6 * dp + 12 * du + 8 * dv
    ((v1, v2, v3, v4), (u1, u2, u3, u4), (p1, p2, p3, p4), (q1, q2, q3, q4))

def initOdd16 : OddState16 :=
  ((0, 1, 1, 1), (0, 1, 1, 3), (0, 1, 1, 9), (0, 1, 1, 11))

def oddStateAt : ℕ → OddState16
  | 0 => initOdd16
  | r + 1 => stepOdd16 (oddStateAt r)

private def f16 (n : ℕ) : Fin 16 := ⟨n % 16, Nat.mod_lt n (by decide)⟩

private lemma f16_add (a b : ℕ) : f16 (a + b) = f16 a + f16 b := by
  apply Fin.ext; simp [f16, Fin.add_def, Nat.add_mod]

private lemma f16_mul (a b : ℕ) : f16 (a * b) = f16 a * f16 b := by
  apply Fin.ext; simp [f16, Fin.mul_def, Nat.mul_mod]

private lemma oddStateAt_eq (r : ℕ) :
    oddStateAt r =
      ((f16 (V r), f16 (V (r + 1)), f16 (V (r + 2)), f16 (V (r + 3))),
       (f16 (U r), f16 (U (r + 1)), f16 (U (r + 2)), f16 (U (r + 3))),
       (f16 (S2 r), f16 (S2 (r + 1)), f16 (S2 (r + 2)), f16 (S2 (r + 3))),
       (f16 (S3 r), f16 (S3 (r + 1)), f16 (S3 (r + 2)), f16 (S3 (r + 3)))) := by
  induction r with
  | zero =>
    unfold oddStateAt initOdd16 f16 V U S2 S3
    decide
  | succ r ih =>
    simp only [oddStateAt, ih, stepOdd16]
    have hV : f16 (V (r + 4)) = f16 (V (r + 2)) + 2 * f16 (V (r + 1)) + f16 (V r) := by
      rw [V_rec r, f16_add, f16_add, f16_mul]; rfl
    have hU : f16 (U (r + 4)) =
        f16 (U (r + 2)) + 2 * f16 (U (r + 1)) + f16 (U r) +
        2 * (f16 (V (r + 2)) + 2 * f16 (V (r + 1)) + f16 (V r)) := by
      rw [U_coupled_rec r, f16_add, f16_add, f16_add, f16_mul, f16_mul, hV]; rfl
    have hS2 : f16 (S2 (r + 4)) =
        (f16 (S2 (r + 2)) + 2 * f16 (S2 (r + 1)) + f16 (S2 r)) +
        4 * (f16 (U (r + 2)) + 2 * f16 (U (r + 1)) + f16 (U r)) +
        4 * (f16 (V (r + 2)) + 2 * f16 (V (r + 1)) + f16 (V r)) := by
      rw [S2_coupled_rec r, f16_add, f16_add, f16_add, f16_add, f16_mul, f16_mul, f16_mul,
        f16_add, f16_add, f16_mul, hV]; rfl
    have hS3 : f16 (S3 (r + 4)) =
        (f16 (S3 (r + 2)) + 2 * f16 (S3 (r + 1)) + f16 (S3 r)) +
        6 * (f16 (S2 (r + 2)) + 2 * f16 (S2 (r + 1)) + f16 (S2 r)) +
        12 * (f16 (U (r + 2)) + 2 * f16 (U (r + 1)) + f16 (U r)) +
        8 * (f16 (V (r + 2)) + 2 * f16 (V (r + 1)) + f16 (V r)) := by
      rw [S3_coupled_rec r, f16_add, f16_add, f16_add, f16_add, f16_add,
        f16_mul, f16_mul, f16_mul, f16_mul,
        f16_add, f16_add, f16_mul, f16_add, f16_add, f16_mul, hV]; rfl
    simp only [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega,
      show r + 1 + 3 = r + 4 by omega, hV, hU, hS2, hS3]

private lemma oddStateAt_succ (r : ℕ) : oddStateAt (r + 1) = stepOdd16 (oddStateAt r) := rfl

private def oddRow48 (i : ℕ) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  match i % 48 with
  |  0 => (0, 0, 0, 0)     |  1 => (1, 1, 1, 1)     |  2 => (1, 1, 1, 1)     |  3 => (1, 3, 9, 11)
  |  4 => (3, 9, 11, 1)    |  5 => (4, 14, 4, 14)   |  6 => (6, 12, 6, 12)   |  7 => (11, 9, 11, 9)
  |  8 => (1, 3, 1, 3)     |  9 => (11, 5, 3, 13)   | 10 => (13, 11, 5, 3)   | 11 => (8, 4, 0, 12)
  | 12 => (4, 0, 12, 8)    | 13 => (13, 9, 13, 9)   | 14 => (1, 5, 1, 5)     | 15 => (13, 7, 13, 7)
  | 16 => (15, 5, 15, 5)   | 17 => (12, 2, 4, 10)   | 18 => (10, 12, 2, 4)   | 19 => (7, 1, 7, 1)
  | 20 => (1, 7, 1, 7)     | 21 => (7, 9, 7, 9)     | 22 => (9, 7, 9, 7)     | 23 => (0, 8, 0, 8)
  | 24 => (8, 0, 8, 0)     | 25 => (9, 1, 9, 1)     | 26 => (1, 9, 1, 9)     | 27 => (9, 11, 1, 3)
  | 28 => (11, 1, 3, 9)    | 29 => (4, 6, 4, 6)     | 30 => (14, 12, 14, 12) | 31 => (3, 9, 3, 9)
  | 32 => (1, 11, 1, 11)   | 33 => (3, 13, 11, 5)   | 34 => (5, 3, 13, 11)   | 35 => (8, 12, 0, 4)
  | 36 => (12, 0, 4, 8)    | 37 => (5, 9, 5, 9)     | 38 => (1, 13, 1, 13)   | 39 => (5, 15, 5, 15)
  | 40 => (7, 13, 7, 13)   | 41 => (12, 10, 4, 2)   | 42 => (2, 12, 10, 4)   | 43 => (15, 1, 15, 1)
  | 44 => (1, 15, 1, 15)   | 45 => (15, 1, 15, 1)   | 46 => (1, 15, 1, 15)   | _  => (0, 0, 0, 0)

private def oddTblState (i : ℕ) : OddState16 :=
  let a := oddRow48 i; let b := oddRow48 (i + 1)
  let c := oddRow48 (i + 2); let d := oddRow48 (i + 3)
  ((a.1, b.1, c.1, d.1), (a.2.1, b.2.1, c.2.1, d.2.1),
   (a.2.2.1, b.2.2.1, c.2.2.1, d.2.2.1), (a.2.2.2, b.2.2.2, c.2.2.2, d.2.2.2))

private lemma oddTblState_step :
    ∀ i : Fin 48, stepOdd16 (oddTblState i.val) = oddTblState ((i.val + 1) % 48) := by
  intro i
  fin_cases i <;> rfl

private lemma oddStateAt_eq_tbl (r : ℕ) : oddStateAt r = oddTblState (r % 48) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [oddStateAt_succ, ih]
    have h := oddTblState_step ⟨r % 48, Nat.mod_lt r (by decide)⟩
    have hmod : (r % 48 + 1) % 48 = (r + 1) % 48 := by omega
    simpa only [hmod] using h

private lemma oddStateAt_mod_48 (r : ℕ) : oddStateAt r = oddStateAt (r % 48) := by
  rw [oddStateAt_eq_tbl r, oddStateAt_eq_tbl (r % 48), Nat.mod_mod]

abbrev EvenState4 :=
  (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4 × Fin 4)

def stepEven4 : EvenState4 → EvenState4
  | ((e0, e1, e2, e3), (d0, d1, d2, d3)) =>
    let e4 : Fin 4 := e2 + 2 * e1 + e0
    let d4 : Fin 4 := d2 + 2 * d1 + d0 + 2 * e4
    ((e1, e2, e3, e4), (d1, d2, d3, d4))

def initEven4 : EvenState4 :=
  ((1, 0, 1, 2), (0, 0, 2, 0))

def evenStateAt : ℕ → EvenState4
  | 0 => initEven4
  | m + 1 => stepEven4 (evenStateAt m)

private def f4 (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩

private lemma f4_add (a b : ℕ) : f4 (a + b) = f4 a + f4 b := by
  apply Fin.ext; simp [f4, Fin.add_def, Nat.add_mod]

private lemma f4_mul (a b : ℕ) : f4 (a * b) = f4 a * f4 b := by
  apply Fin.ext; simp [f4, Fin.mul_def, Nat.mul_mod]

private lemma evenStateAt_eq (m : ℕ) :
    evenStateAt m =
      ((f4 (E0 m), f4 (E0 (m + 1)), f4 (E0 (m + 2)), f4 (E0 (m + 3))),
       (f4 (E1 m), f4 (E1 (m + 1)), f4 (E1 (m + 2)), f4 (E1 (m + 3)))) := by
  induction m with
  | zero =>
    unfold evenStateAt initEven4 f4 E0 E1
    decide
  | succ m ih =>
    simp only [evenStateAt, ih, stepEven4]
    have hE0 : f4 (E0 (m + 4)) = f4 (E0 (m + 2)) + 2 * f4 (E0 (m + 1)) + f4 (E0 m) := by
      rw [E0_rec m, f4_add, f4_add, f4_mul]; rfl
    have hE1 : f4 (E1 (m + 4)) =
        f4 (E1 (m + 2)) + 2 * f4 (E1 (m + 1)) + f4 (E1 m) +
        2 * (f4 (E0 (m + 2)) + 2 * f4 (E0 (m + 1)) + f4 (E0 m)) := by
      rw [E1_coupled_rec m, f4_add, f4_add, f4_add, f4_mul, f4_mul, hE0]; rfl
    simp only [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 3 = m + 4 by omega, hE0, hE1]

private lemma evenStateAt_succ (m : ℕ) : evenStateAt (m + 1) = stepEven4 (evenStateAt m) := rfl

private def evenRow12 (i : ℕ) : Fin 4 × Fin 4 :=
  match i % 12 with
  |  0 => (1, 0) |  1 => (0, 0) |  2 => (1, 2) |  3 => (2, 0)
  |  4 => (2, 2) |  5 => (0, 0) |  6 => (3, 2) |  7 => (2, 0)
  |  8 => (1, 2) |  9 => (0, 0) | 10 => (0, 0) | _  => (0, 0)

private def evenTblState (i : ℕ) : EvenState4 :=
  let a := evenRow12 i; let b := evenRow12 (i + 1)
  let c := evenRow12 (i + 2); let d := evenRow12 (i + 3)
  ((a.1, b.1, c.1, d.1), (a.2, b.2, c.2, d.2))

private lemma evenTblState_step :
    ∀ i : Fin 12, stepEven4 (evenTblState i.val) = evenTblState ((i.val + 1) % 12) := by
  decide

private lemma evenStateAt_eq_tbl (m : ℕ) : evenStateAt m = evenTblState (m % 12) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [evenStateAt_succ, ih]
    have h := evenTblState_step ⟨m % 12, Nat.mod_lt m (by decide)⟩
    have hmod : (m % 12 + 1) % 12 = (m + 1) % 12 := by omega
    simpa only [hmod] using h

private lemma evenStateAt_mod_12 (m : ℕ) : evenStateAt m = evenStateAt (m % 12) := by
  rw [evenStateAt_eq_tbl m, evenStateAt_eq_tbl (m % 12), Nat.mod_mod]

/-- Pure `Nat` mod-16 evaluator of `(famA16 r k + famB16 r k + 8 * E0 (r - 4)) % 16`
given the automaton states `(st, es8, es9)`. -/
def evalMod16Nat (r km : ℕ) (st : OddState16) (es8 es9 : EvenState4) : ℕ :=
  let v := st.1.1.val
  let u := st.2.1.1.val
  let s2 := st.2.2.1.1.val
  let s3 := st.2.2.2.1.val
  let r16 := r % 16
  let fA :=
    match km with
    | 0 => s3
    | 1 => 2 * r16 * s3 + 15 * v
    | 2 => 4 * r16 * r16 * s3 + 12 * r16 * v + u
    | _ => 8 * r16 * r16 * r16 * s3 + 4 * r16 * r16 * v + 6 * r16 * u + 15 * s2
  let e4 := es8.1.1.val
  let e3 := es9.1.1.val
  let d3 := es9.2.1.val
  let fB := if km % 2 = 0 then 12 * e3 else 12 * (2 * r16 + 1) * e3 + 4 * d3
  (fA + fB + 8 * e4) % 16

/-- Pure period-48 evaluator of `(famA16 r k + famB16 r k + 8 * E0 (r - 4)) % 16`
as a function of `(rm : Fin 48, km : Fin 4)`. -/
def evalMod16 (rm : Fin 48) (km : Fin 4) : ℤ :=
  let st := oddStateAt rm.val
  let v : ℤ := (st.1.1.val : ℤ)
  let u : ℤ := (st.2.1.1.val : ℤ)
  let s2 : ℤ := (st.2.2.1.1.val : ℤ)
  let s3 : ℤ := (st.2.2.2.1.val : ℤ)
  let r : ℤ := (rm.val : ℤ)
  let fA : ℤ :=
    match km.val with
    | 0 => s3
    | 1 => 2 * r * s3 - v
    | 2 => 4 * r ^ 2 * s3 - 4 * r * v + u
    | _ => 8 * r ^ 3 * s3 - 12 * r ^ 2 * v + 6 * r * u - s2
  let e4 : ℤ := ((evenStateAt ((rm.val + 8) % 12)).1.1.val : ℤ)
  let e3 : ℤ := ((evenStateAt ((rm.val + 9) % 12)).1.1.val : ℤ)
  let d3 : ℤ := ((evenStateAt ((rm.val + 9) % 12)).2.1.val : ℤ)
  let fB : ℤ := if km.val % 2 = 0 then -4 * e3 else -4 * ((2 * r + 1) * e3 - d3)
  (fA + fB + 8 * e4) % 16

private lemma evalMod16_eq_nat (rm : Fin 48) (km : Fin 4) :
    evalMod16 rm km =
      (evalMod16Nat rm.val km.val (oddStateAt rm.val)
        (evenStateAt ((rm.val + 8) % 12)) (evenStateAt ((rm.val + 9) % 12)) : ℤ) := by
  unfold evalMod16 evalMod16Nat
  set st := oddStateAt rm.val
  set es8 := evenStateAt ((rm.val + 8) % 12)
  set es9 := evenStateAt ((rm.val + 9) % 12)
  set v : ℤ := (st.1.1.val : ℤ)
  set u : ℤ := (st.2.1.1.val : ℤ)
  set s2 : ℤ := (st.2.2.1.1.val : ℤ)
  set s3 : ℤ := (st.2.2.2.1.val : ℤ)
  set e4 : ℤ := (es8.1.1.val : ℤ)
  set e3 : ℤ := (es9.1.1.val : ℤ)
  set d3 : ℤ := (es9.2.1.val : ℤ)
  have hr16 : (rm.val : ℤ) ≡ ((rm.val % 16 : ℕ) : ℤ) [ZMOD 16] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-((rm.val / 16 : ℕ) : ℤ), by omega⟩
  have hmod :
      (match km.val with
        | 0 => s3
        | 1 => 2 * (rm.val : ℤ) * s3 - v
        | 2 => 4 * (rm.val : ℤ) ^ 2 * s3 - 4 * (rm.val : ℤ) * v + u
        | _ => 8 * (rm.val : ℤ) ^ 3 * s3 - 12 * (rm.val : ℤ) ^ 2 * v + 6 * (rm.val : ℤ) * u - s2) +
      (if km.val % 2 = 0 then -4 * e3 else -4 * ((2 * (rm.val : ℤ) + 1) * e3 - d3)) + 8 * e4 ≡
      ((match km.val with
        | 0 => st.2.2.2.1.val
        | 1 => 2 * (rm.val % 16) * st.2.2.2.1.val + 15 * st.1.1.val
        | 2 => 4 * (rm.val % 16) * (rm.val % 16) * st.2.2.2.1.val + 12 * (rm.val % 16) * st.1.1.val + st.2.1.1.val
        | _ => 8 * (rm.val % 16) * (rm.val % 16) * (rm.val % 16) * st.2.2.2.1.val +
                 4 * (rm.val % 16) * (rm.val % 16) * st.1.1.val + 6 * (rm.val % 16) * st.2.1.1.val + 15 * st.2.2.1.1.val) +
       (if km.val % 2 = 0 then 12 * es9.1.1.val else 12 * (2 * (rm.val % 16) + 1) * es9.1.1.val + 4 * es9.2.1.val) +
       8 * es8.1.1.val : ℕ) [ZMOD 16] := by
    have hkm : km.val = 0 ∨ km.val = 1 ∨ km.val = 2 ∨ km.val = 3 := by omega
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hr16
    have hr_sub : (rm.val : ℤ) = ((rm.val % 16 : ℕ) : ℤ) - 16 * q := by linarith
    rcases hkm with h0 | h1 | h2 | h3
    · rw [h0]; simp only [show (0 : ℕ) % 2 = 0 by decide, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [Int.modEq_iff_dvd]
      refine ⟨e3, ?_⟩; dsimp only [v, u, s2, s3, e4, e3, d3]; ring
    · rw [h1]; simp only [show (1 : ℕ) % 2 ≠ 0 by decide, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hr_sub, Int.modEq_iff_dvd]
      refine ⟨v + (2 * ((rm.val % 16 : ℕ) : ℤ) + 1) * e3 + 2 * q * s3 - 8 * q * e3, ?_⟩
      dsimp only [v, u, s2, s3, e4, e3, d3]; ring
    · rw [h2]; simp only [show (2 : ℕ) % 2 = 0 by decide, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hr_sub, Int.modEq_iff_dvd]
      refine ⟨((rm.val % 16 : ℕ) : ℤ) * v + e3 + 8 * q * ((rm.val % 16 : ℕ) : ℤ) * s3 -
        64 * q ^ 2 * s3 - 4 * q * v, ?_⟩
      dsimp only [v, u, s2, s3, e4, e3, d3]; ring
    · rw [h3]; simp only [show (3 : ℕ) % 2 ≠ 0 by decide, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hr_sub, Int.modEq_iff_dvd]
      refine ⟨((rm.val % 16 : ℕ) : ℤ) ^ 2 * v + s2 + (2 * ((rm.val % 16 : ℕ) : ℤ) + 1) * e3 +
        24 * q * ((rm.val % 16 : ℕ) : ℤ) ^ 2 * s3 - 384 * q ^ 2 * ((rm.val % 16 : ℕ) : ℤ) * s3 +
        2048 * q ^ 3 * s3 - 24 * q * ((rm.val % 16 : ℕ) : ℤ) * v + 192 * q ^ 2 * v +
        6 * q * u - 8 * q * e3, ?_⟩
      dsimp only [v, u, s2, s3, e4, e3, d3]; ring
  set N : ℕ :=
    (match km.val with
      | 0 => st.2.2.2.1.val
      | 1 => 2 * (rm.val % 16) * st.2.2.2.1.val + 15 * st.1.1.val
      | 2 => 4 * (rm.val % 16) * (rm.val % 16) * st.2.2.2.1.val + 12 * (rm.val % 16) * st.1.1.val + st.2.1.1.val
      | _ => 8 * (rm.val % 16) * (rm.val % 16) * (rm.val % 16) * st.2.2.2.1.val +
               4 * (rm.val % 16) * (rm.val % 16) * st.1.1.val + 6 * (rm.val % 16) * st.2.1.1.val + 15 * st.2.2.1.1.val) +
     (if km.val % 2 = 0 then 12 * es9.1.1.val else 12 * (2 * (rm.val % 16) + 1) * es9.1.1.val + 4 * es9.2.1.val) +
     8 * es8.1.1.val
  have hcast : ((N % 16 : ℕ) : ℤ) = (N : ℤ) % 16 := by omega
  change _ % 16 = ((N % 16 : ℕ) : ℤ)
  rw [hcast]
  exact hmod

private lemma normExpr_mod16_eq_evalMod16 {r k : ℕ} (hr : 4 ≤ r) :
    (famA16 r k + famB16 r k + 8 * (E0 (r - 4) : ℤ)) % 16 =
      evalMod16 ⟨r % 48, Nat.mod_lt r (by decide)⟩ ⟨k % 4, Nat.mod_lt k (by decide)⟩ := by
  have hst := oddStateAt_mod_48 r
  rw [oddStateAt_eq r] at hst
  have hv : (V r : ℤ) ≡ ((oddStateAt (r % 48)).1.1.val : ℤ) [ZMOD 16] := by
    have h1 := congrArg (fun s : OddState16 => s.1.1.val) hst
    dsimp only [f16] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hu : (U r : ℤ) ≡ ((oddStateAt (r % 48)).2.1.1.val : ℤ) [ZMOD 16] := by
    have h1 := congrArg (fun s : OddState16 => s.2.1.1.val) hst
    dsimp only [f16] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hs2 : (S2 r : ℤ) ≡ ((oddStateAt (r % 48)).2.2.1.1.val : ℤ) [ZMOD 16] := by
    have h1 := congrArg (fun s : OddState16 => s.2.2.1.1.val) hst
    dsimp only [f16] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hs3 : (S3 r : ℤ) ≡ ((oddStateAt (r % 48)).2.2.2.1.val : ℤ) [ZMOD 16] := by
    have h1 := congrArg (fun s : OddState16 => s.2.2.2.1.val) hst
    dsimp only [f16] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hr_mod : (r : ℤ) ≡ ((r % 48 : ℕ) : ℤ) [ZMOD 16] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-3 * ((r / 48 : ℕ) : ℤ), by
      have hdiv : r = 48 * (r / 48) + r % 48 := (Nat.div_add_mod r 48).symm
      omega⟩
  have he4_idx : (r - 4) % 12 = (r % 48 + 8) % 12 := by omega
  have he3_idx : (r - 3) % 12 = (r % 48 + 9) % 12 := by omega
  have he4_st := evenStateAt_mod_12 (r - 4)
  rw [evenStateAt_eq (r - 4), he4_idx] at he4_st
  have he4 : (E0 (r - 4) : ℤ) ≡ ((evenStateAt ((r % 48 + 8) % 12)).1.1.val : ℤ) [ZMOD 4] := by
    have h1 := congrArg (fun s : EvenState4 => s.1.1.val) he4_st
    dsimp only [f4] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have he3_st := evenStateAt_mod_12 (r - 3)
  rw [evenStateAt_eq (r - 3), he3_idx] at he3_st
  have he3 : (E0 (r - 3) : ℤ) ≡ ((evenStateAt ((r % 48 + 9) % 12)).1.1.val : ℤ) [ZMOD 4] := by
    have h1 := congrArg (fun s : EvenState4 => s.1.1.val) he3_st
    dsimp only [f4] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hd3 : (E1 (r - 3) : ℤ) ≡ ((evenStateAt ((r % 48 + 9) % 12)).2.1.val : ℤ) [ZMOD 4] := by
    have h1 := congrArg (fun s : EvenState4 => s.2.1.val) he3_st
    dsimp only [f4] at h1; rw [← h1]; exact (Int.mod_modEq _ _).symm
  have hr_mod4 : (r : ℤ) ≡ ((r % 48 : ℕ) : ℤ) [ZMOD 4] :=
    hr_mod.of_dvd (by decide : (4 : ℤ) ∣ 16)
  have hA_eq : famA16 r k ≡
      (match k % 4 with
        | 0 => ((oddStateAt (r % 48)).2.2.2.1.val : ℤ)
        | 1 => 2 * ((r % 48 : ℕ) : ℤ) * ((oddStateAt (r % 48)).2.2.2.1.val : ℤ) - ((oddStateAt (r % 48)).1.1.val : ℤ)
        | 2 => 4 * ((r % 48 : ℕ) : ℤ) ^ 2 * ((oddStateAt (r % 48)).2.2.2.1.val : ℤ) -
                4 * ((r % 48 : ℕ) : ℤ) * ((oddStateAt (r % 48)).1.1.val : ℤ) +
                ((oddStateAt (r % 48)).2.1.1.val : ℤ)
        | _ => 8 * ((r % 48 : ℕ) : ℤ) ^ 3 * ((oddStateAt (r % 48)).2.2.2.1.val : ℤ) -
                12 * ((r % 48 : ℕ) : ℤ) ^ 2 * ((oddStateAt (r % 48)).1.1.val : ℤ) +
                6 * ((r % 48 : ℕ) : ℤ) * ((oddStateAt (r % 48)).2.1.1.val : ℤ) -
                ((oddStateAt (r % 48)).2.2.1.1.val : ℤ)) [ZMOD 16] := by
    unfold famA16
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h0 | h1 | h2 | h3
    · rw [h0]; exact hs3
    · rw [h1]; exact ((hr_mod.mul_left 2).mul hs3).sub hv
    · rw [h2]; exact ((((hr_mod.pow 2).mul_left 4).mul hs3).sub ((hr_mod.mul_left 4).mul hv)).add hu
    · rw [h3]
      exact (((((hr_mod.pow 3).mul_left 8).mul hs3).sub (((hr_mod.pow 2).mul_left 12).mul hv)).add
        ((hr_mod.mul_left 6).mul hu)).sub hs2
  have hB_eq : famB16 r k ≡
      (if (k % 4) % 2 = 0 then -4 * ((evenStateAt ((r % 48 + 9) % 12)).1.1.val : ℤ)
       else -4 * ((2 * ((r % 48 : ℕ) : ℤ) + 1) * ((evenStateAt ((r % 48 + 9) % 12)).1.1.val : ℤ) -
         ((evenStateAt ((r % 48 + 9) % 12)).2.1.val : ℤ))) [ZMOD 16] := by
    unfold famB16
    have hk2 : k % 2 = (k % 4) % 2 := by omega
    rw [hk2]
    have scale4 : ∀ {a b : ℤ}, a ≡ b [ZMOD 4] → -4 * a ≡ -4 * b [ZMOD 16] := by
      intro a b h
      rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨t, ht⟩ := h; exact ⟨-t, by linarith⟩
    split_ifs
    · exact scale4 he3
    · exact scale4 ((((hr_mod4.mul_left 2).add_right 1).mul he3).sub hd3)
  have hC_eq : 8 * (E0 (r - 4) : ℤ) ≡ 8 * ((evenStateAt ((r % 48 + 8) % 12)).1.1.val : ℤ) [ZMOD 16] := by
    rw [Int.modEq_iff_dvd] at he4 ⊢
    obtain ⟨t, ht⟩ := he4; exact ⟨2 * t, by linarith⟩
  have htot := (hA_eq.add hB_eq).add hC_eq
  exact htot

private lemma evalMod16Nat_tbl_nonzero :
    ∀ (rm : Fin 48) (km : Fin 4),
      ¬ ((rm.val = 11 ∧ km.val = 2) ∨
         (rm.val = 12 ∧ km.val = 0) ∨
         (rm.val = 24 ∧ (km.val = 1 ∨ km.val = 3)) ∨
         (rm.val = 35 ∧ km.val = 0) ∨
         (rm.val = 36 ∧ km.val = 0)) →
      evalMod16Nat rm.val km.val (oddTblState rm.val)
        (evenTblState ((rm.val + 8) % 12)) (evenTblState ((rm.val + 9) % 12)) ≠ 0 := by
  decide

private theorem evalMod16_nonzero_on_186_pairs :
    ∀ (rm : Fin 48) (km : Fin 4),
      ¬ ((rm.val = 11 ∧ km.val = 2) ∨
         (rm.val = 12 ∧ km.val = 0) ∨
         (rm.val = 24 ∧ (km.val = 1 ∨ km.val = 3)) ∨
         (rm.val = 35 ∧ km.val = 0) ∨
         (rm.val = 36 ∧ km.val = 0)) →
      evalMod16 rm km ≠ 0 := by
  intro rm km hcond
  rw [evalMod16_eq_nat, oddStateAt_eq_tbl, evenStateAt_eq_tbl, evenStateAt_eq_tbl,
    Nat.mod_eq_of_lt rm.isLt, Nat.mod_mod, Nat.mod_mod]
  exact_mod_cast evalMod16Nat_tbl_nonzero rm km hcond

/-- Exact 2-adic non-divisibility `¬ 2 ^ (cost r + 4) ∣ connectingCount (K_r ∨ I_k)` on
186 of the 192 residue pairs `(r % 48, k % 4)` (31/32 = 96.875%) for all `r ≥ 5, k ≥ r`. -/
theorem split_mod48_not_dvd {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k)
    (hcond : ¬ ((r % 48 = 11 ∧ k % 4 = 2) ∨
                (r % 48 = 12 ∧ k % 4 = 0) ∨
                (r % 48 = 24 ∧ (k % 4 = 1 ∨ k % 4 = 3)) ∨
                (r % 48 = 35 ∧ k % 4 = 0) ∨
                (r % 48 = 36 ∧ k % 4 = 0))) :
    ¬ 2 ^ (cost r + 4) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  intro hd
  have hd_z : (2 : ℤ) ^ (cost r + 4) ∣
      (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
    exact_mod_cast hd
  have hcongr := split_mod16_congr hr hk
  let z : ℤ := famA16 r k + famB16 r k + 8 * (E0 (r - 4) : ℤ)
  have hd_mul : (2 : ℤ) ^ (cost r + 4) ∣ (2 : ℤ) ^ cost r * ((oddFact r : ℤ) * z) := by
    have hsub := Int.modEq_iff_dvd.mp hcongr
    have hadd := dvd_add hsub hd_z
    simpa [z, mul_assoc] using hadd
  rw [show (2 : ℤ) ^ (cost r + 4) = (2 : ℤ) ^ cost r * 16 by rw [pow_add]; norm_num] at hd_mul
  have h16 : (16 : ℤ) ∣ (oddFact r : ℤ) * z :=
    (mul_dvd_mul_iff_left (pow_ne_zero (cost r) (by decide : (2 : ℤ) ≠ 0))).mp hd_mul
  -- Since oddFact r is odd, (oddFact r)^4 ≡ 1 mod 16, so 16 ∣ z
  obtain ⟨t, ht⟩ := odd_oddFact r
  have hop4 := odd_pow4_mod_16 (w := (oddFact r : ℤ)) ⟨(t : ℤ), by omega⟩
  have h16z : (16 : ℤ) ∣ z := by
    have h1 : (16 : ℤ) ∣ (oddFact r : ℤ) ^ 4 * z := by
      have : (oddFact r : ℤ) ^ 4 * z = (oddFact r : ℤ) ^ 3 * ((oddFact r : ℤ) * z) := by ring
      rw [this]; exact dvd_mul_of_dvd_right h16 _
    have h2 : (16 : ℤ) ∣ (1 - (oddFact r : ℤ) ^ 4) * z :=
      dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hop4) z
    simpa [sub_mul] using dvd_add h1 h2
  have hz0 : z % 16 = 0 := Int.emod_eq_zero_of_dvd h16z
  have heval := normExpr_mod16_eq_evalMod16 (r := r) (k := k) (by omega)
  change z % 16 = _ at heval
  rw [hz0] at heval
  exact evalMod16_nonzero_on_186_pairs
    ⟨r % 48, Nat.mod_lt r (by decide)⟩ ⟨k % 4, Nat.mod_lt k (by decide)⟩ hcond heval.symm

private lemma not_half_of_not_dvd_cost_add_four {r k : ℕ} (hr : 5 ≤ r) (hk : r ≤ k)
    (hnd : ¬ 2 ^ (cost r + 4) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k)) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  intro hhalf
  unfold IsHalfConnected at hhalf
  rw [joinInd_edge_card, top_edge_card] at hhalf
  have hcost_lt : cost r ≤ r := by have := cost_add_bitSum r; omega
  have hexp : cost r + 5 ≤ r * (r - 1) / 2 + k * r := by
    have hkr : r * r ≤ k * r := Nat.mul_le_mul_right r hk
    have hr2 : 25 ≤ r * r := by nlinarith
    have hr5 : r + 5 ≤ r * r := by nlinarith
    omega
  have hd_mul : 2 ^ (cost r + 5) ∣ 2 * connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
    rw [hhalf]; exact Nat.pow_dvd_pow 2 hexp
  rw [show cost r + 5 = (cost r + 4) + 1 by omega, pow_succ'] at hd_mul
  exact hnd ((mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd_mul)

/-- Complete mod-48 pair exclusion for complete split graphs `K_r ∨ I_k`:
for every `r ≥ 4` and every `k : ℕ` outside the 6 surviving `(r % 48, k % 4)` pairs
`{(11, 2), (12, 0), (24, 1), (24, 3), (35, 0), (36, 0)}` (186 of 192 = 31/32 = 96.875%
of all pairs), `K_r ∨ I_k` is not half-connected. -/
theorem split_mod48_pairs_not_half {r k : ℕ} (hr : 4 ≤ r)
    (hcond : ¬ ((r % 48 = 11 ∧ k % 4 = 2) ∨
                (r % 48 = 12 ∧ k % 4 = 0) ∨
                (r % 48 = 24 ∧ (k % 4 = 1 ∨ k % 4 = 3)) ∨
                (r % 48 = 35 ∧ k % 4 = 0) ∨
                (r % 48 = 36 ∧ k % 4 = 0))) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  by_cases h24 : r % 24 ≠ 0 ∧ r % 24 ≠ 11 ∧ r % 24 ≠ 12
  · exact split_mod24_not_half hr h24
  · have hr11 : 11 ≤ r := by omega
    by_cases hk : r ≤ k
    · exact not_half_of_not_dvd_cost_add_four (by omega) hk (split_mod48_not_dvd (by omega) hk hcond)
    · exact split_conn_gt_half (by omega) (by omega)

/-- Unconditional mod-48 residue exclusion for complete split graphs `K_r ∨ I_k`:
for every `r ≥ 4` with `r % 48 ∉ {11, 12, 24, 35, 36}` (43 of 48 residue classes)
and every `k : ℕ`, `K_r ∨ I_k` is not half-connected. -/
theorem split_mod48_not_half {r k : ℕ} (hr : 4 ≤ r)
    (hmod : r % 48 ≠ 11 ∧ r % 48 ≠ 12 ∧ r % 48 ≠ 24 ∧ r % 48 ≠ 35 ∧ r % 48 ≠ 36) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) :=
  split_mod48_pairs_not_half hr (by omega)

/-- Direct corollary newly closing `r ≡ 0 (mod 48)` (previously open in `SplitMod24`)
for every `k : ℕ`. -/
theorem split_mod48_zero_not_half {r k : ℕ} (hr : 4 ≤ r) (h0 : r % 48 = 0) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) :=
  split_mod48_not_half hr (by omega)

#print axioms split_mod16_congr
#print axioms S2_coupled_rec
#print axioms S3_coupled_rec
#print axioms E0_rec
#print axioms E1_coupled_rec
#print axioms split_mod48_not_dvd
#print axioms split_mod48_pairs_not_half
#print axioms split_mod48_not_half
#print axioms split_mod48_zero_not_half
end OMA.S_half_connected_spanning_subgraphs.SplitMod48
