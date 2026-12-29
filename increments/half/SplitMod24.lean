import SplitClique

/-! Exact closed-form modulo-`2^(cost r + 3)` formula and period-24 2-adic valuation
classification for complete split graphs `K_r ∨ I_k` (`joinInd (⊤ : SimpleGraph (Fin r)) k`).

Main results:
* `split_mod8_congr`: for every `r ≥ 3` and `k ≥ r`,
  `connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k)` is congruent modulo
  `2 ^ (cost r + 3)` to
  `2 ^ cost r * ((r! / 2 ^ cost r) * (if Even k then U r else 2 * r * U r - V r) + f3 r)`.
* `V_rec`, `U_rec`, `V_mod8_period`, `U_mod8_period`, `oddTerm_mod8_period`:
  exact linear recurrences and pure period-24 periodicity modulo `8` for `V r`, `U r`,
  and `2 * r * U r - V r`.
* `split_mod6_v2`: for `r ≥ 3` with `r % 6 ∈ {1, 2, 3, 4}` and `k ≥ r`,
  `v_2(connectingCount (K_r ∨ I_k)) = cost r`.
* `k5_count`, `k6_count`: exact closed-form counts for `K_5 ∨ I_k` and `K_6 ∨ I_k`
  for all `k : ℕ`.
* `split_mod24_not_half`: for all `r ≥ 4` with `r % 24 ∉ {0, 11, 12}` (20/24 residue classes)
  and all `k : ℕ`, `¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k)`.
* `split_mod24_odd_k_not_half`: for all `r ≥ 4` with `r % 24 ∈ {11, 12}` and all odd `k : ℕ`,
  `¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k)`. -/
namespace OMA.S_half_connected_spanning_subgraphs.SplitMod24
open SimpleGraph Finset Colors Stars Joins SplitClique
open scoped Classical

/-! ### Partition-shape decomposition for `K_r ∨ I_k` -/

noncomputable def shapes (r : ℕ) : Finset (Multiset ℕ) :=
  (univ : Finset (Partition r)).image (shape (r := r))

lemma mem_shapes_iff {r : ℕ} {lam : Multiset ℕ} :
    lam ∈ shapes r ↔ lam.sum = r ∧ ∀ x ∈ lam, 0 < x := by
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := mem_image.mp h
    exact ⟨shape_sum p, shape_pos p⟩
  · rintro ⟨hsum, hpos⟩
    have hm := shapeCount_mul_denom lam hsum hpos
    have hpos_sc : 0 < shapeCount r lam :=
      Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hm
        exact Nat.factorial_ne_zero r hm.symm
    obtain ⟨p, hp⟩ := card_pos.mp hpos_sc
    exact mem_image.mpr ⟨p, mem_univ p, (mem_filter.mp hp).2⟩

noncomputable def shapeCoeff (r : ℕ) (lam : Multiset ℕ) : ℕ :=
  shapeCount r lam * (lam.card - 1).factorial *
    2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum

def shapeWeight (lam : Multiset ℕ) : ℕ :=
  (lam.map (fun x => 2 ^ x - 1)).sum

noncomputable def shapeTerm (r k : ℕ) (lam : Multiset ℕ) : ℤ :=
  (-1 : ℤ) ^ (lam.card - 1) * (shapeCoeff r lam : ℤ) * (shapeWeight lam : ℤ) ^ k

lemma connectingCount_eq_sum_shapes {r k : ℕ} (hr : 1 ≤ r) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) =
    ∑ lam ∈ shapes r, shapeTerm r k lam := by
  let o : Fin r := ⟨0, hr⟩
  have hf := Stars.formula o (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => (univ : Finset (Fin r)))
  have hterm_eq (p : Partition r) :
      term (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => (univ : Finset (Fin r))) p =
      (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial *
        (2 : ℤ) ^ internal (⊤ : SimpleGraph (Fin r)) p * (weight p univ : ℤ) ^ k := by
    unfold term
    simp [prod_const, card_univ, Fintype.card_fin]
  rw [show joinInd (⊤ : SimpleGraph (Fin r)) k =
    Stars.attach (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => univ) from rfl, hf]
  rw [← Finset.sum_fiberwise_of_maps_to (g := shape (r := r)) (t := shapes r)
    (fun p _ => mem_image_of_mem (shape (r := r)) (mem_univ p))]
  apply sum_congr rfl
  intro lam _
  have hconst : ∀ p ∈ univ.filter (fun p : Partition r => shape p = lam),
      term (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => univ) p =
      (-1 : ℤ) ^ (lam.card - 1) * (lam.card - 1).factorial *
        (2 : ℤ) ^ (lam.map (fun x => x * (x - 1) / 2)).sum *
        ((shapeWeight lam : ℕ) : ℤ) ^ k := by
    intro p hp
    have hs' := (mem_filter.mp hp).2
    rw [hterm_eq, ← shape_card, internal_top_eq, weight_top_eq, hs']
    rfl
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  change (shapeCount r lam : ℤ) * _ = shapeTerm r k lam
  unfold shapeTerm shapeCoeff
  push_cast
  ring

lemma shapeWeight_mod_two (lam : Multiset ℕ) (hpos : ∀ x ∈ lam, 0 < x) :
    shapeWeight lam ≡ lam.card [MOD 2] := by
  unfold shapeWeight
  induction lam using Multiset.induction_on with
  | empty => simp [Nat.ModEq]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hx : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hp2 : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
    have hxmod : 2 ^ x - 1 ≡ 1 [MOD 2] := by
      unfold Nat.ModEq
      have hp1 : 1 ≤ 2 ^ x := Nat.two_pow_pos x
      obtain ⟨u, hu⟩ := hp2
      omega
    have ih' := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
    rw [add_comm s.card 1]
    exact hxmod.add ih'

/-! ### Vanishing of even-block and high-excess odd-block shapes mod `2^(cost r + 3)` -/

private lemma multiset_sum_le_card_of_le_one (s : Multiset ℕ) (h : ∀ x ∈ s, x ≤ 1) :
    s.sum ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    omega

private lemma multiset_eq_pair_of_card_two {s : Multiset ℕ} (h : s.card = 2) :
    ∃ a b, s = a ::ₘ b ::ₘ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a t _ =>
    simp only [Multiset.card_cons] at h
    have ht : t.card = 1 := by omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp ht
    exact ⟨a, b, rfl⟩

private lemma multiset_eq_replicate_of_all_one {s : Multiset ℕ}
    (h : ∀ x ∈ s, x = 1) : s = Multiset.replicate s.card 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a = 1 := h a (Multiset.mem_cons_self _ _)
    subst ha
    simp only [Multiset.card_cons, Multiset.replicate_succ]
    congr 1
    exact ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma even_card_dvd_shapeTerm {r k : ℕ} (hr : 3 ≤ r) (hk : r ≤ k)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r) (hev : Even lam.card) :
    (2 : ℤ) ^ (cost r + 3) ∣ shapeTerm r k lam := by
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
    subst this
    simp at hsum
    omega
  have hex_big_if_le1_false :
      (¬ ∀ x ∈ lam, x ≤ 1) → 1 ≤ (lam.map (fun x => x * (x - 1) / 2)).sum := by
    intro hnot
    have hex : ∃ x ∈ lam, 2 ≤ x := by
      by_contra hall
      apply hnot
      intro x hx
      by_contra hx2
      exact hall ⟨x, hx, by omega⟩
    obtain ⟨x0, hx0, hx2⟩ := hex
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 : 1 ≤ x0 * (x0 - 1) / 2 := by
      have : 2 ≤ x0 * (x0 - 1) := by
        calc 2 = 2 * 1 := by decide
          _ ≤ x0 * (x0 - 1) := Nat.mul_le_mul hx2 (by omega)
      omega
    omega
  suffices hd_nat : 2 ^ (cost r + 3) ∣ shapeCoeff r lam * (shapeWeight lam) ^ k by
    have hd_int : (2 : ℤ) ^ (cost r + 3) ∣ ((shapeCoeff r lam * (shapeWeight lam) ^ k : ℕ) : ℤ) := by
      exact_mod_cast hd_nat
    unfold shapeTerm
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    simpa [Nat.cast_mul, Nat.cast_pow] using hd_int
  have hcost_bs := cost_add_bitSum r
  by_cases hbs : 2 ≤ bitSum r
  · have hcoeff2 : 2 ∣ shapeCoeff r lam := by
      unfold shapeCoeff
      by_cases hc4 : 4 ≤ lam.card
      · have h2f : (2 : ℕ).factorial ∣ (lam.card - 1).factorial :=
          Nat.factorial_dvd_factorial (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2f _) _
      · have hc2 : lam.card = 2 := by obtain ⟨u, hu⟩ := hev; omega
        have hnot1 : ¬ ∀ x ∈ lam, x ≤ 1 := by
          intro hall
          have := multiset_sum_le_card_of_le_one lam hall
          omega
        have he1 := hex_big_if_le1_false hnot1
        have h2e : 2 ∣ 2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum :=
          (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_dvd_pow 2 he1
        exact dvd_mul_of_dvd_right h2e _
    have hk1 : 2 ^ (k + 1) ∣ shapeCoeff r lam * (shapeWeight lam) ^ k := by
      rw [pow_succ']
      exact mul_dvd_mul hcoeff2 hwk
    exact (Nat.pow_dvd_pow 2 (by omega : cost r + 3 ≤ k + 1)).trans hk1
  · have hbs1 : bitSum r = 1 := by
      have := bitSum_pos (show 0 < r by omega)
      omega
    have hr4 : 4 ≤ r := by
      by_contra hlt
      have : r = 3 := by omega
      subst this
      have := bitSum_three
      omega
    have hle_k2 : cost r + 3 ≤ k + 2 := by omega
    refine (Nat.pow_dvd_pow 2 hle_k2).trans ?_
    obtain ⟨u, hu⟩ := hev
    by_cases hc6 : 6 ≤ lam.card
    · have h4f : (4 : ℕ).factorial ∣ (lam.card - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have h4c : 2 ^ 2 ∣ shapeCoeff r lam := by
        unfold shapeCoeff
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((by decide : 2 ^ 2 ∣ (4 : ℕ).factorial).trans h4f) _) _
      rw [show k + 2 = 2 + k by omega, pow_add]
      exact mul_dvd_mul h4c hwk
    · have hc24 : lam.card = 2 ∨ lam.card = 4 := by omega
      rcases hc24 with hc2 | hc4
      · obtain ⟨a, b, rfl⟩ := multiset_eq_pair_of_card_two hc2
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
        have ha1 : 1 ≤ a := hpos a (by simp)
        have hb1 : 1 ≤ b := hpos b (by simp)
        have he2 : 2 ≤ ((a ::ₘ b ::ₘ 0).map (fun x => x * (x - 1) / 2)).sum := by
          simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          by_cases ha3 : 3 ≤ a
          · have : 6 ≤ a * (a - 1) := Nat.mul_le_mul ha3 (by omega : 2 ≤ a - 1)
            omega
          · by_cases hb3 : 3 ≤ b
            · have : 6 ≤ b * (b - 1) := Nat.mul_le_mul hb3 (by omega : 2 ≤ b - 1)
              omega
            · have : a = 2 ∧ b = 2 := by omega
              rcases this with ⟨rfl, rfl⟩
              decide
        have h4c : 2 ^ 2 ∣ shapeCoeff r (a ::ₘ b ::ₘ 0) := by
          unfold shapeCoeff
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 he2) _
        rw [show k + 2 = 2 + k by omega, pow_add]
        exact mul_dvd_mul h4c hwk
      · by_cases hall1 : ∀ x ∈ lam, x ≤ 1
        · have hall_eq1 : ∀ x ∈ lam, x = 1 := fun x hx => by
            have := hpos x hx; have := hall1 x hx; omega
          have hrep := multiset_eq_replicate_of_all_one hall_eq1
          rw [hc4] at hrep
          have hw4 : shapeWeight lam = 4 := by
            rw [hrep]; decide
          have hwk2 : 2 ^ (k + 2) ∣ (shapeWeight lam) ^ k := by
            rw [hw4, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
            exact Nat.pow_dvd_pow 2 (by omega : k + 2 ≤ 2 * k)
          exact dvd_mul_of_dvd_right hwk2 _
        · have he1 := hex_big_if_le1_false hall1
          have h2f : 2 ∣ (lam.card - 1).factorial := by
            rw [hc4]; decide
          have h2e : 2 ∣ 2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum :=
            (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_dvd_pow 2 he1
          have h4c : 2 ^ 2 ∣ shapeCoeff r lam := by
            unfold shapeCoeff
            rw [mul_assoc]
            exact dvd_mul_of_dvd_right (mul_dvd_mul h2f h2e) _
          rw [show k + 2 = 2 + k by omega, pow_add]
          exact mul_dvd_mul h4c hwk

lemma block_excess_ge_three (x : ℕ) (hx : 4 ≤ x) :
    x + 3 ≤ x * (x - 1) / 2 + bitSum x := by
  rcases x with _ | _ | _ | _ | _ | x
  · omega
  · omega
  · omega
  · omega
  · have hb4 : bitSum 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, bitSum_even, bitSum_two]
    rw [hb4]
  · have hmul : 2 * (x + 5 + 3) ≤ (x + 5) * (x + 4) := by nlinarith
    have hdiv : x + 5 + 3 ≤ (x + 5) * (x + 4) / 2 := by omega
    simpa only [Nat.add_sub_cancel] using hdiv.trans (Nat.le_add_right _ _)

private lemma multiset_excess_ge_sum (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.sum ≤ (s.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    have h1 := block_excess_nonneg a (hpos a (Multiset.mem_cons_self _ _))
    have h2 := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    omega

lemma v2_shapeCoeff_odd_ge {r : ℕ} (hr : 1 ≤ r) (lam : Multiset ℕ)
    (hsum : lam.sum = r) (hpos : ∀ x ∈ lam, 0 < x) (hodd : Odd lam.card) :
    cost r + ((lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum - r) ≤
      v2 (shapeCoeff r lam) := by
  have hkey := v2_shape_coeff hr lam hsum hpos
  change v2 (shapeCoeff r lam) + bitSum r + bitSum (lam.card - 1) = _ at hkey
  have hcard_odd : bitSum lam.card = bitSum (lam.card - 1) + 1 := by
    obtain ⟨u, hu⟩ := hodd
    rw [hu, show 2 * u + 1 - 1 = 2 * u by omega, bitSum_odd, bitSum_even]
    omega
  have hsub : bitSum lam.card ≤ ∑ t ∈ lam.toFinset, bitSum (lam.count t) := by
    rw [← Multiset.toFinset_sum_count_eq lam]
    exact bitSum_finset_sum_le lam.toFinset (fun t => lam.count t)
  have hrc := cost_add_bitSum r
  omega

lemma shapeCoeff_ne_zero {r : ℕ} (lam : Multiset ℕ)
    (hsum : lam.sum = r) (hpos : ∀ x ∈ lam, 0 < x) :
    shapeCoeff r lam ≠ 0 := by
  unfold shapeCoeff
  refine mul_ne_zero (mul_ne_zero ?_ (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by decide))
  intro h0
  have hm := shapeCount_mul_denom lam hsum hpos
  rw [h0, zero_mul] at hm
  exact Nat.factorial_ne_zero r hm.symm

lemma odd_high_excess_dvd_shapeTerm {r k : ℕ} (hr : 1 ≤ r)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r) (hodd : Odd lam.card)
    (hex : (∃ x ∈ lam, 4 ≤ x) ∨ 2 ≤ lam.count 3) :
    (2 : ℤ) ^ (cost r + 3) ∣ shapeTerm r k lam := by
  have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
  have hex3 : r + 3 ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
    rcases hex with ⟨x0, hx0, hx4⟩ | hc3
    · obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_three x0 hx4
      have h2 := multiset_excess_ge_sum rest (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      omega
    · have h3_mem1 : 3 ∈ lam := Multiset.count_pos.mp (by omega)
      obtain ⟨rest1, rfl⟩ := Multiset.exists_cons_of_mem h3_mem1
      simp only [Multiset.count_cons_self] at hc3
      have h3_mem2 : 3 ∈ rest1 := Multiset.count_pos.mp (by omega)
      obtain ⟨rest2, rfl⟩ := Multiset.exists_cons_of_mem h3_mem2
      simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
      have h1 := block_excess_ge_two 3 (by decide)
      have h2 := multiset_excess_ge_sum rest2
        (fun y hy => hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)))
      omega
  have hv := v2_shapeCoeff_odd_ge hr lam hsum hpos hodd
  have hv3 : cost r + 3 ≤ v2 (shapeCoeff r lam) := by omega
  have hd_nat : 2 ^ (cost r + 3) ∣ shapeCoeff r lam :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (shapeCoeff_ne_zero lam hsum hpos)).mpr hv3
  have hd_int : (2 : ℤ) ^ (cost r + 3) ∣ (shapeCoeff r lam : ℤ) := by exact_mod_cast hd_nat
  unfold shapeTerm
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_int _) _

/-! ### Surviving odd-block families `A = (2^a, 1^{r-2a})` and `B = (3, 2^a, 1^{r-3-2a})` -/

def shapeA (r a : ℕ) : Multiset ℕ :=
  Multiset.replicate a 2 + Multiset.replicate (r - 2 * a) 1

def idxA (r : ℕ) : Finset ℕ :=
  (range (r / 2 + 1)).filter (fun a => Odd (r - a))

def shapeB (r a : ℕ) : Multiset ℕ :=
  3 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 3 - 2 * a) 1)

def idxB (r : ℕ) : Finset ℕ :=
  (range ((r - 3) / 2 + 1)).filter (fun a => Odd (r - 2 - a))

lemma shapeA_count_two (r a : ℕ) : (shapeA r a).count 2 = a := by
  simp [shapeA, Multiset.count_replicate]

lemma shapeA_count_three (r a : ℕ) : (shapeA r a).count 3 = 0 := by
  simp [shapeA, Multiset.count_replicate]

lemma shapeB_count_two (r a : ℕ) : (shapeB r a).count 2 = a := by
  simp [shapeB, Multiset.count_replicate]

lemma shapeB_count_three (r a : ℕ) : (shapeB r a).count 3 = 1 := by
  simp [shapeB, Multiset.count_replicate]

lemma shapeA_inj (r : ℕ) : Function.Injective (shapeA r) := by
  intro a1 a2 h
  have := congrArg (fun s => s.count 2) h
  simpa only [shapeA_count_two] using this

lemma shapeB_inj (r : ℕ) : Function.Injective (shapeB r) := by
  intro a1 a2 h
  have := congrArg (fun s => s.count 2) h
  simpa only [shapeB_count_two] using this

lemma disjoint_image_AB (r : ℕ) :
    Disjoint ((idxA r).image (shapeA r)) ((idxB r).image (shapeB r)) := by
  rw [Finset.disjoint_left]
  intro lam hA hB
  obtain ⟨a1, _, rfl⟩ := mem_image.mp hA
  obtain ⟨a2, _, heq⟩ := mem_image.mp hB
  have hc := congrArg (fun s => s.count 3) heq
  rw [shapeB_count_three, shapeA_count_three] at hc
  omega

lemma shapeA_mem_shapes {r a : ℕ} (ha : a ∈ idxA r) : shapeA r a ∈ shapes r := by
  have ha_lt := (mem_range.mp (mem_filter.mp ha).1)
  refine mem_shapes_iff.mpr ⟨?_, ?_⟩
  · unfold shapeA
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · intro x hx
    unfold shapeA at hx
    rcases Multiset.mem_add.mp hx with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; decide
    · rw [(Multiset.mem_replicate.mp h).2]; decide

lemma shapeB_mem_shapes {r a : ℕ} (hr : 3 ≤ r) (ha : a ∈ idxB r) :
    shapeB r a ∈ shapes r := by
  have ha_lt := (mem_range.mp (mem_filter.mp ha).1)
  refine mem_shapes_iff.mpr ⟨?_, ?_⟩
  · unfold shapeB
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · intro x hx
    unfold shapeB at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · decide
    · rcases Multiset.mem_add.mp hx' with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; decide
      · rw [(Multiset.mem_replicate.mp h).2]; decide

lemma shape_outside_AB_vanishes {r k : ℕ} (hr : 3 ≤ r) (hk : r ≤ k)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (hnotA : lam ∉ (idxA r).image (shapeA r))
    (hnotB : lam ∉ (idxB r).image (shapeB r)) :
    (2 : ℤ) ^ (cost r + 3) ∣ shapeTerm r k lam := by
  rcases Nat.even_or_odd lam.card with hev | hodd
  · exact even_card_dvd_shapeTerm hr hk hlam hev
  · refine odd_high_excess_dvd_shapeTerm (by omega) hlam hodd ?_
    by_contra hlow
    have hno4 : ∀ x ∈ lam, x ≤ 3 := by
      intro x hx
      by_contra hx4
      exact hlow (Or.inl ⟨x, hx, by omega⟩)
    have hc3_le : lam.count 3 ≤ 1 := by
      by_contra hc2
      exact hlow (Or.inr (by omega))
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hall123 : ∀ x ∈ lam, x = 1 ∨ x = 2 ∨ x = 3 := fun x hx => by
      have := hpos x hx; have := hno4 x hx; omega
    let c1 := lam.count 1
    let c2 := lam.count 2
    let c3 := lam.count 3
    have hlam_eq : lam = Multiset.replicate c3 3 + (Multiset.replicate c2 2 + Multiset.replicate c1 1) := by
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases hx1 : x = 1
      · subst hx1; simp [c1]
      · by_cases hx2 : x = 2
        · subst hx2; simp [c2]
        · by_cases hx3 : x = 3
          · subst hx3; simp [c3]
          · simp only [Ne.symm hx1, Ne.symm hx2, Ne.symm hx3, ↓reduceIte, add_zero]
            by_contra hne
            rcases hall123 x (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)) with rfl | rfl | rfl <;>
              contradiction
    have hsum_c : 3 * c3 + 2 * c2 + c1 = r := by
      have hs := congrArg Multiset.sum hlam_eq
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hcard_c : lam.card = c3 + c2 + c1 := by
      have hc := congrArg Multiset.card hlam_eq
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      omega
    have hc3_cases : c3 = 0 ∨ c3 = 1 := by omega
    rcases hc3_cases with hc3_0 | hc3_1
    · apply hnotA
      refine mem_image.mpr ⟨c2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have : r - c2 = lam.card := by omega
        rwa [this]
      · rw [hlam_eq, hc3_0, show c1 = r - 2 * c2 by omega]
        simp [shapeA]
    · apply hnotB
      refine mem_image.mpr ⟨c2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have : r - 2 - c2 = lam.card := by omega
        rwa [this]
      · rw [hlam_eq, hc3_1, show c1 = r - 3 - 2 * c2 by omega]
        simp [shapeB]

lemma connectingCount_mod_AB {r k : ℕ} (hr : 3 ≤ r) (hk : r ≤ k) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
    (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) +
      (∑ a ∈ idxB r, shapeTerm r k (shapeB r a))
    [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
  rw [connectingCount_eq_sum_shapes (by omega)]
  let AB := (idxA r).image (shapeA r) ∪ (idxB r).image (shapeB r)
  have hsub : AB ⊆ shapes r := by
    intro lam hmem
    rcases mem_union.mp hmem with hA | hB
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact shapeA_mem_shapes ha
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
      exact shapeB_mem_shapes hr ha
  have hsplit : ∑ lam ∈ shapes r, shapeTerm r k lam =
      (∑ lam ∈ AB, shapeTerm r k lam) + ∑ lam ∈ shapes r \ AB, shapeTerm r k lam := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
  have hdvd_rest : (2 : ℤ) ^ (cost r + 3) ∣ ∑ lam ∈ shapes r \ AB, shapeTerm r k lam := by
    refine dvd_sum fun lam hmem => ?_
    have ⟨hs, hnot⟩ := mem_sdiff.mp hmem
    rw [mem_union, not_or] at hnot
    exact shape_outside_AB_vanishes hr hk hs hnot.1 hnot.2
  have hAB_sum : ∑ lam ∈ AB, shapeTerm r k lam =
      (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) +
        (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) := by
    rw [sum_union (disjoint_image_AB r),
      sum_image (fun x _ y _ h => shapeA_inj r h),
      sum_image (fun x _ y _ h => shapeB_inj r h)]
  rw [hsplit, hAB_sum, Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := hdvd_rest
  exact ⟨-q, by linarith⟩

/-! ### Exact closed-form evaluation of Family A and Family B modulo `2^(cost r + 3)` -/

def oddFact (r : ℕ) : ℕ := r.factorial / 2 ^ cost r

lemma pow_cost_mul_oddFact (r : ℕ) : 2 ^ cost r * oddFact r = r.factorial :=
  Nat.mul_div_cancel' (cost_dvd r)

lemma odd_oddFact (r : ℕ) : Odd (oddFact r) := by
  rw [Nat.odd_iff]
  by_contra hev
  have hd2 : 2 ∣ oddFact r := ⟨oddFact r / 2, by omega⟩
  apply cost_not r
  rw [← pow_cost_mul_oddFact r, pow_succ]
  exact mul_dvd_mul_left (2 ^ cost r) hd2

def U (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Odd, n * n.choose (r - n)

def V (r : ℕ) : ℕ :=
  ∑ n ∈ (range (r + 1)).filter Odd, n.choose (r - n)

def f3 (r : ℕ) : ℕ :=
  if r % 2 = 1 ∧ ((r - 1) / 2) % 3 ≠ 0 then 4 else 0

private lemma odd_sq_mod_eight {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) :
    w ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨m, rfl⟩ := hw
  rw [Int.modEq_iff_dvd]
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨-t * (2 * t + 1), by ring⟩
  · exact ⟨-(2 * t + 1) * (t + 1), by ring⟩

private lemma odd_pow_mod_eight {w : ℤ} (hw : ∃ m : ℤ, w = 2 * m + 1) (k : ℕ) :
    w ^ k ≡ (if Even k then 1 else w) [ZMOD 8] := by
  have hsq := odd_sq_mod_eight hw
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos ⟨j, rfl⟩, show j + j = 2 * j by omega, pow_mul]
    simpa using hsq.pow j
  · have hnot : ¬ Even (2 * j + 1) := by rintro ⟨u, hu⟩; omega
    rw [if_neg hnot, pow_add, pow_one, pow_mul]
    simpa using (hsq.pow j).mul_right w

lemma shapeDenom_shapeA {r a : ℕ} (_ha : 2 * a ≤ r) :
    shapeDenom (shapeA r a) = 2 ^ a * a.factorial * (r - 2 * a).factorial := by
  unfold shapeDenom shapeA
  have hprod1 : ((Multiset.replicate a 2 + Multiset.replicate (r - 2 * a) 1).map Nat.factorial).prod =
      2 ^ a := by
    simp [Nat.factorial]
  have htf_sub : (Multiset.replicate a 2 + Multiset.replicate (r - 2 * a) 1).toFinset ⊆
      ({1, 2} : Finset ℕ) := by
    intro x hx
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; simp
    · rw [(Multiset.mem_replicate.mp h).2]; simp
  have hprod2 :
      ∏ t ∈ (Multiset.replicate a 2 + Multiset.replicate (r - 2 * a) 1).toFinset,
        ((Multiset.replicate a 2 + Multiset.replicate (r - 2 * a) 1).count t).factorial =
      (r - 2 * a).factorial * a.factorial := by
    rw [Finset.prod_subset htf_sub (fun t _ ht => by
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ht)]
      rfl)]
    rw [prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), prod_singleton]
    simp [Multiset.count_replicate]
  rw [hprod1, hprod2]
  ring

lemma shapeCoeff_shapeA_mul {r a : ℕ} (ha : 2 * a ≤ r) (hpos_n : 1 ≤ r - a) :
    shapeCoeff r (shapeA r a) * (r - a) = r.factorial * (r - a).choose a := by
  have hsum : (shapeA r a).sum = r := by
    unfold shapeA
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  have hpos : ∀ x ∈ shapeA r a, 0 < x := by
    intro x hx; unfold shapeA at hx
    rcases Multiset.mem_add.mp hx with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hmul := shapeCount_mul_denom (shapeA r a) hsum hpos
  rw [shapeDenom_shapeA ha] at hmul
  have hcard : (shapeA r a).card = r - a := by
    unfold shapeA
    simp only [Multiset.card_add, Multiset.card_replicate]
    omega
  have he : ((shapeA r a).map (fun x => x * (x - 1) / 2)).sum = a := by
    unfold shapeA
    simp
  let n := r - a
  have hna : n - a = r - 2 * a := by omega
  have hn_fac : n * (n - 1).factorial = n.factorial :=
    Nat.mul_factorial_pred (by omega)
  have hch : n.choose a * a.factorial * (n - a).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hkey : (shapeCoeff r (shapeA r a) * n) * (a.factorial * (r - 2 * a).factorial) =
      (r.factorial * n.choose a) * (a.factorial * (r - 2 * a).factorial) := by
    unfold shapeCoeff
    rw [hcard, he]
    change (shapeCount r (shapeA r a) * (n - 1).factorial * 2 ^ a * n) *
        (a.factorial * (r - 2 * a).factorial) = _
    calc
      (shapeCount r (shapeA r a) * (n - 1).factorial * 2 ^ a * n) *
          (a.factorial * (r - 2 * a).factorial)
        = (shapeCount r (shapeA r a) * (2 ^ a * a.factorial * (r - 2 * a).factorial)) *
            (n * (n - 1).factorial) := by ring
      _ = r.factorial * n.factorial := by rw [hmul, hn_fac]
      _ = r.factorial * (n.choose a * a.factorial * (r - 2 * a).factorial) := by
          rw [← hch, hna]
      _ = (r.factorial * n.choose a) * (a.factorial * (r - 2 * a).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hkey

lemma sum_familyA_mod8 {r k : ℕ} :
    (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) ≡
    (2 : ℤ) ^ cost r *
      ((oddFact r : ℤ) *
        (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)))
    [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
  let F (n : ℕ) : ℤ :=
    if Even k then (oddFact r : ℤ) * (n : ℤ) * (n.choose (r - n) : ℤ)
    else (oddFact r : ℤ) * (2 * (r : ℤ) * (n : ℤ) * (n.choose (r - n) : ℤ) - (n.choose (r - n) : ℤ))
  have htermA : ∀ a ∈ idxA r,
      shapeTerm r k (shapeA r a) ≡ (2 : ℤ) ^ cost r * F (r - a)
        [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have hodd_n : Odd (r - a) := (mem_filter.mp ha).2
    have ha2 : 2 * a ≤ r := by omega
    let n := r - a
    have hn_pos : 1 ≤ n := by obtain ⟨u, hu⟩ := hodd_n; omega
    have hcm := shapeCoeff_shapeA_mul ha2 hn_pos
    change shapeCoeff r (shapeA r a) * n = r.factorial * n.choose a at hcm
    rw [← pow_cost_mul_oddFact r, mul_assoc] at hcm
    have hcop : Nat.Coprime (2 ^ cost r) n :=
      (Nat.coprime_two_left.mpr hodd_n).pow_left (cost r)
    have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
      hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm⟩
    let q := shapeCoeff r (shapeA r a) / 2 ^ cost r
    have hcq : shapeCoeff r (shapeA r a) = 2 ^ cost r * q :=
      (Nat.mul_div_cancel' hdvd_c).symm
    have hqn : q * n = oddFact r * n.choose a := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
      calc 2 ^ cost r * (q * n) = (2 ^ cost r * q) * n := by ring
        _ = shapeCoeff r (shapeA r a) * n := by rw [← hcq]
        _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm
    have hcard : (shapeA r a).card = n := by
      unfold shapeA
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega
    have hsign : (-1 : ℤ) ^ ((shapeA r a).card - 1) = 1 := by
      rw [hcard]
      obtain ⟨u, hu⟩ := hodd_n
      change (-1 : ℤ) ^ (r - a - 1) = 1
      rw [hu, show 2 * u + 1 - 1 = 2 * u by omega]
      exact Even.neg_one_pow ⟨u, by omega⟩
    have hw : shapeWeight (shapeA r a) = r + a := by
      unfold shapeWeight shapeA
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, smul_eq_mul,
        show 2 ^ 2 - 1 = 3 by decide, show 2 ^ 1 - 1 = 1 by decide]
      omega
    have hw_int : (shapeWeight (shapeA r a) : ℤ) = 2 * (r : ℤ) - (n : ℤ) := by
      rw [hw]; dsimp only [n]; omega
    have hn_odd_int : ∃ m : ℤ, (n : ℤ) = 2 * m + 1 := by
      obtain ⟨u, hu⟩ := hodd_n; exact ⟨u, by omega⟩
    have hw_odd_int : ∃ m : ℤ, (2 * (r : ℤ) - (n : ℤ)) = 2 * m + 1 := by
      obtain ⟨u, hu⟩ := hodd_n; exact ⟨(r : ℤ) - (u : ℤ) - 1, by omega⟩
    have hn_sq := odd_sq_mod_eight hn_odd_int
    have hq_mod : (q : ℤ) ≡ (oddFact r : ℤ) * (n : ℤ) * (n.choose a : ℤ) [ZMOD 8] := by
      have h1 : (q : ℤ) ≡ (q : ℤ) * (n : ℤ) ^ 2 [ZMOD 8] := by
        simpa using (hn_sq.mul_left (q : ℤ)).symm
      have h2 : (q : ℤ) * (n : ℤ) ^ 2 = (oddFact r : ℤ) * (n : ℤ) * (n.choose a : ℤ) := by
        have hqn_z : (q : ℤ) * (n : ℤ) = (oddFact r : ℤ) * (n.choose a : ℤ) := by
          exact_mod_cast hqn
        calc (q : ℤ) * (n : ℤ) ^ 2 = ((q : ℤ) * (n : ℤ)) * (n : ℤ) := by ring
          _ = ((oddFact r : ℤ) * (n.choose a : ℤ)) * (n : ℤ) := by rw [hqn_z]
          _ = (oddFact r : ℤ) * (n : ℤ) * (n.choose a : ℤ) := by ring
      rwa [h2] at h1
    have hw_pow := odd_pow_mod_eight hw_odd_int k
    have ha_eq : a = r - n := by omega
    have hprod_mod : (q : ℤ) * (shapeWeight (shapeA r a) : ℤ) ^ k ≡ F n [ZMOD 8] := by
      rw [hw_int]
      have hm1 := hq_mod.mul hw_pow
      rw [ha_eq] at hm1
      by_cases hev : Even k
      · simp only [F, hev, ↓reduceIte] at hm1 ⊢
        simpa using hm1
      · simp only [F, hev, ↓reduceIte] at hm1 ⊢
        refine hm1.trans ?_
        have hexp : ((oddFact r : ℤ) * (n : ℤ) * (n.choose (r - n) : ℤ)) * (2 * (r : ℤ) - (n : ℤ)) =
            (oddFact r : ℤ) * (2 * (r : ℤ) * (n : ℤ) * (n.choose (r - n) : ℤ) -
              (n : ℤ) ^ 2 * (n.choose (r - n) : ℤ)) := by ring
        rw [hexp]
        refine Int.ModEq.mul_left (oddFact r : ℤ) ?_
        refine Int.ModEq.sub_left _ ?_
        simpa using hn_sq.mul_right (n.choose (r - n) : ℤ)
    have hst : shapeTerm r k (shapeA r a) =
        (2 : ℤ) ^ cost r * ((q : ℤ) * (shapeWeight (shapeA r a) : ℤ) ^ k) := by
      unfold shapeTerm
      rw [hsign, one_mul, hcq]
      push_cast
      ring
    rw [hst, show (2 : ℤ) ^ (cost r + 3) = (2 : ℤ) ^ cost r * 8 by rw [pow_add]; norm_num]
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hprod_mod
    rw [Int.modEq_iff_dvd]
    exact ⟨w, by change (2 : ℤ) ^ cost r * F n - (2 : ℤ) ^ cost r * ((q : ℤ) * (shapeWeight (shapeA r a) : ℤ) ^ k) = _; rw [← mul_sub, hw]; ring⟩
  have hsum1 : (∑ a ∈ idxA r, shapeTerm r k (shapeA r a)) ≡
      ∑ a ∈ idxA r, (2 : ℤ) ^ cost r * F (r - a) [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
    rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rw [← Int.modEq_iff_dvd]
    exact htermA a ha
  refine hsum1.trans ?_
  rw [← mul_sum]
  suffices hsumF : (∑ a ∈ idxA r, F (r - a)) =
      (oddFact r : ℤ) * (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) by
    rw [hsumF]
  have hinj : ∀ a1 ∈ idxA r, ∀ a2 ∈ idxA r, r - a1 = r - a2 → a1 = a2 := by
    intro a1 ha1 a2 ha2 he
    have h1 := mem_range.mp (mem_filter.mp ha1).1
    have h2 := mem_range.mp (mem_filter.mp ha2).1
    omega
  rw [← sum_image hinj]
  have himg_sub : (idxA r).image (fun a => r - a) ⊆ (range (r + 1)).filter Odd := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp ha).2⟩
  have hzero_out : ∀ n ∈ (range (r + 1)).filter Odd,
      n ∉ (idxA r).image (fun a => r - a) → F n = 0 := by
    intro n hn hnot
    have hn_le : n ≤ r := by have := mem_range.mp (mem_filter.mp hn).1; omega
    have hn_odd : Odd n := (mem_filter.mp hn).2
    have hlt2 : 2 * n < r := by
      by_contra hge
      apply hnot
      refine mem_image.mpr ⟨r - n, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show r - (r - n) = n by omega]
    have hch0 : n.choose (r - n) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [F, hch0]
  rw [sum_subset himg_sub hzero_out]
  by_cases hev : Even k
  · simp only [F, hev, ↓reduceIte, U, Nat.cast_sum, Nat.cast_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro n _; ring
  · simp only [F, hev, ↓reduceIte, U, V, Nat.cast_sum, Nat.cast_mul]
    rw [← mul_sum]
    congr 1
    rw [sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro n _; ring

lemma shapeDenom_shapeB {r a : ℕ} (_ha : 2 * a + 3 ≤ r) :
    shapeDenom (shapeB r a) = 6 * 2 ^ a * a.factorial * (r - 3 - 2 * a).factorial := by
  unfold shapeDenom shapeB
  have hprod1 :
      (((3 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 3 - 2 * a) 1)).map
        Nat.factorial)).prod = 6 * 2 ^ a := by
    simp [Nat.factorial]
  let lam := 3 ::ₘ (Multiset.replicate a 2 + Multiset.replicate (r - 3 - 2 * a) 1)
  have htf_sub : lam.toFinset ⊆ ({1, 2, 3} : Finset ℕ) := by
    intro x hx
    rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hx) with rfl | hx'
    · simp
    · rcases Multiset.mem_add.mp hx' with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; simp
      · rw [(Multiset.mem_replicate.mp h).2]; simp
  have hprod2 : ∏ t ∈ lam.toFinset, (lam.count t).factorial =
      (r - 3 - 2 * a).factorial * a.factorial := by
    rw [Finset.prod_subset htf_sub (fun t _ ht => by
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ht)]
      rfl)]
    rw [prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), prod_singleton]
    simp [lam, Multiset.count_replicate]
  change (lam.map Nat.factorial).prod * (∏ t ∈ lam.toFinset, (lam.count t).factorial) = _
  rw [hprod1, hprod2]
  ring

lemma three_mul_shapeCoeff_shapeB {r a : ℕ} (ha : 2 * a + 3 ≤ r) :
    3 * shapeCoeff r (shapeB r a) = 4 * r.factorial * (r - 3 - a).choose a := by
  have hsum : (shapeB r a).sum = r := by
    unfold shapeB
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  have hpos : ∀ x ∈ shapeB r a, 0 < x := by
    intro x hx; unfold shapeB at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · decide
    · rcases Multiset.mem_add.mp hx' with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hmul := shapeCount_mul_denom (shapeB r a) hsum hpos
  rw [shapeDenom_shapeB ha] at hmul
  have hcard : (shapeB r a).card - 1 = r - 3 - a := by
    unfold shapeB
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    omega
  have he : ((shapeB r a).map (fun x => x * (x - 1) / 2)).sum = 3 + a := by
    unfold shapeB
    simp
  have hch : (r - 3 - a).choose a * a.factorial * (r - 3 - 2 * a).factorial =
      (r - 3 - a).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ r - 3 - a by omega)
    rwa [show r - 3 - a - a = r - 3 - 2 * a by omega] at h
  have hkey : (3 * shapeCoeff r (shapeB r a)) * (a.factorial * (r - 3 - 2 * a).factorial) =
      (4 * r.factorial * (r - 3 - a).choose a) * (a.factorial * (r - 3 - 2 * a).factorial) := by
    unfold shapeCoeff
    rw [hcard, he, pow_add]
    calc
      (3 * (shapeCount r (shapeB r a) * (r - 3 - a).factorial * (2 ^ 3 * 2 ^ a))) *
          (a.factorial * (r - 3 - 2 * a).factorial)
        = 4 * (shapeCount r (shapeB r a) *
            (6 * 2 ^ a * a.factorial * (r - 3 - 2 * a).factorial)) *
            (r - 3 - a).factorial := by ring
      _ = 4 * r.factorial * (r - 3 - a).factorial := by rw [hmul]
      _ = 4 * r.factorial * ((r - 3 - a).choose a * a.factorial * (r - 3 - 2 * a).factorial) := by
          rw [← hch]
      _ = (4 * r.factorial * (r - 3 - a).choose a) *
          (a.factorial * (r - 3 - 2 * a).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hkey

private lemma even_choose_odd_mod_two (c : ℕ) :
    ∀ d : ℕ, (2 * c).choose (2 * d + 1) % 2 = 0 := by
  induction c with
  | zero => intro d; simp
  | succ c ih =>
    intro d
    cases d with
    | zero =>
      rw [Nat.choose_one_right]; omega
    | succ d =>
      have hsplit : (2 * (c + 1)).choose (2 * (d + 1) + 1) =
          (2 * c).choose (2 * d + 1) + (2 * c).choose (2 * (d + 1) + 1) +
            2 * (2 * c).choose (2 * (d + 1)) := by
        rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega,
          show 2 * (d + 1) + 1 = (2 * d + 2) + 1 by omega,
          Nat.choose_succ_succ (2 * c + 1) (2 * d + 2),
          show 2 * d + 2 = (2 * d + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * c) (2 * d + 1),
          Nat.choose_succ_succ (2 * c) ((2 * d + 1) + 1)]
        simp only [Nat.succ_eq_add_one]
        have h1 : 2 * (d + 1) = 2 * d + 2 := by omega
        have h2 : 2 * d + 1 + 1 = 2 * d + 2 := by omega
        rw [h1, h2]
        ring
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.add_mod, ih d, ih (d + 1)]

private lemma choose_two_mul_mod_two (c : ℕ) :
    ∀ d : ℕ, (2 * c).choose (2 * d) % 2 = c.choose d % 2 := by
  induction c with
  | zero =>
    intro d
    cases d with
    | zero => simp
    | succ d =>
      rw [mul_zero, show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.choose_zero_succ,
        Nat.choose_zero_succ]
  | succ c ih =>
    intro d
    cases d with
    | zero => simp
    | succ d =>
      have hsplit : (2 * (c + 1)).choose (2 * (d + 1)) =
          (2 * c).choose (2 * d) + (2 * c).choose (2 * (d + 1)) +
            2 * (2 * c).choose (2 * d + 1) := by
        rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega,
          show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * c + 1) (2 * d + 1),
          Nat.choose_succ_succ (2 * c) (2 * d),
          Nat.choose_succ_succ (2 * c) (2 * d + 1)]
        simp only [Nat.succ_eq_add_one]
        ring
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.add_mod, ih d, ih (d + 1), ← Nat.add_mod,
        ← Nat.choose_succ_succ c d]

def fibDiag (m : ℕ) : ℕ :=
  ∑ c ∈ range (m + 1), c.choose (m - c)

lemma fibDiag_rec (m : ℕ) : fibDiag (m + 2) = fibDiag (m + 1) + fibDiag m := by
  unfold fibDiag
  rw [sum_range_succ' _ (m + 2)]
  simp only [Nat.sub_zero, Nat.choose_zero_succ, add_zero]
  rw [sum_range_succ _ (m + 1)]
  have htop : (m + 1 + 1).choose (m + 2 - (m + 1 + 1)) = 1 := by simp
  have hpas : ∀ c ∈ range (m + 1),
      (c + 1).choose (m + 2 - (c + 1)) =
      c.choose (m + 1 - c) + c.choose (m - c) := by
    intro c hc
    have hle : c ≤ m := by have := mem_range.mp hc; omega
    rw [show m + 2 - (c + 1) = (m - c) + 1 by omega,
      show m + 1 - c = (m - c) + 1 by omega,
      Nat.choose_succ_succ c (m - c), Nat.succ_eq_add_one]
    omega
  rw [htop, sum_congr rfl hpas, sum_add_distrib]
  have h1 : (∑ x ∈ range (m + 1), x.choose (m + 1 - x)) + 1 =
      ∑ x ∈ range (m + 2), x.choose (m + 1 - x) := by
    rw [sum_range_succ _ (m + 1), Nat.sub_self, Nat.choose_zero_right]
  rw [show m + 1 + 1 = m + 2 by omega]
  omega

lemma fibDiag_mod_two (m : ℕ) :
    fibDiag m % 2 = if (m + 1) % 3 ≠ 0 then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | _ | m
    · decide
    · decide
    · decide
    · have hrec : fibDiag (m + 3) = fibDiag m + 2 * fibDiag (m + 1) := by
        have h1 := fibDiag_rec (m + 1)
        have h2 := fibDiag_rec m
        rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h1
        omega
      rw [hrec, Nat.add_mul_mod_self_left, ih m (by omega),
        show (m + 3 + 1) % 3 = (m + 1) % 3 by omega]

lemma sum_idxB_mod_two {r : ℕ} (hr : 3 ≤ r) :
    4 * ((∑ a ∈ idxB r, (r - 3 - a).choose a) % 2) = f3 r := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hrmod : (t + t) % 2 = 0 := by omega
    have h0 : ∀ a ∈ idxB (t + t), (t + t - 3 - a).choose a % 2 = 0 := by
      intro a ha
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      have hodd_m : Odd (t + t - 2 - a) := (mem_filter.mp ha).2
      obtain ⟨c, hc⟩ := hodd_m
      have h2c : t + t - 3 - a = 2 * c := by omega
      have ha_odd : Odd a := ⟨t - c - 2, by omega⟩
      obtain ⟨d, hd⟩ := ha_odd
      rw [h2c, hd]
      exact even_choose_odd_mod_two c d
    have hsum0 : (∑ a ∈ idxB (t + t), (t + t - 3 - a).choose a) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      rw [sum_congr rfl (fun a ha => h0 a ha), sum_const_zero, Nat.zero_mod]
    rw [hsum0]
    simp [f3, hrmod]
  · have ht1 : 1 ≤ t := by omega
    let m := t - 1
    have hrm : 2 * t + 1 = 2 * m + 3 := by omega
    rw [hrm]
    have hinj : ∀ a1 ∈ idxB (2 * m + 3), ∀ a2 ∈ idxB (2 * m + 3),
        m - a1 / 2 = m - a2 / 2 → a1 = a2 := by
      intro a1 ha1 a2 ha2 he
      have h1 := mem_range.mp (mem_filter.mp ha1).1
      have h2 := mem_range.mp (mem_filter.mp ha2).1
      obtain ⟨u1, hu1⟩ := (mem_filter.mp ha1).2
      obtain ⟨u2, hu2⟩ := (mem_filter.mp ha2).2
      omega
    have hterm_mod : ∀ a ∈ idxB (2 * m + 3),
        (2 * m + 3 - 3 - a).choose a % 2 = (m - a / 2).choose (m - (m - a / 2)) % 2 := by
      intro a ha
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      obtain ⟨u, hu⟩ := (mem_filter.mp ha).2
      have ha_ev : a = 2 * (a / 2) := by omega
      have hle : a / 2 ≤ m := by omega
      rw [show 2 * m + 3 - 3 - a = 2 * (m - a / 2) by omega,
        show m - (m - a / 2) = a / 2 by omega]
      have h := choose_two_mul_mod_two (m - a / 2) (a / 2)
      rwa [← ha_ev] at h
    have hsum_eq : (∑ a ∈ idxB (2 * m + 3), (2 * m + 3 - 3 - a).choose a) % 2 =
        fibDiag m % 2 := by
      rw [Finset.sum_nat_mod, sum_congr rfl hterm_mod, ← Finset.sum_nat_mod]
      rw [← sum_image (f := fun c => c.choose (m - c)) hinj]
      have himg_sub : (idxB (2 * m + 3)).image (fun a => m - a / 2) ⊆ range (m + 1) := by
        intro c hc
        obtain ⟨a, _, rfl⟩ := mem_image.mp hc
        exact mem_range.mpr (by omega)
      have hzero_out : ∀ c ∈ range (m + 1),
          c ∉ (idxB (2 * m + 3)).image (fun a => m - a / 2) → c.choose (m - c) = 0 := by
        intro c hc hnot
        have hc_le : c ≤ m := by have := mem_range.mp hc; omega
        have hlt : 2 * c < m := by
          by_contra hge
          apply hnot
          refine mem_image.mpr ⟨2 * (m - c), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
          exact ⟨c, by omega⟩
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [sum_subset himg_sub hzero_out]
      rfl
    rw [hsum_eq, fibDiag_mod_two]
    unfold f3
    have hodd_mod : (2 * m + 3) % 2 = 1 := by omega
    have hhalf : (2 * m + 3 - 1) / 2 = m + 1 := by omega
    rw [hhalf]
    split_ifs with h1 h2 <;> omega

lemma sum_familyB_mod8 {r k : ℕ} (hr : 3 ≤ r) :
    (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) ≡
    (2 : ℤ) ^ cost r * (f3 r : ℤ)
    [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
  have htermB : ∀ a ∈ idxB r,
      shapeTerm r k (shapeB r a) ≡
      (2 : ℤ) ^ (cost r + 2) * (((r - 3 - a).choose a : ℕ) : ℤ)
      [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have hodd_m : Odd (r - 2 - a) := (mem_filter.mp ha).2
    have ha3 : 2 * a + 3 ≤ r := by omega
    have hcm := three_mul_shapeCoeff_shapeB ha3
    have h4f : 4 * r.factorial = 2 ^ (cost r + 2) * oddFact r := by
      rw [← pow_cost_mul_oddFact r, pow_add]; ring
    rw [h4f, mul_assoc] at hcm
    have hcop : Nat.Coprime (2 ^ (cost r + 2)) 3 :=
      (by decide : Nat.Coprime 2 3).pow_left (cost r + 2)
    have hdvd_c : 2 ^ (cost r + 2) ∣ shapeCoeff r (shapeB r a) := by
      refine hcop.dvd_of_dvd_mul_left ?_
      exact ⟨oddFact r * (r - 3 - a).choose a, hcm⟩
    let p := shapeCoeff r (shapeB r a) / 2 ^ (cost r + 2)
    have hcp : shapeCoeff r (shapeB r a) = 2 ^ (cost r + 2) * p :=
      (Nat.mul_div_cancel' hdvd_c).symm
    have h3p : 3 * p = oddFact r * (r - 3 - a).choose a := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r + 2))
      calc 2 ^ (cost r + 2) * (3 * p) = 3 * (2 ^ (cost r + 2) * p) := by ring
        _ = 3 * shapeCoeff r (shapeB r a) := by rw [← hcp]
        _ = 2 ^ (cost r + 2) * (oddFact r * (r - 3 - a).choose a) := hcm
    have hcard : (shapeB r a).card = r - 2 - a := by
      unfold shapeB
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
      omega
    have hsign : (-1 : ℤ) ^ ((shapeB r a).card - 1) = 1 := by
      rw [hcard]
      obtain ⟨u, hu⟩ := hodd_m
      rw [hu, show 2 * u + 1 - 1 = 2 * u by omega]
      exact Even.neg_one_pow ⟨u, by omega⟩
    have hposB : ∀ x ∈ shapeB r a, 0 < x :=
      (mem_shapes_iff.mp (shapeB_mem_shapes hr ha)).2
    have hw_mod := shapeWeight_mod_two (shapeB r a) hposB
    rw [hcard] at hw_mod
    have hw_odd : Odd (shapeWeight (shapeB r a)) := by
      obtain ⟨u, hu⟩ := hodd_m
      unfold Nat.ModEq at hw_mod
      exact ⟨shapeWeight (shapeB r a) / 2, by omega⟩
    have hwk_odd : Odd ((shapeWeight (shapeB r a)) ^ k) :=
      Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hw_odd).pow_left k)
    have hof_odd := odd_oddFact r
    have hpar : p * (shapeWeight (shapeB r a)) ^ k ≡ (r - 3 - a).choose a [MOD 2] := by
      unfold Nat.ModEq
      obtain ⟨u1, hu1⟩ := hwk_odd
      obtain ⟨u2, hu2⟩ := hof_odd
      have h3p_mod := congrArg (fun x => x % 2) h3p
      rw [hu2] at h3p_mod
      have h3_1 : (3 * p) % 2 = p % 2 := by omega
      have h2u2 : ((2 * u2 + 1) * (r - 3 - a).choose a) % 2 = (r - 3 - a).choose a % 2 := by
        rw [Nat.mul_mod, show (2 * u2 + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]
      rw [h3_1, h2u2] at h3p_mod
      rw [hu1, Nat.mul_mod, h3p_mod, show (2 * u1 + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
    have hpar_z : ((p : ℤ) * (shapeWeight (shapeB r a) : ℤ) ^ k) ≡
        (((r - 3 - a).choose a : ℕ) : ℤ) [ZMOD 2] := by
      simpa [Nat.cast_mul, Nat.cast_pow] using Int.natCast_modEq_iff.mpr hpar
    have hst : shapeTerm r k (shapeB r a) =
        (2 : ℤ) ^ (cost r + 2) * ((p : ℤ) * (shapeWeight (shapeB r a) : ℤ) ^ k) := by
      unfold shapeTerm
      rw [hsign, one_mul, hcp]
      push_cast
      ring
    rw [hst, show (2 : ℤ) ^ (cost r + 3) = (2 : ℤ) ^ (cost r + 2) * 2 by rw [pow_succ]]
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hpar_z
    rw [Int.modEq_iff_dvd]
    exact ⟨w, by rw [← mul_sub, hw]; ring⟩
  have hsum1 : (∑ a ∈ idxB r, shapeTerm r k (shapeB r a)) ≡
      ∑ a ∈ idxB r, (2 : ℤ) ^ (cost r + 2) * (((r - 3 - a).choose a : ℕ) : ℤ)
      [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
    rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rw [← Int.modEq_iff_dvd]
    exact htermB a ha
  refine hsum1.trans ?_
  rw [← mul_sum, ← Nat.cast_sum]
  let S := ∑ a ∈ idxB r, (r - 3 - a).choose a
  have hS_mod : (S : ℤ) ≡ ((S % 2 : ℕ) : ℤ) [ZMOD 2] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq S 2).symm
  have hm : (2 : ℤ) ^ (cost r + 2) * (S : ℤ) ≡
      (2 : ℤ) ^ (cost r + 2) * ((S % 2 : ℕ) : ℤ) [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hS_mod
    rw [Int.modEq_iff_dvd, show (2 : ℤ) ^ (cost r + 3) = (2 : ℤ) ^ (cost r + 2) * 2 by rw [pow_succ]]
    exact ⟨w, by rw [← mul_sub, hw]; ring⟩
  refine hm.trans ?_
  have hf3_eq := sum_idxB_mod_two hr
  change 4 * (S % 2) = f3 r at hf3_eq
  have heq_z : (2 : ℤ) ^ (cost r + 2) * ((S % 2 : ℕ) : ℤ) = (2 : ℤ) ^ cost r * (f3 r : ℤ) := by
    rw [← hf3_eq, pow_add]
    push_cast
    ring
  rw [heq_z]

/-- Exact congruence modulo `2^(cost r + 3)` for `connectingCount (K_r ∨ I_k)` (`r ≥ 3, k ≥ r`). -/
theorem split_mod8_congr {r k : ℕ} (hr : 3 ≤ r) (hk : r ≤ k) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
    (2 : ℤ) ^ cost r *
      ((oddFact r : ℤ) *
        (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) +
        (f3 r : ℤ))
    [ZMOD (2 : ℤ) ^ (cost r + 3)] := by
  refine (connectingCount_mod_AB hr hk).trans ?_
  have h := (sum_familyA_mod8 (r := r) (k := k)).add (sum_familyB_mod8 (k := k) hr)
  simpa only [mul_add] using h

/-! ### Exact linear recurrences and pure period-24 periodicity modulo `8` -/

private def bTerm (n m : ℕ) : ℕ :=
  if n ≤ m then n.choose (m - n) else 0

private lemma bTerm_step (n m : ℕ) :
    bTerm (n + 1) (m + 2) = bTerm n (m + 1) + bTerm n m := by
  unfold bTerm
  by_cases h1 : n + 1 ≤ m + 2
  · by_cases h2 : n ≤ m
    · rw [if_pos h1, if_pos (by omega : n ≤ m + 1), if_pos h2,
        show m + 2 - (n + 1) = (m - n) + 1 by omega,
        show m + 1 - n = (m - n) + 1 by omega,
        Nat.choose_succ_succ n (m - n), Nat.succ_eq_add_one]
      omega
    · have hnm : n = m + 1 := by omega
      subst hnm
      simp
  · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]

private lemma bTerm_step2 (n m : ℕ) :
    bTerm (n + 2) (m + 4) = bTerm n (m + 2) + 2 * bTerm n (m + 1) + bTerm n m := by
  have h1 := bTerm_step (n + 1) (m + 2)
  have h2 := bTerm_step n (m + 1)
  have h3 := bTerm_step n m
  rw [show n + 1 + 1 = n + 2 by omega, show m + 2 + 2 = m + 4 by omega,
    show m + 2 + 1 = m + 3 by omega] at h1
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h2
  omega

private lemma V_eq_sum_bTerm (m N : ℕ) (hN : m ≤ 2 * N) :
    V m = ∑ j ∈ range N, bTerm (2 * j + 1) m := by
  unfold V
  have hinj : ∀ j1 ∈ range N, ∀ j2 ∈ range N, 2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ he; omega
  have hsub : (range (m + 1)).filter Odd ⊆ (range N).image (fun j => 2 * j + 1) := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    obtain ⟨j, rfl⟩ := (mem_filter.mp hn).2
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
  have hzero : ∀ n ∈ (range N).image (fun j => 2 * j + 1),
      n ∉ (range (m + 1)).filter Odd → bTerm n m = 0 := by
    intro n hn hnot
    obtain ⟨j, _, rfl⟩ := mem_image.mp hn
    have hgt : m < 2 * j + 1 := by
      by_contra hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨j, rfl⟩⟩)
    simp [bTerm, show ¬ (2 * j + 1 ≤ m) by omega]
  have hmatch : ∀ n ∈ (range (m + 1)).filter Odd, n.choose (m - n) = bTerm n m := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    simp [bTerm, hn_le]
  rw [sum_congr rfl hmatch, sum_subset hsub hzero, sum_image hinj]

private lemma U_eq_sum_bTerm (m N : ℕ) (hN : m ≤ 2 * N) :
    U m = ∑ j ∈ range N, (2 * j + 1) * bTerm (2 * j + 1) m := by
  unfold U
  have hinj : ∀ j1 ∈ range N, ∀ j2 ∈ range N, 2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ he; omega
  have hsub : (range (m + 1)).filter Odd ⊆ (range N).image (fun j => 2 * j + 1) := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    obtain ⟨j, rfl⟩ := (mem_filter.mp hn).2
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
  have hzero : ∀ n ∈ (range N).image (fun j => 2 * j + 1),
      n ∉ (range (m + 1)).filter Odd → n * bTerm n m = 0 := by
    intro n hn hnot
    obtain ⟨j, _, rfl⟩ := mem_image.mp hn
    have hgt : m < 2 * j + 1 := by
      by_contra hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨j, rfl⟩⟩)
    simp [bTerm, show ¬ (2 * j + 1 ≤ m) by omega]
  have hmatch : ∀ n ∈ (range (m + 1)).filter Odd, n * n.choose (m - n) = n * bTerm n m := by
    intro n hn
    have hn_le : n ≤ m := by have := mem_range.mp (mem_filter.mp hn).1; omega
    simp [bTerm, hn_le]
  rw [sum_congr rfl hmatch, sum_subset hsub hzero, sum_image hinj]

theorem V_rec (r : ℕ) : V (r + 4) = V (r + 2) + 2 * V (r + 1) + V r := by
  rw [V_eq_sum_bTerm (r + 4) (r + 5) (by omega),
    sum_range_succ' _ (r + 4)]
  have hb0 : bTerm 1 (r + 4) = 0 := by
    unfold bTerm
    rw [if_pos (by omega), show r + 4 - 1 = r + 3 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hb0, add_zero]
  have hstep : ∀ j ∈ range (r + 4),
      bTerm (2 * (j + 1) + 1) (r + 4) =
      bTerm (2 * j + 1) (r + 2) + 2 * bTerm (2 * j + 1) (r + 1) + bTerm (2 * j + 1) r := by
    intro j _
    simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using bTerm_step2 (2 * j + 1) r
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← V_eq_sum_bTerm (r + 2) (r + 4) (by omega),
    ← V_eq_sum_bTerm (r + 1) (r + 4) (by omega),
    ← V_eq_sum_bTerm r (r + 4) (by omega)]

theorem U_coupled_rec (r : ℕ) :
    U (r + 4) = U (r + 2) + 2 * U (r + 1) + U r + 2 * V (r + 4) := by
  rw [U_eq_sum_bTerm (r + 4) (r + 5) (by omega),
    sum_range_succ' _ (r + 4)]
  have hb0 : bTerm 1 (r + 4) = 0 := by
    unfold bTerm
    rw [if_pos (by omega), show r + 4 - 1 = r + 3 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [show (2 * 0 + 1) * bTerm (2 * 0 + 1) (r + 4) = 0 by simpa using hb0, add_zero]
  have hstep : ∀ j ∈ range (r + 4),
      (2 * (j + 1) + 1) * bTerm (2 * (j + 1) + 1) (r + 4) =
      ((2 * j + 1) * bTerm (2 * j + 1) (r + 2) +
        2 * ((2 * j + 1) * bTerm (2 * j + 1) (r + 1)) +
        (2 * j + 1) * bTerm (2 * j + 1) r) +
      2 * (bTerm (2 * j + 1) (r + 2) + 2 * bTerm (2 * j + 1) (r + 1) +
        bTerm (2 * j + 1) r) := by
    intro j _
    have hs := bTerm_step2 (2 * j + 1) r
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, hs]
    ring
  rw [sum_congr rfl hstep, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← U_eq_sum_bTerm (r + 2) (r + 4) (by omega),
    ← U_eq_sum_bTerm (r + 1) (r + 4) (by omega),
    ← U_eq_sum_bTerm r (r + 4) (by omega),
    ← V_eq_sum_bTerm (r + 2) (r + 4) (by omega),
    ← V_eq_sum_bTerm (r + 1) (r + 4) (by omega),
    ← V_eq_sum_bTerm r (r + 4) (by omega),
    V_rec r]

theorem U_rec (r : ℕ) :
    (U (r + 8) : ℤ) =
    2 * U (r + 6) + 4 * U (r + 5) + U (r + 4) -
      4 * U (r + 3) - 6 * U (r + 2) - 4 * U (r + 1) - U r := by
  have h4 : (U (r + 8) : ℤ) = U (r + 6) + 2 * U (r + 5) + U (r + 4) + 2 * V (r + 8) := by
    exact_mod_cast U_coupled_rec (r + 4)
  have h2 : (U (r + 6) : ℤ) = U (r + 4) + 2 * U (r + 3) + U (r + 2) + 2 * V (r + 6) := by
    exact_mod_cast U_coupled_rec (r + 2)
  have h1 : (U (r + 5) : ℤ) = U (r + 3) + 2 * U (r + 2) + U (r + 1) + 2 * V (r + 5) := by
    exact_mod_cast U_coupled_rec (r + 1)
  have h0 : (U (r + 4) : ℤ) = U (r + 2) + 2 * U (r + 1) + U r + 2 * V (r + 4) := by
    exact_mod_cast U_coupled_rec r
  have hv : (V (r + 8) : ℤ) = V (r + 6) + 2 * V (r + 5) + V (r + 4) := by
    exact_mod_cast V_rec (r + 4)
  linarith

abbrev UVState := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8

def stepUV : UVState → UVState
  | (v0, v1, v2, v3, u0, u1, u2, u3) =>
    let v4 : Fin 8 := v2 + 2 * v1 + v0
    let u4 : Fin 8 := u2 + 2 * u1 + u0 + 2 * v4
    (v1, v2, v3, v4, u1, u2, u3, u4)

def initUV : UVState := (0, 1, 1, 1, 0, 1, 1, 3)

def stateAt : ℕ → UVState
  | 0 => initUV
  | r + 1 => stepUV (stateAt r)

lemma stateAt_eq_UV (r : ℕ) :
    stateAt r =
      (Fin.ofNat 8 (V r), Fin.ofNat 8 (V (r + 1)), Fin.ofNat 8 (V (r + 2)), Fin.ofNat 8 (V (r + 3)),
       Fin.ofNat 8 (U r), Fin.ofNat 8 (U (r + 1)), Fin.ofNat 8 (U (r + 2)), Fin.ofNat 8 (U (r + 3))) := by
  induction r with
  | zero =>
    have hv0 : V 0 = 0 := by decide
    have hv1 : V 1 = 1 := by decide
    have hv2 : V 2 = 1 := by decide
    have hv3 : V 3 = 1 := by decide
    have hu0 : U 0 = 0 := by decide
    have hu1 : U 1 = 1 := by decide
    have hu2 : U 2 = 1 := by decide
    have hu3 : U 3 = 3 := by decide
    simp only [stateAt, initUV, hv0, hv1, hv2, hv3, hu0, hu1, hu2, hu3]
    rfl
  | succ r ih =>
    simp only [stateAt, ih, stepUV]
    have hof : ∀ a b : ℕ, (Fin.ofNat 8 a : Fin 8) + Fin.ofNat 8 b = Fin.ofNat 8 (a + b) := fun a b => by
      apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    have hof2 : ∀ a : ℕ, (2 : Fin 8) * Fin.ofNat 8 a = Fin.ofNat 8 (2 * a) := fun a => by
      apply Fin.ext; simp [Fin.ofNat, Fin.val_mul, Nat.mul_mod]
    have hv4 : Fin.ofNat 8 (V (r + 4)) =
        Fin.ofNat 8 (V (r + 2)) + 2 * Fin.ofNat 8 (V (r + 1)) + Fin.ofNat 8 (V r) := by
      rw [hof2, hof, hof, V_rec r]
    have hu4 : Fin.ofNat 8 (U (r + 4)) =
        Fin.ofNat 8 (U (r + 2)) + 2 * Fin.ofNat 8 (U (r + 1)) + Fin.ofNat 8 (U r) +
          2 * Fin.ofNat 8 (V (r + 4)) := by
      rw [hof2, hof2, hof, hof, hof, U_coupled_rec r]
    rw [show r + 1 + 1 = r + 2 by omega,
      show r + 1 + 2 = r + 3 by omega,
      show r + 1 + 3 = r + 4 by omega,
      ← hv4, ← hu4]

lemma stateAt_add_24 (r : ℕ) : stateAt (r + 24) = stateAt r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show r + 1 + 24 = (r + 24) + 1 by omega, stateAt, ih]; rfl

lemma stateAt_mod_24 (r : ℕ) : stateAt r = stateAt (r % 24) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hlt : r < 24
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : r = (r - 24) + 24 := by omega
      conv_lhs => rw [heq, stateAt_add_24]
      rw [ih (r - 24) (by omega)]
      congr 1
      omega

theorem V_mod8_period (r : ℕ) : V (r + 24) % 8 = V r % 8 := by
  have h1 := congrArg (fun s : UVState => s.1.val) (stateAt_eq_UV (r + 24))
  have h2 := congrArg (fun s : UVState => s.1.val) (stateAt_eq_UV r)
  rw [stateAt_add_24] at h1
  simpa [Fin.ofNat] using h1.symm.trans h2

theorem U_mod8_period (r : ℕ) : U (r + 24) % 8 = U r % 8 := by
  have h1 := congrArg (fun s : UVState => s.2.2.2.2.1.val) (stateAt_eq_UV (r + 24))
  have h2 := congrArg (fun s : UVState => s.2.2.2.2.1.val) (stateAt_eq_UV r)
  rw [stateAt_add_24] at h1
  simpa [Fin.ofNat] using h1.symm.trans h2

lemma V_mod8_eq (r : ℕ) : V r % 8 = (stateAt (r % 24)).1.val := by
  have h := congrArg (fun s : UVState => s.1.val) (stateAt_eq_UV r)
  rw [stateAt_mod_24] at h
  simpa [Fin.ofNat] using h.symm

lemma U_mod8_eq (r : ℕ) : U r % 8 = (stateAt (r % 24)).2.2.2.2.1.val := by
  have h := congrArg (fun s : UVState => s.2.2.2.2.1.val) (stateAt_eq_UV r)
  rw [stateAt_mod_24] at h
  simpa [Fin.ofNat] using h.symm

theorem oddTerm_mod8_period (r : ℕ) :
    (2 * ((r + 24 : ℕ) : ℤ) * (U (r + 24) : ℤ) - (V (r + 24) : ℤ)) % 8 =
    (2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) % 8 := by
  apply Int.ModEq.eq
  have hu : (U (r + 24) : ℤ) ≡ (U r : ℤ) [ZMOD 8] :=
    Int.natCast_modEq_iff.mpr (U_mod8_period r)
  have hv : (V (r + 24) : ℤ) ≡ (V r : ℤ) [ZMOD 8] :=
    Int.natCast_modEq_iff.mpr (V_mod8_period r)
  have hr2 : 2 * ((r + 24 : ℕ) : ℤ) ≡ 2 * (r : ℤ) [ZMOD 8] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-6, by push_cast; ring⟩
  exact (hr2.mul hu).sub hv

/-! ### Finite period-24 lookup evaluation modulo `8` -/

def f3Mod24 (m : Fin 24) : ℤ :=
  if m.val % 2 = 1 ∧ ((m.val - 1) / 2) % 3 ≠ 0 then 4 else 0

lemma f3_eq_f3Mod24 (r : ℕ) : (f3 r : ℤ) = f3Mod24 ⟨r % 24, Nat.mod_lt r (by decide)⟩ := by
  unfold f3 f3Mod24
  dsimp only
  have hpar : (r % 24) % 2 = r % 2 := by omega
  by_cases hp : r % 2 = 1
  · have hdiv : ((r - 1) / 2) % 3 = ((r % 24 - 1) / 2) % 3 := by omega
    simp [hp, hpar, hdiv]
  · simp [hp, hpar]

def evalMod8 (m : Fin 24) (u : Fin 8) (ev : Bool) : ℤ :=
  let v0 : ℤ := (stateAt m.val).1.val
  let u0 : ℤ := (stateAt m.val).2.2.2.2.1.val
  let mt : ℤ := if ev then u0 else 2 * (m.val : ℤ) * u0 - v0
  ((u.val : ℤ) * mt + f3Mod24 m) % 8

lemma rhs_mod_eight_eq_evalMod8 (r k : ℕ) :
    (((oddFact r : ℤ) *
      (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) +
      (f3 r : ℤ)) % 8) =
    evalMod8 ⟨r % 24, Nat.mod_lt r (by decide)⟩
      ⟨oddFact r % 8, Nat.mod_lt _ (by decide)⟩ (decide (Even k)) := by
  unfold evalMod8
  dsimp only
  apply Int.ModEq.eq
  rw [f3_eq_f3Mod24 r]
  refine Int.ModEq.add_right _ ?_
  have hof : (oddFact r : ℤ) ≡ ((oddFact r % 8 : ℕ) : ℤ) [ZMOD 8] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq (oddFact r) 8).symm
  have hu : (U r : ℤ) ≡ (((stateAt (r % 24)).2.2.2.2.1.val : ℕ) : ℤ) [ZMOD 8] := by
    rw [← U_mod8_eq r]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq (U r) 8).symm
  have hv : (V r : ℤ) ≡ (((stateAt (r % 24)).1.val : ℕ) : ℤ) [ZMOD 8] := by
    rw [← V_mod8_eq r]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq (V r) 8).symm
  have hr2 : 2 * (r : ℤ) ≡ 2 * ((r % 24 : ℕ) : ℤ) [ZMOD 8] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-6 * ((r / 24 : ℕ) : ℤ), ?_⟩
    have hdiv := (Nat.div_add_mod r 24).symm
    omega
  refine hof.mul ?_
  by_cases hev : Even k
  · simp [hev, hu]
  · simp only [hev, ↓reduceIte, decide_false, Bool.false_eq_true]
    exact (hr2.mul hu).sub hv

private lemma evalMod8_odd_of_mod6 :
    ∀ (m : Fin 24) (u : Fin 8) (ev : Bool),
      u.val % 2 = 1 →
      (m.val % 6 = 1 ∨ m.val % 6 = 2 ∨ m.val % 6 = 3 ∨ m.val % 6 = 4) →
      evalMod8 m u ev % 2 = 1 := by
  decide

private lemma evalMod8_ne_zero_mod24 :
    ∀ (m : Fin 24) (u : Fin 8) (ev : Bool),
      u.val % 2 = 1 →
      ((m.val ≠ 0 ∧ m.val ≠ 11 ∧ m.val ≠ 12) ∨
        ((m.val = 11 ∨ m.val = 12) ∧ ev = false)) →
      evalMod8 m u ev ≠ 0 := by
  decide

/-! ### Exact counts for `K_5 ∨ I_k` and `K_6 ∨ I_k` -/

lemma k5_count (k : ℕ) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin 5)) k) : ℤ) =
    24 * 5 ^ k - 120 * 6 ^ k + 120 * 7 ^ k + 160 * 9 ^ k -
      160 * 10 ^ k - 320 * 16 ^ k + 1024 * 31 ^ k := by
  rw [connectingCount_eq_sum_shapes (by decide : 1 ≤ 5)]
  let s1 : Multiset ℕ := {5}
  let s2 : Multiset ℕ := {4, 1}
  let s3 : Multiset ℕ := {3, 2}
  let s4 : Multiset ℕ := {3, 1, 1}
  let s5 : Multiset ℕ := {2, 2, 1}
  let s6 : Multiset ℕ := {2, 1, 1, 1}
  let s7 : Multiset ℕ := {1, 1, 1, 1, 1}
  let allS : Finset (Multiset ℕ) := {s1, s2, s3, s4, s5, s6, s7}
  have hsub : shapes 5 ⊆ allS := by
    intro lam hlam
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hle5 : ∀ x ∈ lam, x ≤ 5 := fun x hx =>
      (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
    let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3
    let c4 := lam.count 4; let c5 := lam.count 5
    have hrep : lam =
        Multiset.replicate c5 5 + Multiset.replicate c4 4 + Multiset.replicate c3 3 +
          Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : x = 1; · subst h1; simp [c1]
      by_cases h2 : x = 2; · subst h2; simp [c2]
      by_cases h3 : x = 3; · subst h3; simp [c3]
      by_cases h4 : x = 4; · subst h4; simp [c4]
      by_cases h5 : x = 5; · subst h5; simp [c5]
      simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, ↓reduceIte, add_zero]
      by_contra hne
      have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
      have := hpos x hx; have := hle5 x hx; omega
    have hcs : 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2 + c1 = 5 := by
      have hs := congrArg Multiset.sum hrep
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hfinish : lam = s1 ∨ lam = s2 ∨ lam = s3 ∨ lam = s4 ∨ lam = s5 ∨ lam = s6 ∨ lam = s7 := by
      have hc5 : c5 = 0 ∨ c5 = 1 := by omega
      rcases hc5 with h5 | h5
      · have hc4 : c4 = 0 ∨ c4 = 1 := by omega
        rcases hc4 with h4 | h4
        · have hc3 : c3 = 0 ∨ c3 = 1 := by omega
          rcases hc3 with h3 | h3
          · have hc2 : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by omega
            rcases hc2 with h2 | h2 | h2
            · have h1 : c1 = 5 := by omega
              right; right; right; right; right; right
              rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 3 := by omega
              right; right; right; right; right; left
              rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 1 := by omega
              right; right; right; right; left
              rw [hrep, h5, h4, h3, h2, h1]; rfl
          · have hc2 : c2 = 0 ∨ c2 = 1 := by omega
            rcases hc2 with h2 | h2
            · have h1 : c1 = 2 := by omega
              right; right; right; left
              rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 0 := by omega
              right; right; left
              rw [hrep, h5, h4, h3, h2, h1]; rfl
        · have h3 : c3 = 0 := by omega
          have h2 : c2 = 0 := by omega
          have h1 : c1 = 1 := by omega
          right; left
          rw [hrep, h5, h4, h3, h2, h1]; rfl
      · have h4 : c4 = 0 := by omega
        have h3 : c3 = 0 := by omega
        have h2 : c2 = 0 := by omega
        have h1 : c1 = 0 := by omega
        left
        rw [hrep, h5, h4, h3, h2, h1]; rfl
    simp only [allS, mem_insert, mem_singleton]
    exact hfinish
  have hall_sub : allS ⊆ shapes 5 := by
    intro lam hlam
    simp only [allS, mem_insert, mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_shapes_iff.mpr ⟨by simp [s1, s2, s3, s4, s5, s6, s7], by simp [s1, s2, s3, s4, s5, s6, s7]⟩
  have heq : shapes 5 = allS := Subset.antisymm hsub hall_sub
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 5) (hp : ∀ x ∈ lam, 0 < x) (d : ℕ)
      (hd_eq : shapeDenom lam = d) : shapeCount 5 lam = 120 / d := by
    have hm := shapeCount_mul_denom lam hs hp
    rw [hd_eq] at hm
    have hd : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 5 hm.symm
    rw [show (5 : ℕ).factorial = 120 by decide] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have hsd1 : shapeDenom s1 = 120 := by unfold shapeDenom s1; simp [Nat.factorial]
  have hsd2 : shapeDenom s2 = 24 := by unfold shapeDenom s2; simp [Nat.factorial]
  have hsd3 : shapeDenom s3 = 12 := by unfold shapeDenom s3; simp [Nat.factorial]
  have hsd4 : shapeDenom s4 = 12 := by unfold shapeDenom s4; simp [Nat.factorial]
  have hsd5 : shapeDenom s5 = 8 := by unfold shapeDenom s5; simp [Nat.factorial]
  have hsd6 : shapeDenom s6 = 12 := by unfold shapeDenom s6; simp [Nat.factorial]
  have hsd7 : shapeDenom s7 = 120 := by unfold shapeDenom s7; simp [Nat.factorial]
  have hc1 : shapeCount 5 s1 = 1 := hsc s1 (by simp [s1]) (by simp [s1]) 120 hsd1
  have hc2 : shapeCount 5 s2 = 5 := hsc s2 (by simp [s2]) (by simp [s2]) 24 hsd2
  have hc3 : shapeCount 5 s3 = 10 := hsc s3 (by simp [s3]) (by simp [s3]) 12 hsd3
  have hc4 : shapeCount 5 s4 = 10 := hsc s4 (by simp [s4]) (by simp [s4]) 12 hsd4
  have hc5 : shapeCount 5 s5 = 15 := hsc s5 (by simp [s5]) (by simp [s5]) 8 hsd5
  have hc6 : shapeCount 5 s6 = 10 := hsc s6 (by simp [s6]) (by simp [s6]) 12 hsd6
  have hc7 : shapeCount 5 s7 = 1 := hsc s7 (by simp [s7]) (by simp [s7]) 120 hsd7
  rw [heq]
  dsimp only [allS]
  have hmne : ∀ a b : Multiset ℕ,
      (a.card, a.count 1, a.count 2, a.count 3) ≠ (b.card, b.count 1, b.count 2, b.count 3) → a ≠ b :=
    fun a b h he => h (by rw [he])
  rw [sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h <;> exact hmne _ _ (by simp [s1, s2, s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h <;> exact hmne _ _ (by simp [s2, s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h <;> exact hmne _ _ (by simp [s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> exact hmne _ _ (by simp [s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_singleton] at h; exact hmne _ _ (by simp [s6, s7]) h),
    sum_singleton]
  unfold shapeTerm shapeCoeff shapeWeight
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [s1, s2, s3, s4, s5, s6, s7, Nat.factorial]
  ring

lemma k6_count (k : ℕ) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin 6)) k) : ℤ) =
    -120 * 6 ^ k + 720 * 7 ^ k - 1080 * 8 ^ k + 240 * 9 ^ k -
      960 * 10 ^ k + 1920 * 11 ^ k - 640 * 14 ^ k + 1920 * 17 ^ k -
      1920 * 18 ^ k - 6144 * 32 ^ k + 32768 * 63 ^ k := by
  rw [connectingCount_eq_sum_shapes (by decide : 1 ≤ 6)]
  let s1 : Multiset ℕ := {6}
  let s2 : Multiset ℕ := {5, 1}
  let s3 : Multiset ℕ := {4, 2}
  let s4 : Multiset ℕ := {3, 3}
  let s5 : Multiset ℕ := {4, 1, 1}
  let s6 : Multiset ℕ := {3, 2, 1}
  let s7 : Multiset ℕ := {2, 2, 2}
  let s8 : Multiset ℕ := {3, 1, 1, 1}
  let s9 : Multiset ℕ := {2, 2, 1, 1}
  let s10 : Multiset ℕ := {2, 1, 1, 1, 1}
  let s11 : Multiset ℕ := {1, 1, 1, 1, 1, 1}
  let allS : Finset (Multiset ℕ) := {s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11}
  have hsub : shapes 6 ⊆ allS := by
    intro lam hlam
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hle6 : ∀ x ∈ lam, x ≤ 6 := fun x hx =>
      (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
    let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3
    let c4 := lam.count 4; let c5 := lam.count 5; let c6 := lam.count 6
    have hrep : lam =
        Multiset.replicate c6 6 + Multiset.replicate c5 5 + Multiset.replicate c4 4 +
          Multiset.replicate c3 3 + Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : x = 1; · subst h1; simp [c1]
      by_cases h2 : x = 2; · subst h2; simp [c2]
      by_cases h3 : x = 3; · subst h3; simp [c3]
      by_cases h4 : x = 4; · subst h4; simp [c4]
      by_cases h5 : x = 5; · subst h5; simp [c5]
      by_cases h6 : x = 6; · subst h6; simp [c6]
      simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
        ↓reduceIte, add_zero]
      by_contra hne
      have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
      have := hpos x hx; have := hle6 x hx; omega
    have hcs : 6 * c6 + 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2 + c1 = 6 := by
      have hs := congrArg Multiset.sum hrep
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hfinish : lam = s1 ∨ lam = s2 ∨ lam = s3 ∨ lam = s4 ∨ lam = s5 ∨
        lam = s6 ∨ lam = s7 ∨ lam = s8 ∨ lam = s9 ∨ lam = s10 ∨ lam = s11 := by
      rcases (show c6 = 0 ∨ c6 = 1 by omega) with h6 | h6
      · rcases (show c5 = 0 ∨ c5 = 1 by omega) with h5 | h5
        · rcases (show c4 = 0 ∨ c4 = 1 by omega) with h4 | h4
          · rcases (show c3 = 0 ∨ c3 = 1 ∨ c3 = 2 by omega) with h3 | h3 | h3
            · rcases (show c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 by omega) with h2 | h2 | h2 | h2
              · have h1 : c1 = 6 := by omega
                right; right; right; right; right; right; right; right; right; right
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 4 := by omega
                right; right; right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 2 := by omega
                right; right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 0 := by omega
                right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
              · have h1 : c1 = 3 := by omega
                right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 1 := by omega
                right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · have h2 : c2 = 0 := by omega
              have h1 : c1 = 0 := by omega
              right; right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
          · have h3 : c3 = 0 := by omega
            rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
            · have h1 : c1 = 2 := by omega
              right; right; right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 0 := by omega
              right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
        · have h4 : c4 = 0 := by omega
          have h3 : c3 = 0 := by omega
          have h2 : c2 = 0 := by omega
          have h1 : c1 = 1 := by omega
          right; left
          rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
      · have h5 : c5 = 0 := by omega
        have h4 : c4 = 0 := by omega
        have h3 : c3 = 0 := by omega
        have h2 : c2 = 0 := by omega
        have h1 : c1 = 0 := by omega
        left
        rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
    simp only [allS, mem_insert, mem_singleton]
    exact hfinish
  have hall_sub : allS ⊆ shapes 6 := by
    intro lam hlam
    simp only [allS, mem_insert, mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_shapes_iff.mpr ⟨by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11],
        by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]⟩
  have heq : shapes 6 = allS := Subset.antisymm hsub hall_sub
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 6) (hp : ∀ x ∈ lam, 0 < x) (d : ℕ)
      (hd_eq : shapeDenom lam = d) : shapeCount 6 lam = 720 / d := by
    have hm := shapeCount_mul_denom lam hs hp
    rw [hd_eq] at hm
    have hd : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 6 hm.symm
    rw [show (6 : ℕ).factorial = 720 by decide] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have hsd1 : shapeDenom s1 = 720 := by unfold shapeDenom s1; simp [Nat.factorial]
  have hsd2 : shapeDenom s2 = 120 := by unfold shapeDenom s2; simp [Nat.factorial]
  have hsd3 : shapeDenom s3 = 48 := by unfold shapeDenom s3; simp [Nat.factorial]
  have hsd4 : shapeDenom s4 = 72 := by unfold shapeDenom s4; simp [Nat.factorial]
  have hsd5 : shapeDenom s5 = 48 := by unfold shapeDenom s5; simp [Nat.factorial]
  have hsd6 : shapeDenom s6 = 12 := by unfold shapeDenom s6; simp [Nat.factorial]
  have hsd7 : shapeDenom s7 = 48 := by unfold shapeDenom s7; simp [Nat.factorial]
  have hsd8 : shapeDenom s8 = 36 := by unfold shapeDenom s8; simp [Nat.factorial]
  have hsd9 : shapeDenom s9 = 16 := by unfold shapeDenom s9; simp [Nat.factorial]
  have hsd10 : shapeDenom s10 = 48 := by unfold shapeDenom s10; simp [Nat.factorial]
  have hsd11 : shapeDenom s11 = 720 := by unfold shapeDenom s11; simp [Nat.factorial]
  have hc1 : shapeCount 6 s1 = 1 := hsc s1 (by simp [s1]) (by simp [s1]) 720 hsd1
  have hc2 : shapeCount 6 s2 = 6 := hsc s2 (by simp [s2]) (by simp [s2]) 120 hsd2
  have hc3 : shapeCount 6 s3 = 15 := hsc s3 (by simp [s3]) (by simp [s3]) 48 hsd3
  have hc4 : shapeCount 6 s4 = 10 := hsc s4 (by simp [s4]) (by simp [s4]) 72 hsd4
  have hc5 : shapeCount 6 s5 = 15 := hsc s5 (by simp [s5]) (by simp [s5]) 48 hsd5
  have hc6 : shapeCount 6 s6 = 60 := hsc s6 (by simp [s6]) (by simp [s6]) 12 hsd6
  have hc7 : shapeCount 6 s7 = 15 := hsc s7 (by simp [s7]) (by simp [s7]) 48 hsd7
  have hc8 : shapeCount 6 s8 = 20 := hsc s8 (by simp [s8]) (by simp [s8]) 36 hsd8
  have hc9 : shapeCount 6 s9 = 45 := hsc s9 (by simp [s9]) (by simp [s9]) 16 hsd9
  have hc10 : shapeCount 6 s10 = 15 := hsc s10 (by simp [s10]) (by simp [s10]) 48 hsd10
  have hc11 : shapeCount 6 s11 = 1 := hsc s11 (by simp [s11]) (by simp [s11]) 720 hsd11
  rw [heq]
  dsimp only [allS]
  have hmne : ∀ a b : Multiset ℕ,
      (a.card, a.count 1, a.count 2, a.count 3, a.count 4) ≠
        (b.card, b.count 1, b.count 2, b.count 3, b.count 4) → a ≠ b :=
    fun a b h he => h (by rw [he])
  rw [sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h <;> exact hmne _ _ (by simp [s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h <;> exact hmne _ _ (by simp [s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h <;> exact hmne _ _ (by simp [s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> exact hmne _ _ (by simp [s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_singleton] at h; exact hmne _ _ (by simp [s10, s11]) h),
    sum_singleton]
  unfold shapeTerm shapeCoeff shapeWeight
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]
  norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, Nat.factorial]
  ring

/-! ### Main 2-adic valuation and non-half-connectedness theorems -/

/-- For `r ≥ 3` with `r % 6 ∈ {1, 2, 3, 4}` and `k ≥ r`, `v_2(C(K_r ∨ I_k)) = cost r`. -/
theorem split_mod6_v2 {r k : ℕ} (hr : 3 ≤ r) (hr6 : r % 6 ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hk : r ≤ k) :
    2 ^ cost r ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) ∧
    ¬ 2 ^ (cost r + 1) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  have hcongr := split_mod8_congr hr hk
  let z : ℤ := (oddFact r : ℤ) *
    (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) + (f3 r : ℤ)
  change (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
    (2 : ℤ) ^ cost r * z [ZMOD (2 : ℤ) ^ (cost r + 3)] at hcongr
  have hmod1 : (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
      (2 : ℤ) ^ cost r * z [ZMOD (2 : ℤ) ^ (cost r + 1)] :=
    hcongr.of_dvd (pow_dvd_pow (2 : ℤ) (by omega))
  have hz8 := rhs_mod_eight_eq_evalMod8 r k
  change z % 8 = _ at hz8
  have hu_odd : (⟨oddFact r % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val % 2 = 1 := by
    obtain ⟨w, hw⟩ := odd_oddFact r; dsimp only; omega
  have hm6 : (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val % 6 = 1 ∨
      (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val % 6 = 2 ∨
      (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val % 6 = 3 ∨
      (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val % 6 = 4 := by
    simp only [mem_insert, mem_singleton] at hr6
    dsimp only
    omega
  have heval_odd := evalMod8_odd_of_mod6 ⟨r % 24, Nat.mod_lt r (by decide)⟩
    ⟨oddFact r % 8, Nat.mod_lt _ (by decide)⟩ (decide (Even k)) hu_odd hm6
  have hz_odd : z % 2 = 1 := by
    rw [← hz8] at heval_odd
    omega
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod1.symm
  constructor
  · have hd_z : (2 : ℤ) ^ cost r ∣ (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
      refine ⟨z + 2 * q, ?_⟩
      have hp : (2 : ℤ) ^ (cost r + 1) = (2 : ℤ) ^ cost r * 2 := pow_succ _ _
      rw [hp] at hq
      linarith
    exact_mod_cast hd_z
  · intro hd
    have hd_z : (2 : ℤ) ^ (cost r + 1) ∣
        (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
      exact_mod_cast hd
    have hd_mul : (2 : ℤ) ^ (cost r + 1) ∣ (2 : ℤ) ^ cost r * z := by
      have hsub := Int.modEq_iff_dvd.mp hmod1
      have hadd := dvd_add hsub hd_z
      simpa using hadd
    rw [pow_succ] at hd_mul
    have h2z : (2 : ℤ) ∣ z :=
      (mul_dvd_mul_iff_left (pow_ne_zero (cost r) (by decide : (2 : ℤ) ≠ 0))).mp hd_mul
    obtain ⟨w, hw⟩ := h2z
    omega

private lemma not_dvd_pow_cost_add_three {r k : ℕ} (hr : 3 ≤ r) (hk : r ≤ k)
    (hcond : (r % 24 ≠ 0 ∧ r % 24 ≠ 11 ∧ r % 24 ≠ 12) ∨
      ((r % 24 = 11 ∨ r % 24 = 12) ∧ Odd k)) :
    ¬ 2 ^ (cost r + 3) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  intro hd
  have hd_z : (2 : ℤ) ^ (cost r + 3) ∣
      (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
    exact_mod_cast hd
  have hcongr := split_mod8_congr hr hk
  let z : ℤ := (oddFact r : ℤ) *
    (if Even k then (U r : ℤ) else 2 * (r : ℤ) * (U r : ℤ) - (V r : ℤ)) + (f3 r : ℤ)
  change (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) ≡
    (2 : ℤ) ^ cost r * z [ZMOD (2 : ℤ) ^ (cost r + 3)] at hcongr
  have hd_mul : (2 : ℤ) ^ (cost r + 3) ∣ (2 : ℤ) ^ cost r * z := by
    have hsub := Int.modEq_iff_dvd.mp hcongr
    have hadd := dvd_add hsub hd_z
    simpa using hadd
  rw [show (2 : ℤ) ^ (cost r + 3) = (2 : ℤ) ^ cost r * 8 by rw [pow_add]; norm_num] at hd_mul
  have h8z : (8 : ℤ) ∣ z :=
    (mul_dvd_mul_iff_left (pow_ne_zero (cost r) (by decide : (2 : ℤ) ≠ 0))).mp hd_mul
  have hz0 : z % 8 = 0 := Int.emod_eq_zero_of_dvd h8z
  have hz8 := rhs_mod_eight_eq_evalMod8 r k
  change z % 8 = _ at hz8
  rw [hz0] at hz8
  have hu_odd : (⟨oddFact r % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val % 2 = 1 := by
    obtain ⟨w, hw⟩ := odd_oddFact r; dsimp only; omega
  have hfin_cond :
      ((⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val ≠ 0 ∧
        (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val ≠ 11 ∧
        (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val ≠ 12) ∨
      (((⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val = 11 ∨
        (⟨r % 24, Nat.mod_lt r (by decide)⟩ : Fin 24).val = 12) ∧
        decide (Even k) = false) := by
    dsimp only
    rcases hcond with h1 | ⟨h2, ho⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h2, decide_eq_false ?_⟩
      rintro ⟨u, hu⟩; obtain ⟨w, hw⟩ := ho; omega
  exact evalMod8_ne_zero_mod24 ⟨r % 24, Nat.mod_lt r (by decide)⟩
    ⟨oddFact r % 8, Nat.mod_lt _ (by decide)⟩ (decide (Even k)) hu_odd hfin_cond hz8.symm

private lemma not_half_of_not_dvd_cost_add_three {r k : ℕ} (hr : 4 ≤ r) (hk : r ≤ k)
    (hndvd : ¬ 2 ^ (cost r + 3) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k)) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  intro hc
  have hm : cost r + 4 ≤ (joinInd (⊤ : SimpleGraph (Fin r)) k).edgeSet.ncard := by
    rw [joinInd_edge_card, top_edge_card]
    have hbs := bitSum_pos (show 0 < r by omega)
    have hrc := cost_add_bitSum r
    have hkr : r + 4 ≤ k * r := by nlinarith
    omega
  have h2 : 2 ^ (cost r + 4) ∣
      2 * connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
    rw [hc]; exact Nat.pow_dvd_pow 2 hm
  rw [show cost r + 4 = (cost r + 3) + 1 by omega, pow_succ' 2 (cost r + 3),
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
  exact hndvd h2

private lemma k5_small_not_half {k : ℕ} (hk : k < 5) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin 5)) k) := by
  intro hc
  have hzc : (2 : ℤ) * (connectingCount (joinInd (⊤ : SimpleGraph (Fin 5)) k) : ℤ) =
      (2 : ℤ) ^ (10 + 5 * k) := by
    have he : (joinInd (⊤ : SimpleGraph (Fin 5)) k).edgeSet.ncard = 10 + 5 * k := by
      rw [joinInd_edge_card, top_edge_card]; omega
    unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
  rw [k5_count k] at hzc
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> norm_num at hzc

private lemma k6_small_not_half {k : ℕ} (hk : k < 6) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin 6)) k) := by
  intro hc
  have hzc : (2 : ℤ) * (connectingCount (joinInd (⊤ : SimpleGraph (Fin 6)) k) : ℤ) =
      (2 : ℤ) ^ (15 + 6 * k) := by
    have he : (joinInd (⊤ : SimpleGraph (Fin 6)) k).edgeSet.ncard = 15 + 6 * k := by
      rw [joinInd_edge_card, top_edge_card]; omega
    unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
  rw [k6_count k] at hzc
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hzc

/-- For every `r ≥ 4` with `r % 24 ∉ {0, 11, 12}` (20/24 residue classes) and every `k : ℕ`,
the complete split graph `K_r ∨ I_k` is not half-connected. -/
theorem split_mod24_not_half {r k : ℕ} (hr : 4 ≤ r)
    (hmod : r % 24 ≠ 0 ∧ r % 24 ≠ 11 ∧ r % 24 ≠ 12) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  by_cases hk : r ≤ k
  · exact not_half_of_not_dvd_cost_add_three hr hk
      (not_dvd_pow_cost_add_three (by omega) hk (Or.inl hmod))
  · by_cases hr7 : 7 ≤ r
    · exact split_conn_gt_half hr7 (by omega)
    · have hr456 : r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr456 with rfl | rfl | rfl
      · exact split_pow2_not_half (s := 2) (by decide)
      · exact k5_small_not_half (by omega)
      · exact k6_small_not_half (by omega)

/-- For every `r ≥ 4` with `r % 24 ∈ {11, 12}` and every odd `k : ℕ`,
the complete split graph `K_r ∨ I_k` is not half-connected. -/
theorem split_mod24_odd_k_not_half {r k : ℕ} (hr : 4 ≤ r)
    (hmod : r % 24 = 11 ∨ r % 24 = 12) (hodd : Odd k) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  by_cases hk : r ≤ k
  · exact not_half_of_not_dvd_cost_add_three hr hk
      (not_dvd_pow_cost_add_three (by omega) hk (Or.inr ⟨hmod, hodd⟩))
  · have hr7 : 7 ≤ r := by omega
    exact split_conn_gt_half hr7 (by omega)

#print axioms split_mod8_congr
#print axioms V_rec
#print axioms U_rec
#print axioms V_mod8_period
#print axioms U_mod8_period
#print axioms oddTerm_mod8_period
#print axioms k5_count
#print axioms k6_count
#print axioms split_mod6_v2
#print axioms split_mod24_not_half
#print axioms split_mod24_odd_k_not_half
end OMA.S_half_connected_spanning_subgraphs.SplitMod24
