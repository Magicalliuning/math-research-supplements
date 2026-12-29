import LengthVariation

/-!
# Universal modular exponential sparsity and residue surjectivity from `FullGrowth`
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves that avoiding ANY single residue class `r (mod m)` (`m ≥ 1, r < m`)
eventually on OEIS A301743 forces adaptive guarded-block exclusion past the seed
width, giving an explicit exponential upper bound on decimal level counts and
ruling out `FullGrowth (Set.range a)`:

1. **Adaptive forbidden-block counting (`card_allowed_blocks_le`)**:
   If for every prefix value `u` at least one `B`-digit block `forb u < 10^B` is
   forbidden at each of `q` consecutive `B`-digit block positions below `U`, then
   at most `U * (10^B - 1)^q` integers satisfy the constraint.
2. **Guarded-cut block exclusion (`avoid_mod_forbids_block`)**:
   If `∀ i ≥ N, a i % m ≠ r` (`m ≥ 1, r < m`), let `t = (D m).length`, `B = t + 1`,
   `S = max 12 N`, `L = sup_{j < S} |D (a j)|`. For every `i ≥ S` and every `s` with
   `s + B + L < (D (a i)).length`, setting `u = a i / 10^(s + B)` and
   `c = (r + m - (10^t * u) % m) % m < m < 10^t`, the `B`-digit block
   `(a i / 10^s) % 10^B` CANNOT equal `10 * c + 1` (since the trailing `1 ≠ 0`
   guards a cut `a l = 10^t * u + c ≡ r (mod m)` with `l ≥ S ≥ N`).
3. **Universal exponential sparsity (`greedy_avoid_mod_levels_le`)**:
   Under `∀ i ≥ N, a i % m ≠ r`, for every `n`:
   `(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L + 2 * B) * (10^B - 1)^(n / B)`.
4. **Universal failure of `FullGrowth` (`not_fullGrowth_of_block_avoid`,
   `greedy_avoid_mod_not_fullGrowth`)**:
   Avoiding ANY residue `r (mod m)` eventually unconditionally rules out
   `FullGrowth (Set.range a)`.
5. **Contrapositive residue & power-of-10 surjectivity (`fullGrowth_hits_every_residue`,
   `fullGrowth_hits_every_pow_ten`, `fullGrowth_unbounded_v10_and_zeroRun`)**:
   `FullGrowth (Set.range a)` unconditionally forces OEIS A301743 to hit EVERY
   residue class `r (mod m)` infinitely often (for all `m ≥ 1, r < m`), and in
   particular forces `10^k ∣ a i` infinitely often for all `k` (unbounded `v10`
   and unbounded `maxZeroRun`).
-/

namespace Sum301.ResidueSparsity
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.LengthVariation Sum301.Transport
open scoped Classical

/-- Adaptive block-avoidance finset: integers `< U * 10^(B * q)` whose `j`-th
`B`-digit block from the right (`0 ≤ j < q`) never equals `forb (prefix above block j)`. -/
def allowedBlocks (U B : ℕ) (forb : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.range (U * 10 ^ (B * q))).filter
    (fun x => ∀ j < q, (x / 10 ^ (B * j)) % 10 ^ B ≠ forb (x / 10 ^ (B * (j + 1))))

/-- Adaptive forbidden-block counting bound: `(allowedBlocks U B forb q).card ≤ U * (10^B - 1)^q`. -/
theorem card_allowed_blocks_le (U B : ℕ) (forb : ℕ → ℕ)
    (hforb : ∀ u, forb u < 10 ^ B) (q : ℕ) :
    (allowedBlocks U B forb q).card ≤ U * (10 ^ B - 1) ^ q := by
  induction q with
  | zero =>
    unfold allowedBlocks
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ q ih =>
    have hsub : allowedBlocks U B forb (q + 1) ⊆
        (allowedBlocks U B forb q).biUnion (fun u =>
          ((Finset.range (10 ^ B)).erase (forb u)).image (fun blk => u * 10 ^ B + blk)) := by
      intro x hx
      obtain ⟨hx_rng, hx_ok⟩ := Finset.mem_filter.mp hx
      have hx_lt : x < U * 10 ^ (B * (q + 1)) := Finset.mem_range.mp hx_rng
      have hpow_split : 10 ^ (B * (q + 1)) = 10 ^ (B * q) * 10 ^ B := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
      have hq_lt : x / 10 ^ B < U * 10 ^ (B * q) := by
        rw [hpow_split, ← Nat.mul_assoc] at hx_lt
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx_lt
      have hu_mem : x / 10 ^ B ∈ allowedBlocks U B forb q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, fun j hj => ?_⟩
        have hdiv1 : (x / 10 ^ B) / 10 ^ (B * j) = x / 10 ^ (B * (j + 1)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show B + B * j = B * (j + 1) by ring]
        have hdiv2 : (x / 10 ^ B) / 10 ^ (B * (j + 1)) = x / 10 ^ (B * (j + 2)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show B + B * (j + 1) = B * (j + 2) by ring]
        rw [hdiv1, hdiv2]
        exact hx_ok (j + 1) (by omega)
      have hblk_ne : x % 10 ^ B ≠ forb (x / 10 ^ B) := by
        have h0 := hx_ok 0 (by omega)
        simpa only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.zero_add, Nat.mul_one] using h0
      refine Finset.mem_biUnion.mpr ⟨x / 10 ^ B, hu_mem, Finset.mem_image.mpr
        ⟨x % 10 ^ B, Finset.mem_erase.mpr ⟨hblk_ne, Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩⟩
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hcard.trans ?_
    calc
      ∑ u ∈ allowedBlocks U B forb q,
          (((Finset.range (10 ^ B)).erase (forb u)).image (fun blk => u * 10 ^ B + blk)).card
          ≤ ∑ u ∈ allowedBlocks U B forb q, (10 ^ B - 1) := by
            apply Finset.sum_le_sum
            intro u _
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hforb u)), Finset.card_range]
      _ = (allowedBlocks U B forb q).card * (10 ^ B - 1) := by simp
      _ ≤ (U * (10 ^ B - 1) ^ q) * (10 ^ B - 1) := Nat.mul_le_mul_right _ ih
      _ = U * (10 ^ B - 1) ^ (q + 1) := by rw [pow_succ, Nat.mul_assoc]

private theorem digits_div_pow_split {z s : ℕ} (hs : s < (D z).length)
    (_hd : (z / 10 ^ s) % 10 ≠ 0) (_hq_pos : 0 < z / 10 ^ (s + 1)) :
    ∃ tail, D z = D (z / 10 ^ (s + 1)) ++ ((z / 10 ^ s) % 10) :: tail := by
  have hlow : z % 10 ^ s < 10 ^ s := Nat.mod_lt z (by positivity)
  have hlow_len : (Nat.digits 10 (z % 10 ^ s)).length ≤ s :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hlow
  have hhi_pos : 0 < z / 10 ^ s := by
    have h1 : 10 ^ s ≤ z := by
      have := (Nat.lt_digits_length_iff (by decide : 1 < 10) z).mp (by simpa [D] using hs)
      exact this
    exact Nat.div_pos h1 (by positivity)
  have hsplit := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := s - (Nat.digits 10 (z % 10 ^ s)).length) (n := z % 10 ^ s) (m := z / 10 ^ s)
    (by decide : 1 < 10) hhi_pos
  rw [Nat.add_sub_of_le hlow_len, Nat.mod_add_div] at hsplit
  have hhi_def : Nat.digits 10 (z / 10 ^ s) =
      (z / 10 ^ s) % 10 :: Nat.digits 10 (z / 10 ^ (s + 1)) := by
    have h1 := Nat.digits_def' (by decide : 1 < 10) hhi_pos
    have hdiv : (z / 10 ^ s) / 10 = z / 10 ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rwa [hdiv] at h1
  refine ⟨List.replicate (s - (Nat.digits 10 (z % 10 ^ s)).length) 0 ++ (Nat.digits 10 (z % 10 ^ s)).reverse, ?_⟩
  unfold D
  rw [← hsplit, hhi_def, List.reverse_append, List.reverse_append, List.reverse_cons,
    List.reverse_replicate]
  simp [List.append_assoc]

/-- **Guarded-cut adaptive block exclusion**:
if `∀ i ≥ N, a i % m ≠ r` (`m ≥ 1, r < m`), then setting `t = (D m).length`, `B = t + 1`,
`S = max 12 N`, `L = sup_{j < S} |D (a j)|`, for every `i ≥ S` and every `s` with
`s + B + L < (D (a i)).length`, the `B`-digit block `(a i / 10^s) % 10^B` can never equal
`10 * ((r + m - (10^t * (a i / 10^(s + B))) % m) % m) + 1`. -/
theorem avoid_mod_forbids_block {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m r N : ℕ} (hm : 1 ≤ m) (hr : r < m) (havoid : ∀ i ≥ N, a i % m ≠ r) :
    let t := (D m).length
    let B := t + 1
    let S := max 12 N
    let L := (Finset.range S).sup (fun j => (D (a j)).length)
    let forb := fun u : ℕ => 10 * ((r + m - (10 ^ t * u) % m) % m) + 1
    (∀ u, forb u < 10 ^ B) ∧
    ∀ i ≥ S, ∀ s, s + B + L < (D (a i)).length →
      (a i / 10 ^ s) % 10 ^ B ≠ forb (a i / 10 ^ (s + B)) := by
  intro t B S L forb
  have hm_lt : m < 10 ^ t := by
    simpa only [t, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) m).mp le_rfl
  constructor
  · intro u
    have hc_lt : (r + m - (10 ^ t * u) % m) % m < m := Nat.mod_lt _ (by omega)
    dsimp only [forb, B]
    rw [pow_succ']
    omega
  · intro i hi s hs heq
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    have cut : Guarded a 12 := Inventory.guards ha hv
    let u := a i / 10 ^ (s + B)
    let c := (r + m - (10 ^ t * u) % m) % m
    have hc_lt : c < m := Nat.mod_lt _ (by omega)
    have hc_lt_10t : c < 10 ^ t := hc_lt.trans hm_lt
    have hpow_ge : 10 ^ (s + B + L) ≤ a i :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (a i)).mp (by simpa [D] using hs)
    have hu_ge : 10 ^ L ≤ u := by
      dsimp only [u]
      rw [pow_add] at hpow_ge
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm]; exact hpow_ge)
    have hd1 : (a i / 10 ^ s) % 10 = 1 := by
      have h10_dvd : 10 ∣ 10 ^ B := by
        rw [← pow_one 10]
        exact Nat.pow_dvd_pow 10 (show 1 ≤ B by dsimp only [B]; omega)
      have h1 : (a i / 10 ^ s) % 10 = ((a i / 10 ^ s) % 10 ^ B) % 10 :=
        (Nat.mod_mod_of_dvd _ h10_dvd).symm
      rw [h1, heq]
      dsimp only [forb]
      omega
    have hv_eq : a i / 10 ^ (s + 1) = 10 ^ t * u + c := by
      have h1 : a i / 10 ^ (s + 1) = (a i / 10 ^ s) / 10 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h2 : (a i / 10 ^ s) = 10 ^ B * u + (a i / 10 ^ s) % 10 ^ B := by
        have hdiv : (a i / 10 ^ s) / 10 ^ B = u := by
          dsimp only [u]
          rw [Nat.div_div_eq_div_mul, ← pow_add]
        rw [← hdiv]
        exact (Nat.div_add_mod _ _).symm
      rw [h1, h2, heq]
      have hpowB : 10 ^ B = 10 * 10 ^ t := by dsimp only [B]; rw [pow_succ']
      dsimp only [forb]
      rw [hpowB]
      have hcalc : (10 * 10 ^ t * u + (10 * c + 1)) = 10 * (10 ^ t * u + c) + 1 := by ring
      rw [hcalc]
      omega
    have hv_ge : 10 ^ L ≤ a i / 10 ^ (s + 1) := by
      rw [hv_eq]
      have h10t_pos : 1 ≤ 10 ^ t := Nat.one_le_pow t 10 (by decide)
      calc
        10 ^ L ≤ u := hu_ge
        _ ≤ 10 ^ t * u := Nat.le_mul_of_pos_left u h10t_pos
        _ ≤ 10 ^ t * u + c := Nat.le_add_right _ _
    have hv_pos : 0 < a i / 10 ^ (s + 1) := lt_of_lt_of_le (by positivity) hv_ge
    obtain ⟨tail, hsplit⟩ := digits_div_pow_split (z := a i) (s := s) (by omega)
      (by rw [hd1]; decide) hv_pos
    obtain ⟨l, _, hl⟩ := cut i (by dsimp only [S] at hi; omega) (a i / 10 ^ (s + 1))
      ((a i / 10 ^ s) % 10) tail hv_pos (by rw [hd1]; decide) hsplit
    have hl_ge : S ≤ l := by
      by_contra! hlt
      have hlen_le : (D (a l)).length ≤ L :=
        Finset.le_sup (f := fun j => (D (a j)).length) (Finset.mem_range.mpr hlt)
      have hlen_gt : L < (D (a l)).length := by
        rw [hl]
        simpa only [D, List.length_reverse] using
          (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hv_ge
      omega
    have hmod_r : a l % m = r := by
      rw [hl, hv_eq]
      have hmod_lt : (10 ^ t * u) % m < m := Nat.mod_lt _ (by omega)
      have hsum_mod : (10 ^ t * u + c) % m = ((10 ^ t * u) % m + (r + m - (10 ^ t * u) % m)) % m := by
        simp only [c, Nat.add_mod, Nat.mod_mod]
      rw [hsum_mod, show (10 ^ t * u) % m + (r + m - (10 ^ t * u) % m) = r + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    exact havoid l (by dsimp only [S] at hl_ge; omega) hmod_r

/-- **Universal exponential sparsity under avoiding any residue `r (mod m)`**:
for EVERY `m ≥ 1`, `r < m`, if `∀ i ≥ N, a i % m ≠ r` on OEIS A301743, then
`(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L + 2 * B) * (10^B - 1)^(n / B)`
where `B = (D m).length + 1`, `S = max 12 N`, `L = sup_{j < S} |D (a j)|`. -/
theorem greedy_avoid_mod_levels_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m r N : ℕ} (hm : 1 ≤ m) (hr : r < m) (havoid : ∀ i ≥ N, a i % m ≠ r) :
    let B := (D m).length + 1
    let S := max 12 N
    let L := (Finset.range S).sup (fun j => (D (a j)).length)
    ∀ n, (levels (Set.range a) n).card ≤
      S + (n + 1) * 10 ^ (L + 2 * B) * (10 ^ B - 1) ^ (n / B) := by
  intro B S L n
  obtain ⟨hforb_lt, hforb⟩ := avoid_mod_forbids_block ha hm hr havoid
  let t := (D m).length
  let forb := fun u : ℕ => 10 * ((r + m - (10 ^ t * u) % m) % m) + 1
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  let Early := (Finset.range S).image a
  let U := 10 ^ (L + 2 * B)
  let Late := (Finset.range (n / B + 1)).biUnion (fun q => allowedBlocks U B forb q)
  have hsub : levels (Set.range a) n ⊆ Early ∪ Late := by
    intro x hx
    obtain ⟨hx_lt, i, rfl⟩ := at_level.mp hx
    by_cases hi : i < S
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi))
    · apply Finset.mem_union_right
      have hlen_le : (D (a i)).length ≤ n := by
        simpa only [D, List.length_reverse] using
          (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mpr hx_lt
      let q := ((D (a i)).length - (L + 1)) / B
      have hq_le : q ≤ n / B :=
        Nat.div_le_div_right (by omega : (D (a i)).length - (L + 1) ≤ n)
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have hai_lt : a i < 10 ^ (D (a i)).length := by
          simpa only [D, List.length_reverse] using
            (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mp le_rfl
        have hlen_bound : (D (a i)).length ≤ L + 2 * B + B * q := by
          have hrem : ((D (a i)).length - (L + 1)) % B < B := Nat.mod_lt _ (by omega)
          have hdiv := Nat.div_add_mod ((D (a i)).length - (L + 1)) B
          dsimp only [q]
          omega
        calc
          a i < 10 ^ (D (a i)).length := hai_lt
          _ ≤ 10 ^ (L + 2 * B + B * q) := Nat.pow_le_pow_right (by decide) hlen_bound
          _ = U * 10 ^ (B * q) := by dsimp only [U]; rw [pow_add]
      · intro j hj
        have hs_lt : B * j + B + L < (D (a i)).length := by
          have hBq : B * q ≤ (D (a i)).length - (L + 1) :=
            Nat.mul_div_le ((D (a i)).length - (L + 1)) B
          have hBj : B * (j + 1) ≤ B * q := Nat.mul_le_mul_left B (by omega)
          have hBq_pos : 0 < B * q := by nlinarith
          have hlen_gt : L + 1 < (D (a i)).length := by omega
          have hBj_eq : B * j + B = B * (j + 1) := by ring
          omega
        have h1 := hforb i (by omega) (B * j) hs_lt
        dsimp only [B, t, forb] at h1 ⊢
        rw [show ((D m).length + 1) * (j + 1) = ((D m).length + 1) * j + ((D m).length + 1) by ring]
        exact h1
  have hEarly : Early.card ≤ S := Finset.card_image_le.trans (by simp)
  have hLate : Late.card ≤ (n + 1) * 10 ^ (L + 2 * B) * (10 ^ B - 1) ^ (n / B) := by
    refine Finset.card_biUnion_le.trans ?_
    have hA_pos : 1 ≤ 10 ^ B - 1 := by
      have : 10 ≤ 10 ^ B := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 10) hB_pos
      omega
    calc
      ∑ q ∈ Finset.range (n / B + 1), (allowedBlocks U B forb q).card
          ≤ ∑ _q ∈ Finset.range (n / B + 1), (U * (10 ^ B - 1) ^ (n / B)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hq_le : q ≤ n / B := by have := Finset.mem_range.mp hq; omega
            exact (card_allowed_blocks_le U B forb hforb_lt q).trans
              (Nat.mul_le_mul_left U (Nat.pow_le_pow_right hA_pos hq_le))
      _ = (n / B + 1) * (U * (10 ^ B - 1) ^ (n / B)) := by simp
      _ ≤ (n + 1) * (U * (10 ^ B - 1) ^ (n / B)) :=
            Nat.mul_le_mul_right _ (by have := Nat.div_le_self n B; omega)
      _ = (n + 1) * 10 ^ (L + 2 * B) * (10 ^ B - 1) ^ (n / B) := by dsimp only [U]; ring
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hEarly hLate))

private theorem bernoulli_nat' (r n : ℕ) : (r + n) * r ^ n ≤ r * (r + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (r + (n + 1)) * (r ^ n * r) = (r * (r + (n + 1))) * r ^ n := by ring
      _ ≤ ((r + 1) * (r + n)) * r ^ n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (r + 1) * ((r + n) * r ^ n) := by ring
      _ ≤ (r + 1) * (r * (r + 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = r * ((r + 1) ^ n * (r + 1)) := by ring

/-- Any predicate with block-avoidance sparsity `O((n + 1) * (10^B - 1)^(n / B))`
(`B ≥ 1`) fails `FullGrowth`. -/
theorem not_fullGrowth_of_block_avoid {F : ℕ → Prop} {B S C : ℕ} (hB : 1 ≤ B)
    (hbound : ∀ n, (levels F n).card ≤ S + (n + 1) * C * (10 ^ B - 1) ^ (n / B)) :
    ¬ FullGrowth F := by
  intro hg
  let A := 10 ^ B - 1
  have h10B : 10 ≤ 10 ^ B := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 10) hB
  have hA_pos : 1 ≤ A := by dsimp only [A]; omega
  have hA_succ : A + 1 = 10 ^ B := by dsimp only [A]; omega
  have h2AA : 2 * A ^ A ≤ (10 ^ B) ^ A := by
    have hb := bernoulli_nat' A A
    rw [hA_succ] at hb
    have h1 : (2 * A ^ A) * A ≤ (10 ^ B) ^ A * A := by
      calc
        (2 * A ^ A) * A = (A + A) * A ^ A := by ring
        _ ≤ A * (10 ^ B) ^ A := hb
        _ = (10 ^ B) ^ A * A := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hex_m : ∃ s : ℕ, 0 < s ∧
      2 * (S + (B * s + 1) * C + 1) * A ^ s ≤ 10 ^ (B * s) - 1 := by
    let K := S + 2 * B * A * C + 8
    let t := 2 * K + 4
    refine ⟨A * t, by positivity, ?_⟩
    have h2K : K < 2 ^ K := Nat.lt_pow_self (by decide : 1 < 2)
    have hsq : K * K < 2 ^ (2 * K) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h2K h2K
    have h2t : 16 * (K * K) ≤ 2 ^ t := by
      dsimp only [t]
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, Nat.mul_comm _ 16]
      exact Nat.mul_le_mul_left 16 hsq.le
    have hlin : 2 * (S + (B * (A * t) + 1) * C + 1) + 1 ≤ 16 * (K * K) := by
      have hKS : S ≤ K := by dsimp only [K]; omega
      have hKC : 2 * B * A * C ≤ K := by dsimp only [K]; omega
      have hK8 : 8 ≤ K := by dsimp only [K]; omega
      have hteq : t = 2 * K + 4 := rfl
      have hBAC : 2 * (B * (A * t) * C) = (2 * B * A * C) * t := by ring
      have hBAC_le : (2 * B * A * C) * t ≤ K * t := Nat.mul_le_mul_right t hKC
      have h2C : 2 * C ≤ K := by
        have hBA : 1 ≤ B * A := Nat.mul_pos (by omega) (by omega)
        have : 2 * C ≤ 2 * (B * A) * C := by nlinarith
        nlinarith
      nlinarith
    have hle_2t : 2 * (S + (B * (A * t) + 1) * C + 1) + 1 ≤ 2 ^ t := hlin.trans h2t
    have hpow : 2 ^ t * A ^ (A * t) ≤ 10 ^ (B * (A * t)) := by
      calc
        2 ^ t * A ^ (A * t) = 2 ^ t * (A ^ A) ^ t := by rw [pow_mul]
        _ = (2 * A ^ A) ^ t := (mul_pow _ _ _).symm
        _ ≤ ((10 ^ B) ^ A) ^ t := Nat.pow_le_pow_left h2AA t
        _ = (10 ^ B) ^ (A * t) := (pow_mul _ _ _).symm
        _ = 10 ^ (B * (A * t)) := (pow_mul _ _ _).symm
    have hA_pow_pos : 1 ≤ A ^ (A * t) := Nat.one_le_pow _ _ (by omega)
    have hmul := (Nat.mul_le_mul_right (A ^ (A * t)) hle_2t).trans hpow
    rw [Nat.add_mul, one_mul] at hmul
    omega
  obtain ⟨s, hs_pos, hcoef⟩ := hex_m
  let m := B * s
  have hm_pos : 0 < m := Nat.mul_pos (by omega) hs_pos
  have hb_gt : 1 < 10 ^ m := Nat.one_lt_pow hm_pos.ne' (by decide)
  obtain ⟨j, hj⟩ := hg (10 ^ m) hb_gt
  have hcard := hj (levels F (m * j)) (fun x hx hF => by
    rw [← pow_mul] at hx
    exact at_level.mpr ⟨hx, hF⟩)
  cases j with
  | zero =>
    have hle1 : (levels F 0).card ≤ 1 := by
      have hsub : levels F 0 ⊆ Finset.range 1 := fun x hx =>
        Finset.mem_range.mpr (by simpa using (at_level.mp hx).1)
      exact (Finset.card_le_card hsub).trans (by simp)
    simp only [Nat.mul_zero, pow_zero] at hcard
    omega
  | succ j =>
    have hdiv_eq : m * (j + 1) / B = s * (j + 1) := by
      dsimp only [m]
      rw [Nat.mul_assoc, Nat.mul_div_right _ (by omega)]
    have hlin_j : S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := by
      have h1 : m * (j + 1) + 1 ≤ (m + 1) * (j + 1) := by nlinarith
      have h2 : (m * (j + 1) + 1) * C ≤ (m + 1) * (j + 1) * C := Nat.mul_le_mul_right C h1
      nlinarith
    have hpow_base : S + (m + 1) * C + 1 ≤ (S + (m + 1) * C + 1) ^ (j + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero j) _
    have hj_pow : j + 1 ≤ 2 ^ (j + 1) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hfac : S + (m * (j + 1) + 1) * C ≤ (2 * (S + (m + 1) * C + 1)) ^ (j + 1) := by
      calc
        S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := hlin_j
        _ ≤ (S + (m + 1) * C + 1) ^ (j + 1) * 2 ^ (j + 1) := Nat.mul_le_mul hpow_base hj_pow
        _ = (2 * (S + (m + 1) * C + 1)) ^ (j + 1) := by rw [← mul_pow, Nat.mul_comm 2]
    have hA_pow_pos : 1 ≤ A ^ (s * (j + 1)) := Nat.one_le_pow _ _ (by omega)
    have htot : (levels F (m * (j + 1))).card ≤ (10 ^ m - 1) ^ (j + 1) := by
      have hb_inst := hbound (m * (j + 1))
      rw [hdiv_eq] at hb_inst
      calc
        (levels F (m * (j + 1))).card
            ≤ S + (m * (j + 1) + 1) * C * A ^ (s * (j + 1)) := hb_inst
        _ ≤ (S + (m * (j + 1) + 1) * C) * A ^ (s * (j + 1)) := by
              rw [Nat.add_mul S]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_right S hA_pow_pos) _
        _ ≤ (2 * (S + (m + 1) * C + 1)) ^ (j + 1) * (A ^ s) ^ (j + 1) := by
              rw [pow_mul]
              exact Nat.mul_le_mul_right _ hfac
        _ = (2 * (S + (m + 1) * C + 1) * A ^ s) ^ (j + 1) := (mul_pow _ _ _).symm
        _ ≤ (10 ^ m - 1) ^ (j + 1) := Nat.pow_le_pow_left hcoef (j + 1)
    exact hcard.not_ge htot

/-- Avoiding ANY residue class `r (mod m)` (`m ≥ 1, r < m`) eventually unconditionally
rules out `FullGrowth (Set.range a)` on OEIS A301743. -/
theorem greedy_avoid_mod_not_fullGrowth {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m r N : ℕ} (hm : 1 ≤ m) (hr : r < m) (havoid : ∀ i ≥ N, a i % m ≠ r) :
    ¬ FullGrowth (Set.range a) :=
  not_fullGrowth_of_block_avoid (B := (D m).length + 1) (by omega)
    (greedy_avoid_mod_levels_le ha hm hr havoid)

/-- **Universal residue surjectivity from `FullGrowth`**:
`FullGrowth (Set.range a)` unconditionally forces OEIS A301743 to visit EVERY
residue class `r (mod m)` (`m ≥ 1, r < m`) infinitely often. -/
theorem fullGrowth_hits_every_residue {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) (N : ℕ) :
    ∃ i ≥ N, a i % m = r := by
  by_contra! havoid
  exact greedy_avoid_mod_not_fullGrowth ha hm hr havoid hfull

/-- `FullGrowth (Set.range a)` unconditionally forces `10^k ∣ a i` infinitely often
for every `k : ℕ`. -/
theorem fullGrowth_hits_every_pow_ten {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) (k N : ℕ) :
    ∃ i ≥ N, 10 ^ k ∣ a i := by
  obtain ⟨i, hi, hmod⟩ := fullGrowth_hits_every_residue ha hfull
    (m := 10 ^ k) (r := 0) (Nat.one_le_pow k 10 (by decide)) (by positivity) N
  exact ⟨i, hi, Nat.dvd_of_mod_eq_zero hmod⟩

/-- `FullGrowth (Set.range a)` unconditionally forces both `v10 (a i)` and
`maxZeroRun (D (a i))` to be unbounded. -/
theorem fullGrowth_unbounded_v10_and_zeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) (B : ℕ) :
    (∃ i, B < v10 (a i)) ∧ (∃ i, B < maxZeroRun (D (a i))) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨i, _, hdvd⟩ := fullGrowth_hits_every_pow_ten ha hfull (B + 1) 0
  have hv_ge : B + 1 ≤ v10 (a i) := by
    by_contra! hlt
    have hex := v10_exact (hv.1 i)
    have hpow : 10 ^ (v10 (a i) + 1) ∣ 10 ^ (B + 1) := Nat.pow_dvd_pow 10 (by omega)
    exact hex.2 (hpow.trans hdvd)
  have hzr_ge : v10 (a i) ≤ maxZeroRun (D (a i)) := v10_le_maxZeroRun (hv.1 i)
  exact ⟨⟨i, by omega⟩, ⟨i, by omega⟩⟩

end Sum301.ResidueSparsity
