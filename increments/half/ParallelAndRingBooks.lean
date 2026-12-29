import Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Tauto

/-! Universal 2-terminal composition obstructions for Philip Weiss's half-connected
spanning subgraph problem (MathOverflow 516850): parallel books `H^{∥k}`, spined
parallel books `H^{∥k} + st`, general edge-substitution `G[H]`, necklaces / rings
of 2-terminal blocks `C_k[H]`, and `l`-fold edge subdivisions `G[P_{l+1}]`.

Main results (depending only on `Core.lean`):
* `parallelPower_connectingCount` & `spinedParallelPower_connectingCount`:
  exact formulas `C(H^{∥k}) + B(H)^k = Y(H)^k` and
  `C(H^{∥k} + st) + B(H)^k = 2 * Y(H)^k` for every 2-terminal graph `H` on
  `Fin (r + 2)` with `¬ H.Adj 0 1`.
* `parallelPower_not_half`: for EVERY `r ≥ 1`, EVERY `H : SimpleGraph (Fin (r + 2))`
  with `¬ H.Adj 0 1`, and EVERY `k ≥ 3`, `¬ IsHalfConnected (parallelPower H k)`.
* `parallelPower_two_half_iff`: for EVERY `r ≥ 1` and `H` with `¬ H.Adj 0 1`,
  `IsHalfConnected (parallelPower H 2) ↔ 4 * Y(H) = 3 * 2^|E(H)| ∧ 4 * B(H) = 2^|E(H)|`.
* `spinedParallelPower_not_half`: for EVERY `r ≥ 1`, EVERY `H` with `¬ H.Adj 0 1`,
  and EVERY `k ≥ 2`, `¬ IsHalfConnected (spinedParallelPower H k)`.
* `edgeSub_edgeSet_ncard` & `edgeSub_connectingCount`: for EVERY simple graph
  `G : SimpleGraph (Fin N)` and EVERY 2-terminal block `H : SimpleGraph (Fin (r + 2))`,
  `C(G[H]) = ∑_{F ≤ G, F.Connected} C(H)^|E(F)| * B(H)^(|E(G)| - |E(F)|)`.
* `ringOfBlocks_half_iff`: for EVERY `k ≥ 3`, `r : ℕ`, and `H : SimpleGraph (Fin (r + 2))`,
  `IsHalfConnected (edgeSub (cycleGraph k) H) ↔ k = 3 ∧ r = 0 ∧ H.Adj 0 1`.
* `cycleGraph_half_iff`: for EVERY `k ≥ 3`, `IsHalfConnected (cycleGraph k) ↔ k = 3`.
* `subdivision_not_half`: for EVERY `N ≥ 2`, EVERY `G : SimpleGraph (Fin N)`, and
  EVERY `l ≥ 2`, `¬ IsHalfConnected (edgeSub G (pathBlock l))`.
* `edgeSub_odd_not_half` & `edgeSub_low_touch_not_half`: universal obstructions for
  general 2-terminal edge substitutions `G[H]`. -/
namespace OMA.S_half_connected_spanning_subgraphs.ParallelAndRingBooks
open SimpleGraph Finset
open scoped Classical

/-! ### Part 1: Elementary 2-adic Diophantine lemmas -/

private lemma exists_pow_two_mul_odd : ∀ n : ℕ, 0 < n → ∃ v u : ℕ, u % 2 = 1 ∧ n = 2 ^ v * u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : n % 2 = 1
    · exact ⟨0, n, h2, by simp⟩
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨v, u, hu, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨v + 1, u, hu, ?_⟩
      have h2n : n = 2 * (n / 2) := by omega
      rw [h2n, heq, pow_succ']
      ring

private lemma pow_two_mul_odd_eq : ∀ {a b x y : ℕ},
    x % 2 = 1 → y % 2 = 1 → 2 ^ a * x = 2 ^ b * y → a = b ∧ x = y := by
  intro a
  induction a with
  | zero =>
    intro b x y hx hy heq
    cases b with
    | zero => simpa using heq
    | succ b =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
  | succ a ih =>
    intro b x y hx hy heq
    cases b with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      have heq' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih hx hy heq'
      exact ⟨by omega, hxy⟩

private lemma odd_eq_one_of_mul_eq_pow_two {u q E : ℕ} (hu : u % 2 = 1)
    (heq : u * q = 2 ^ E) : u = 1 := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at heq
    exact absurd heq.symm (Nat.ne_of_gt (Nat.two_pow_pos E))
  obtain ⟨v, t, ht, rfl⟩ := exists_pow_two_mul_odd q hq_pos
  have hprod : 2 ^ v * (u * t) = 2 ^ E * 1 := by
    calc 2 ^ v * (u * t) = u * (2 ^ v * t) := by ring
      _ = 2 ^ E * 1 := by rw [heq, mul_one]
  have hut : (u * t) % 2 = 1 := by rw [Nat.mul_mod, hu, ht]
  have h1 := (pow_two_mul_odd_eq hut (by decide : 1 % 2 = 1) hprod).2
  exact Nat.eq_one_of_mul_eq_one_right h1

private lemma exists_pow_two_of_mul_eq_pow_two {a b E : ℕ} (h : a * b = 2 ^ E) :
    ∃ v : ℕ, a = 2 ^ v := by
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at h
    exact absurd h.symm (Nat.ne_of_gt (Nat.two_pow_pos E))
  obtain ⟨v, u, hu, rfl⟩ := exists_pow_two_mul_odd a ha_pos
  have hprod : u * (2 ^ v * b) = 2 ^ E := by
    calc u * (2 ^ v * b) = 2 ^ v * u * b := by ring
      _ = 2 ^ E := h
  have hu1 : u = 1 := odd_eq_one_of_mul_eq_pow_two hu hprod
  exact ⟨v, by rw [hu1, mul_one]⟩

private lemma pow_odd_mod_two {x k : ℕ} (hx : x % 2 = 1) : x ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma pow_sub_pow_factor {y b : ℕ} (hby : b ≤ y) :
    ∀ u : ℕ, ∃ S : ℕ, (y % 2 = 1 → b % 2 = 1 → S % 2 = u % 2) ∧
      (1 ≤ b → u ≤ S) ∧ y ^ u - b ^ u = (y - b) * S := by
  intro u
  induction u with
  | zero => exact ⟨0, fun _ _ => rfl, fun _ => le_rfl, by simp⟩
  | succ u ih =>
    obtain ⟨S, hmod, hge, hfac⟩ := ih
    refine ⟨y ^ u + b * S, ?_, ?_, ?_⟩
    · intro hy hb
      have hyp : y ^ u % 2 = 1 := pow_odd_mod_two hy
      have hS := hmod hy hb
      rw [Nat.add_mod, hyp, Nat.mul_mod, hb, hS]
      omega
    · intro hb1
      have hy1 : 1 ≤ y ^ u := Nat.one_le_pow u y (by omega)
      have hSu : u ≤ S := hge hb1
      have : u ≤ b * S := by nlinarith
      omega
    · have hbpow : b ^ u ≤ y ^ u := Nat.pow_le_pow_left hby u
      have hbpow1 : b ^ (u + 1) ≤ y ^ (u + 1) := Nat.pow_le_pow_left hby (u + 1)
      have h1 : y ^ (u + 1) - b ^ (u + 1) + b ^ (u + 1) = (y - b) * (y ^ u + b * S) + b ^ (u + 1) := by
        rw [Nat.sub_add_cancel hbpow1]
        have h2 : (y - b) * (y ^ u + b * S) = (y - b) * y ^ u + b * ((y - b) * S) := by ring
        rw [h2, ← hfac, Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
        have h3 : b * y ^ u ≤ y * y ^ u := Nat.mul_le_mul_right _ hby
        have h4 : b * b ^ u ≤ b * y ^ u := Nat.mul_le_mul_left _ hbpow
        rw [pow_succ', pow_succ']
        omega
      omega

private lemma odd_sq_mod_four {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
  have : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
  rw [this]; omega

/-- Main Diophantine classification for parallel powers without spine:
if `0 < b < y < 2 ^ M`, `y` and `b` are odd, `k ≥ 2`, and `y ^ k - b ^ k = 2 ^ (k * M - 1)`,
then necessarily `k = 2`, `M = 2`, `y = 3`, `b = 1`. -/
private lemma parallel_diophantine_odd {y b M k : ℕ}
    (hy : y % 2 = 1) (hb : b % 2 = 1) (hbpos : 0 < b) (hby : b < y) (hyM : y < 2 ^ M)
    (hk : 2 ≤ k) (heq : y ^ k - b ^ k = 2 ^ (k * M - 1)) :
    k = 2 ∧ M = 2 ∧ y = 3 ∧ b = 1 := by
  -- Step 1: k cannot have any odd factor ≥ 3
  obtain ⟨a, u, hu_odd, hk_eq⟩ := exists_pow_two_mul_odd k (by omega)
  have hu1 : u = 1 := by
    by_contra hu_ne
    have hu3 : 3 ≤ u := by omega
    have hY_odd : (y ^ 2 ^ a) % 2 = 1 := pow_odd_mod_two hy
    have hB_odd : (b ^ 2 ^ a) % 2 = 1 := pow_odd_mod_two hb
    have hBY : b ^ 2 ^ a ≤ y ^ 2 ^ a := Nat.pow_le_pow_left (le_of_lt hby) _
    obtain ⟨S, hSmod, hSge, hSfac⟩ := pow_sub_pow_factor hBY u
    have hpow_eq : (y ^ 2 ^ a) ^ u - (b ^ 2 ^ a) ^ u = 2 ^ (k * M - 1) := by
      rw [← pow_mul, ← pow_mul, ← hk_eq]; exact heq
    rw [hSfac] at hpow_eq
    have hSodd : S % 2 = 1 := by rw [hSmod hY_odd hB_odd, hu_odd]
    have hS1 : S = 1 := odd_eq_one_of_mul_eq_pow_two hSodd (by rw [mul_comm]; exact hpow_eq)
    have hSu : u ≤ S := hSge (Nat.one_le_pow _ _ hbpos)
    omega
  -- Step 2: k cannot be divisible by 4 (so a = 1, k = 2)
  have ha1 : a = 1 := by
    rw [hu1, mul_one] at hk_eq
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      rw [this, pow_zero] at hk_eq
      omega
    by_contra ha_ne
    have ha2 : 2 ≤ a := by omega
    let m := 2 ^ (a - 2)
    have hk4 : k = 4 * m := by
      rw [hk_eq]
      dsimp only [m]
      have : a = (a - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    let Y := y ^ m
    let B := b ^ m
    have hY_odd : Y % 2 = 1 := pow_odd_mod_two hy
    have hB_odd : B % 2 = 1 := pow_odd_mod_two hb
    have hm_pos : 0 < m := Nat.two_pow_pos _
    have hBY : B < Y := Nat.pow_lt_pow_left hby (Nat.ne_of_gt hm_pos)
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hbpos
    have hY3 : 3 ≤ Y := by omega
    have hfac : y ^ k - b ^ k = (Y ^ 2 - B ^ 2) * (Y ^ 2 + B ^ 2) := by
      have h1 : y ^ k = (Y ^ 2) ^ 2 := by rw [hk4]; dsimp only [Y]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h2 : b ^ k = (B ^ 2) ^ 2 := by rw [hk4]; dsimp only [B]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [h1, h2]
      have hB2le : B ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (le_of_lt hBY) 2
      have hB4le : (B ^ 2) ^ 2 ≤ (Y ^ 2) ^ 2 := Nat.pow_le_pow_left hB2le 2
      zify [hB2le, hB4le]
      ring
    rw [hfac] at heq
    have hsum_mod : (Y ^ 2 + B ^ 2) % 4 = 2 := by
      rw [Nat.add_mod, odd_sq_mod_four hY_odd, odd_sq_mod_four hB_odd]
    have hsum_ge : 10 ≤ Y ^ 2 + B ^ 2 := by nlinarith
    let U := (Y ^ 2 + B ^ 2) / 2
    have hU_odd : U % 2 = 1 := by omega
    have hU_ge : 5 ≤ U := by omega
    have hsum_eq : Y ^ 2 + B ^ 2 = 2 * U := by omega
    rw [hsum_eq] at heq
    have hprod : U * (2 * (Y ^ 2 - B ^ 2)) = 2 ^ (k * M - 1) := by
      calc U * (2 * (Y ^ 2 - B ^ 2)) = (Y ^ 2 - B ^ 2) * (2 * U) := by ring
        _ = 2 ^ (k * M - 1) := heq
    have hU1 : U = 1 := odd_eq_one_of_mul_eq_pow_two hU_odd hprod
    omega
  have hk2 : k = 2 := by rw [hk_eq, ha1, hu1]; norm_num
  subst hk2
  -- Step 3: k = 2 => (y - b)(y + b) = 2^(2M - 1) => y = 3, b = 1, M = 2
  have hM2 : 2 ≤ M := by
    have hy3 : 3 ≤ y := by omega
    by_contra hlt
    have : M = 0 ∨ M = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hfac2 : (y - b) * (y + b) = 2 ^ (2 * M - 1) := by
    have hble : b ≤ y := le_of_lt hby
    have hb2le : b ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hble 2
    have : (y - b) * (y + b) = y ^ 2 - b ^ 2 := by
      zify [hble, hb2le]; ring
    rw [this, heq]
  obtain ⟨p, hp⟩ := exists_pow_two_of_mul_eq_pow_two hfac2
  obtain ⟨q, hq⟩ := exists_pow_two_of_mul_eq_pow_two (by rw [mul_comm]; exact hfac2)
  have h2y : 2 ^ p + 2 ^ q = 2 * y := by omega
  have hp_lt_q : p < q := by
    have hlt : 2 ^ p < 2 ^ q := by omega
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, pow_zero] at hp
    omega
  have hp1 : p = 1 := by
    by_contra hne
    have hp2 : 2 ≤ p := by omega
    have hq2 : 2 ≤ q := by omega
    have hd1 : 4 ∣ 2 ^ p := by
      have : p = (p - 2) + 2 := by omega
      rw [this, pow_add]; exact dvd_mul_left 4 _
    have hd2 : 4 ∣ 2 ^ q := by
      have : q = (q - 2) + 2 := by omega
      rw [this, pow_add]; exact dvd_mul_left 4 _
    have hdsum : 4 ∣ 2 * y := h2y ▸ dvd_add hd1 hd2
    omega
  have hpq : p + q = 2 * M - 1 := by
    rw [hp, hq, ← pow_add] at hfac2
    exact (Nat.pow_right_injective (by omega : 2 ≤ 2)) hfac2
  have hq_eq : q = 2 * M - 2 := by omega
  have hy_eq : y = 2 ^ (2 * M - 3) + 1 := by
    have hq_pow : 2 ^ q = 2 * 2 ^ (2 * M - 3) := by
      have : q = (2 * M - 3) + 1 := by omega
      rw [this, pow_succ']
    rw [hp1, hq_pow] at h2y
    omega
  have hM_le2 : M ≤ 2 := by
    have hlt : 2 ^ (2 * M - 3) < 2 ^ M := by omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  have hM_eq : M = 2 := by omega
  subst hM_eq
  refine ⟨rfl, rfl, ?_, ?_⟩
  · omega
  · rw [hp1] at hp; omega

/-- Full parallel-power Diophantine classification allowing arbitrary common powers of 2
in `Y` and `B`: if `0 ≤ B ≤ Y < 2 ^ m`, `k ≥ 2`, and `2 * (Y ^ k - B ^ k) = 2 ^ (k * m)`,
then `k = 2`, `4 * Y = 3 * 2 ^ m`, and `4 * B = 2 ^ m`. -/
private lemma parallel_diophantine {Y B m k : ℕ}
    (hBY : B ≤ Y) (hYm : Y < 2 ^ m) (hk : 2 ≤ k)
    (heq : 2 * (Y ^ k - B ^ k) = 2 ^ (k * m)) :
    k = 2 ∧ 4 * Y = 3 * 2 ^ m ∧ 4 * B = 2 ^ m := by
  have hkm_pos : 1 ≤ k * m := by
    by_contra h0
    have hm0 : m = 0 := by nlinarith
    rw [hm0, pow_zero] at hYm
    have hY0 : Y = 0 := by omega
    have hB0 : B = 0 := by omega
    rw [hY0, hB0, zero_pow (by omega), Nat.sub_self, mul_zero, hm0, mul_zero, pow_zero] at heq
    omega
  have hdiff : Y ^ k - B ^ k = 2 ^ (k * m - 1) := by
    have : 2 ^ (k * m) = 2 * 2 ^ (k * m - 1) := by
      conv_lhs => rw [show k * m = (k * m - 1) + 1 by omega, pow_succ']
    rw [this] at heq
    omega
  have hB_lt_Y : B < Y := by
    by_contra hge
    have hEq : B = Y := by omega
    rw [hEq, Nat.sub_self] at hdiff
    exact absurd hdiff.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  have hY_pos : 0 < Y := by omega
  by_cases hB0 : B = 0
  · rw [hB0, zero_pow (by omega), Nat.sub_zero] at hdiff
    obtain ⟨v, y, hy_odd, rfl⟩ := exists_pow_two_mul_odd Y hY_pos
    rw [mul_pow, ← pow_mul] at hdiff
    have hyk_odd : y ^ k % 2 = 1 := pow_odd_mod_two hy_odd
    have hmul : 2 ^ (v * k) * y ^ k = 2 ^ (k * m - 1) * 1 := by rw [hdiff, mul_one]
    have hv := (pow_two_mul_odd_eq hyk_odd (by decide : 1 % 2 = 1) hmul).1
    have hmod : (v * k) % k = 0 := Nat.mul_mod_left v k
    rw [hv] at hmod
    have : (k * m - 1) % k = k - 1 := by
      have hm1 : 1 ≤ m := by nlinarith
      have : k * m - 1 = k * (m - 1) + (k - 1) := by
        have hkm : k * m = k * (m - 1) + k := by
          calc k * m = k * ((m - 1) + 1) := by congr 1; omega
            _ = k * (m - 1) + k := by ring
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hB_pos : 0 < B := by omega
    obtain ⟨v, y, hy_odd, rfl⟩ := exists_pow_two_mul_odd Y hY_pos
    obtain ⟨w, b, hb_odd, rfl⟩ := exists_pow_two_mul_odd B hB_pos
    have hvw : v = w := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- v < w: factor 2^(k*v), remaining factor is odd
        have h1 : (2 ^ v * y) ^ k - (2 ^ w * b) ^ k =
            2 ^ (v * k) * (y ^ k - 2 ^ ((w - v) * k) * b ^ k) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have hwk : w * k = v * k + (w - v) * k := by
            have : w = v + (w - v) := by omega
            calc w * k = (v + (w - v)) * k := by rw [← this]
              _ = v * k + (w - v) * k := by ring
          rw [hwk, pow_add, mul_assoc, ← Nat.mul_sub_left_distrib]
        rw [h1] at hdiff
        have hrem_odd : (y ^ k - 2 ^ ((w - v) * k) * b ^ k) % 2 = 1 := by
          have hlt2 : 2 ^ ((w - v) * k) * b ^ k < y ^ k := by
            by_contra hge
            have : y ^ k - 2 ^ ((w - v) * k) * b ^ k = 0 := by omega
            rw [this, mul_zero] at hdiff
            exact absurd hdiff.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
          have hev : (2 ^ ((w - v) * k) * b ^ k) % 2 = 0 := by
            have h1wv : 1 ≤ w - v := by omega
            have hpos : 1 ≤ (w - v) * k := by nlinarith
            rw [show (w - v) * k = ((w - v) * k - 1) + 1 by omega, pow_succ', mul_assoc]
            omega
          have hyk := pow_odd_mod_two (k := k) hy_odd
          omega
        have hmul : 2 ^ (v * k) * (y ^ k - 2 ^ ((w - v) * k) * b ^ k) = 2 ^ (k * m - 1) * 1 := by
          rw [hdiff, mul_one]
        have hv := (pow_two_mul_odd_eq hrem_odd (by decide : 1 % 2 = 1) hmul).1
        have hm1 : 1 ≤ m := by nlinarith
        have hkm : k * m - 1 = k * (m - 1) + (k - 1) := by
          have : k * m = k * (m - 1) + k := by
            calc k * m = k * ((m - 1) + 1) := by congr 1; omega
              _ = k * (m - 1) + k := by ring
          omega
        have hmod1 : (v * k) % k = 0 := Nat.mul_mod_left v k
        rw [hv, hkm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod1
        omega
      · -- w < v: factor 2^(k*w), remaining factor is odd
        have h1 : (2 ^ v * y) ^ k - (2 ^ w * b) ^ k =
            2 ^ (w * k) * (2 ^ ((v - w) * k) * y ^ k - b ^ k) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have hvk : v * k = w * k + (v - w) * k := by
            have : v = w + (v - w) := by omega
            calc v * k = (w + (v - w)) * k := by rw [← this]
              _ = w * k + (v - w) * k := by ring
          rw [hvk, pow_add, mul_assoc, ← Nat.mul_sub_left_distrib]
        rw [h1] at hdiff
        have hrem_odd : (2 ^ ((v - w) * k) * y ^ k - b ^ k) % 2 = 1 := by
          have hlt2 : b ^ k < 2 ^ ((v - w) * k) * y ^ k := by
            by_contra hge
            have : 2 ^ ((v - w) * k) * y ^ k - b ^ k = 0 := by omega
            rw [this, mul_zero] at hdiff
            exact absurd hdiff.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
          have hev : (2 ^ ((v - w) * k) * y ^ k) % 2 = 0 := by
            have h1vw : 1 ≤ v - w := by omega
            have hpos : 1 ≤ (v - w) * k := by nlinarith
            rw [show (v - w) * k = ((v - w) * k - 1) + 1 by omega, pow_succ', mul_assoc]
            omega
          have hbk := pow_odd_mod_two (k := k) hb_odd
          omega
        have hmul : 2 ^ (w * k) * (2 ^ ((v - w) * k) * y ^ k - b ^ k) = 2 ^ (k * m - 1) * 1 := by
          rw [hdiff, mul_one]
        have hw := (pow_two_mul_odd_eq hrem_odd (by decide : 1 % 2 = 1) hmul).1
        have hm1 : 1 ≤ m := by nlinarith
        have hkm : k * m - 1 = k * (m - 1) + (k - 1) := by
          have : k * m = k * (m - 1) + k := by
            calc k * m = k * ((m - 1) + 1) := by congr 1; omega
              _ = k * (m - 1) + k := by ring
          omega
        have hmod1 : (w * k) % k = 0 := Nat.mul_mod_left w k
        rw [hw, hkm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod1
        omega
    subst hvw
    have hv_lt_m : v < m := by
      by_contra hge
      have : 2 ^ m ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      have hy1 : 1 ≤ y := by omega
      nlinarith
    have hy_lt : y < 2 ^ (m - v) := by
      have hm_eq : 2 ^ m = 2 ^ v * 2 ^ (m - v) := by
        rw [← pow_add, show v + (m - v) = m by omega]
      rw [hm_eq] at hYm
      exact Nat.lt_of_mul_lt_mul_left hYm
    have hby' : b < y := Nat.lt_of_mul_lt_mul_left hB_lt_Y
    have hred : y ^ k - b ^ k = 2 ^ (k * (m - v) - 1) := by
      have h1 : (2 ^ v * y) ^ k - (2 ^ v * b) ^ k = 2 ^ (v * k) * (y ^ k - b ^ k) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Nat.mul_sub_left_distrib]
      rw [h1] at hdiff
      have hexp : k * m - 1 = v * k + (k * (m - v) - 1) := by
        have hkm_eq : k * m = v * k + k * (m - v) := by
          have : m = v + (m - v) := by omega
          calc k * m = k * (v + (m - v)) := by rw [← this]
            _ = v * k + k * (m - v) := by ring
        have hpos : 1 ≤ k * (m - v) := by nlinarith
        omega
      rw [hexp, pow_add] at hdiff
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (v * k)) hdiff
    obtain ⟨hk2, hmv2, hy3, hb1⟩ :=
      parallel_diophantine_odd hy_odd hb_odd (by omega) hby' hy_lt hk hred
    have hm_eq : 2 ^ m = 4 * 2 ^ v := by
      have : m = v + 2 := by omega
      rw [this, pow_add]; ring
    refine ⟨hk2, ?_, ?_⟩
    · rw [hy3, hm_eq]; ring
    · rw [hb1, hm_eq]; ring

/-- Spined parallel-power Diophantine obstruction: for every `k ≥ 2` and `0 ≤ B ≤ Y < 2 ^ m`,
`2 * Y ^ k - B ^ k ≠ 2 ^ (k * m)` unconditionally. -/
private lemma spined_parallel_diophantine {Y B m k : ℕ}
    (hBY : B ≤ Y) (hYm : Y < 2 ^ m) (hk : 2 ≤ k) :
    2 * Y ^ k - B ^ k ≠ 2 ^ (k * m) := by
  intro heq
  have hY_pos : 0 < Y := by
    by_contra h0
    have hY0 : Y = 0 := by omega
    have hB0 : B = 0 := by omega
    rw [hY0, hB0, zero_pow (by omega), mul_zero, Nat.sub_self] at heq
    exact absurd heq.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  obtain ⟨v, y, hy_odd, rfl⟩ := exists_pow_two_mul_odd Y hY_pos
  have hv_lt_m : v < m := by
    by_contra hge
    have : 2 ^ m ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
    have hy1 : 1 ≤ y := by omega
    nlinarith
  by_cases hB0 : B = 0
  · rw [hB0, zero_pow (by omega), Nat.sub_zero, mul_pow, ← pow_mul] at heq
    have hmul : 2 ^ (v * k + 1) * y ^ k = 2 ^ (k * m) * 1 := by
      rw [pow_succ', mul_assoc, ← heq, mul_one]
    have hv := (pow_two_mul_odd_eq (pow_odd_mod_two hy_odd) (by decide : 1 % 2 = 1) hmul).1
    have hmod1 : (v * k + 1) % k = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hv, Nat.mul_mod_right] at hmod1
    omega
  · have hB_pos : 0 < B := by omega
    obtain ⟨w, b, hb_odd, rfl⟩ := exists_pow_two_mul_odd B hB_pos
    have hne : v * k + 1 ≠ w * k := by
      intro h
      have hmod1 : (v * k + 1) % k = 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h, Nat.mul_mod_left] at hmod1
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- v*k + 1 < w*k: 2-adic valuation is v*k + 1 < k*m
      have h1 : 2 * (2 ^ v * y) ^ k - (2 ^ w * b) ^ k =
          2 ^ (v * k + 1) * (y ^ k - 2 ^ (w * k - (v * k + 1)) * b ^ k) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have hwk' : 2 ^ (w * k) = 2 ^ (v * k + 1) * 2 ^ (w * k - (v * k + 1)) := by
          rw [← pow_add, show v * k + 1 + (w * k - (v * k + 1)) = w * k by omega]
        have h2v : 2 * (2 ^ (v * k) * y ^ k) = 2 ^ (v * k + 1) * y ^ k := by
          rw [pow_succ']; ring
        rw [h2v, hwk', mul_assoc, ← Nat.mul_sub_left_distrib]
      rw [h1] at heq
      have hrem_odd : (y ^ k - 2 ^ (w * k - (v * k + 1)) * b ^ k) % 2 = 1 := by
        have hlt2 : 2 ^ (w * k - (v * k + 1)) * b ^ k < y ^ k := by
          by_contra hge
          have : y ^ k - 2 ^ (w * k - (v * k + 1)) * b ^ k = 0 := by omega
          rw [this, mul_zero] at heq
          exact absurd heq.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
        have hev : (2 ^ (w * k - (v * k + 1)) * b ^ k) % 2 = 0 := by
          have hpos : 1 ≤ w * k - (v * k + 1) := by omega
          rw [show w * k - (v * k + 1) = (w * k - (v * k + 1) - 1) + 1 by omega, pow_succ', mul_assoc]
          omega
        have hyk := pow_odd_mod_two (k := k) hy_odd
        omega
      have hmul : 2 ^ (v * k + 1) * (y ^ k - 2 ^ (w * k - (v * k + 1)) * b ^ k) = 2 ^ (k * m) * 1 := by
        rw [heq, mul_one]
      have hveq := (pow_two_mul_odd_eq hrem_odd (by decide : 1 % 2 = 1) hmul).1
      nlinarith
    · -- w*k < v*k + 1: 2-adic valuation is w*k < k*m
      have hw_lt_m : w < m := by
        by_contra hge
        have : 2 ^ m ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
        have hb1 : 1 ≤ b := by omega
        nlinarith
      have h1 : 2 * (2 ^ v * y) ^ k - (2 ^ w * b) ^ k =
          2 ^ (w * k) * (2 ^ (v * k + 1 - w * k) * y ^ k - b ^ k) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have hvk' : 2 ^ (v * k + 1) = 2 ^ (w * k) * 2 ^ (v * k + 1 - w * k) := by
          rw [← pow_add, show w * k + (v * k + 1 - w * k) = v * k + 1 by omega]
        have h2v : 2 * (2 ^ (v * k) * y ^ k) = 2 ^ (v * k + 1) * y ^ k := by
          rw [pow_succ']; ring
        rw [h2v, hvk', mul_assoc, ← Nat.mul_sub_left_distrib]
      rw [h1] at heq
      have hrem_odd : (2 ^ (v * k + 1 - w * k) * y ^ k - b ^ k) % 2 = 1 := by
        have hlt2 : b ^ k < 2 ^ (v * k + 1 - w * k) * y ^ k := by
          by_contra hge
          have : 2 ^ (v * k + 1 - w * k) * y ^ k - b ^ k = 0 := by omega
          rw [this, mul_zero] at heq
          exact absurd heq.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
        have hev : (2 ^ (v * k + 1 - w * k) * y ^ k) % 2 = 0 := by
          have hpos : 1 ≤ v * k + 1 - w * k := by omega
          rw [show v * k + 1 - w * k = (v * k + 1 - w * k - 1) + 1 by omega, pow_succ', mul_assoc]
          omega
        have hbk := pow_odd_mod_two (k := k) hb_odd
        omega
      have hmul : 2 ^ (w * k) * (2 ^ (v * k + 1 - w * k) * y ^ k - b ^ k) = 2 ^ (k * m) * 1 := by
        rw [heq, mul_one]
      have hweq := (pow_two_mul_odd_eq hrem_odd (by decide : 1 % 2 = 1) hmul).1
      nlinarith

/-! ### Part 2: 2-terminal counts and parallel books `H^{∥k}`, `H^{∥k} + st` -/

/-- Terminal `0` in `Fin (r + 2)`. -/
def term0 (r : ℕ) : Fin (r + 2) := ⟨0, by omega⟩

/-- Terminal `1` in `Fin (r + 2)`. -/
def term1 (r : ℕ) : Fin (r + 2) := ⟨1, by omega⟩

/-- Every vertex of `A : SimpleGraph (Fin (r + 2))` reaches `0` or `1`. -/
def TouchesTwo {r : ℕ} (A : SimpleGraph (Fin (r + 2))) : Prop :=
  ∀ v : Fin (r + 2), A.Reachable (term0 r) v ∨ A.Reachable (term1 r) v

/-- Total boundary-touching count `Y(H)` for a 2-terminal graph on `Fin (r + 2)`. -/
noncomputable def touchCountTwo {r : ℕ} (H : SimpleGraph (Fin (r + 2))) : ℕ :=
  {A : SimpleGraph (Fin (r + 2)) | A ≤ H ∧ TouchesTwo A}.ncard

/-- Separated boundary-touching count `B(H)` for a 2-terminal graph on `Fin (r + 2)`. -/
noncomputable def sepCountTwo {r : ℕ} (H : SimpleGraph (Fin (r + 2))) : ℕ :=
  {A : SimpleGraph (Fin (r + 2)) |
    A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 r) (term1 r)}.ncard

lemma touchCountTwo_eq_add_sep {r : ℕ} (H : SimpleGraph (Fin (r + 2))) :
    touchCountTwo H = connectingCount H + sepCountTwo H := by
  unfold touchCountTwo connectingCount sepCountTwo
  have hconn : ∀ A : SimpleGraph (Fin (r + 2)),
      A.Connected ↔ TouchesTwo A ∧ A.Reachable (term0 r) (term1 r) := by
    intro A
    constructor
    · intro hc
      exact ⟨fun v => Or.inl (hc (term0 r) v), hc (term0 r) (term1 r)⟩
    · rintro ⟨ht, h01⟩
      have : Nonempty (Fin (r + 2)) := ⟨term0 r⟩
      refine ⟨fun u v => ?_⟩
      have h0u : A.Reachable (term0 r) u := by
        rcases ht u with h | h
        · exact h
        · exact h01.trans h
      have h0v : A.Reachable (term0 r) v := by
        rcases ht v with h | h
        · exact h
        · exact h01.trans h
      exact h0u.symm.trans h0v
  have hunion : {A | A ≤ H ∧ TouchesTwo A} =
      {A | A ≤ H ∧ A.Connected} ∪ {A | A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 r) (term1 r)} := by
    ext A
    simp only [Set.mem_union, Set.mem_ofPred_eq, hconn A]
    tauto
  have hdisj : Disjoint {A | A ≤ H ∧ A.Connected}
      {A | A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 r) (term1 r)} := by
    rw [Set.disjoint_left]
    intro A h1 h2
    exact h2.2.2 ((hconn A).mp h1.2).2
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

lemma touchCountTwo_lt_two_pow {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin (r + 2))) :
    touchCountTwo H < 2 ^ H.edgeSet.ncard := by
  rw [← all_count H]
  unfold touchCountTwo
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun _ h => h.1, fun hsub => ?_⟩
  have hbot : (⊥ : SimpleGraph (Fin (r + 2))) ≤ H := bot_le
  have htb := (hsub hbot).2 ⟨2, by omega⟩
  rcases htb with h | h
  · obtain ⟨w⟩ := h
    cases w with
    | cons hadj _ => exact hadj
  · obtain ⟨w⟩ := h
    cases w with
    | cons hadj _ => exact hadj

lemma touchCountTwo_le_two_pow {r : ℕ} (H : SimpleGraph (Fin (r + 2))) :
    touchCountTwo H ≤ 2 ^ H.edgeSet.ncard := by
  rw [← all_count H]
  exact Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)

/-- Embedding of copy `i : Fin k` of `Fin (r + 2)` into `Fin (2 + k * r)`, sharing
terminals `0` and `1` and using fresh internal vertices `2 + i * r + j`. -/
def parallelEmbed (k r : ℕ) (i : Fin k) : Fin (r + 2) ↪ Fin (2 + k * r) where
  toFun v :=
    if h0 : v.val = 0 then ⟨0, by omega⟩
    else if h1 : v.val = 1 then ⟨1, by omega⟩
    else ⟨2 + i.val * r + (v.val - 2), by
      have hi : i.val + 1 ≤ k := i.isLt
      have hv : v.val - 2 < r := by omega
      have hmul : i.val * r + r ≤ k * r := by
        calc i.val * r + r = (i.val + 1) * r := by ring
          _ ≤ k * r := Nat.mul_le_mul_right r hi
      omega⟩
  inj' := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only at hval
    split_ifs at hval <;> (dsimp only at hval; exact Fin.ext (by omega))

/-- The `k`-fold parallel book `H^{∥k}` obtained by gluing `k` copies of `H` along `{0, 1}`. -/
def parallelPower {r : ℕ} (H : SimpleGraph (Fin (r + 2))) (k : ℕ) :
    SimpleGraph (Fin (2 + k * r)) where
  Adj u v := ∃ (i : Fin k) (x y : Fin (r + 2)),
    u = parallelEmbed k r i x ∧ v = parallelEmbed k r i y ∧ H.Adj x y
  symm := ⟨fun _ _ => by
    rintro ⟨i, x, y, rfl, rfl, h⟩
    exact ⟨i, y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨i, x, y, hx, hy, h⟩
    have hxy : x = y := (parallelEmbed k r i).injective (hx.symm.trans hy)
    exact H.loopless.irrefl x (hxy ▸ h)⟩

/-- The spined `k`-fold parallel book `H^{∥k} + 01`, adding the direct edge between the two
shared terminals `0` and `1`. -/
def spinedParallelPower {r : ℕ} (H : SimpleGraph (Fin (r + 2))) (k : ℕ) :
    SimpleGraph (Fin (2 + k * r)) :=
  parallelPower H k ⊔ SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨1, by omega⟩)}

private lemma parallelEmbed_zero (k r : ℕ) (i : Fin k) :
    parallelEmbed k r i (term0 r) = ⟨0, by omega⟩ := by
  apply Fin.ext
  unfold parallelEmbed term0
  dsimp only [Function.Embedding.coeFn_mk]
  simp

private lemma parallelEmbed_one (k r : ℕ) (i : Fin k) :
    parallelEmbed k r i (term1 r) = ⟨1, by omega⟩ := by
  apply Fin.ext
  unfold parallelEmbed term1
  dsimp only [Function.Embedding.coeFn_mk]
  simp

private lemma parallelEmbed_val_ge_two {k r : ℕ} {i : Fin k} {x : Fin (r + 2)}
    (hx : 2 ≤ x.val) : (parallelEmbed k r i x).val = 2 + i.val * r + (x.val - 2) := by
  change (if h0 : x.val = 0 then (⟨0, _⟩ : Fin (2 + k * r))
    else if h1 : x.val = 1 then ⟨1, _⟩ else ⟨2 + i.val * r + (x.val - 2), _⟩).val = _
  rw [dif_neg (by omega), dif_neg (by omega)]

private lemma parallelEmbed_ge_two_of_eq {k r : ℕ} {i₁ i₂ : Fin k} {a b : Fin (r + 2)}
    (ha : 2 ≤ a.val) (heq : parallelEmbed k r i₁ a = parallelEmbed k r i₂ b) :
    2 ≤ b.val := by
  by_contra hlt
  have hv := congrArg Fin.val heq
  rw [parallelEmbed_val_ge_two ha] at hv
  rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
  · have hb : b = term0 r := Fin.ext hb0
    rw [hb, parallelEmbed_zero] at hv; dsimp only at hv; omega
  · have hb : b = term1 r := Fin.ext hb1
    rw [hb, parallelEmbed_one] at hv; dsimp only at hv; omega

private lemma parallelEmbed_internal_inj {k r : ℕ} {i₁ i₂ : Fin k} {x₁ x₂ : Fin (r + 2)}
    (hx₁ : 2 ≤ x₁.val) (hx₂ : 2 ≤ x₂.val)
    (heq : parallelEmbed k r i₁ x₁ = parallelEmbed k r i₂ x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  have hv := congrArg Fin.val heq
  rw [parallelEmbed_val_ge_two hx₁, parallelEmbed_val_ge_two hx₂] at hv
  have h1 : i₁.val * r + (x₁.val - 2) = i₂.val * r + (x₂.val - 2) := by omega
  have hr : 0 < r := by omega
  have hdiv : i₁.val = i₂.val := by
    have ha : (i₁.val * r + (x₁.val - 2)) / r = i₁.val := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
    have hb : (i₂.val * r + (x₂.val - 2)) / r = i₂.val := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
    rw [← ha, ← hb, h1]
  exact ⟨Fin.ext hdiv, Fin.ext (by rw [hdiv] at h1; omega)⟩

private lemma parallel_edge_has_internal {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) {x y : Fin (r + 2)} (hxy : H.Adj x y) :
    2 ≤ x.val ∨ 2 ≤ y.val := by
  by_contra h
  push Not at h
  have hx : x = term0 r ∨ x = term1 r := by
    rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hy : y = term0 r ∨ y = term1 r := by
    rcases (show y.val = 0 ∨ y.val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact H.loopless.irrefl _ hxy
  · exact h01 hxy
  · exact h01 hxy.symm
  · exact H.loopless.irrefl _ hxy

private lemma parallel_edge_unique_copy {k r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r))
    {i₁ i₂ : Fin k} {x₁ y₁ x₂ y₂ : Fin (r + 2)}
    (h1 : H.Adj x₁ y₁) (h2 : H.Adj x₂ y₂)
    (heq : s(parallelEmbed k r i₁ x₁, parallelEmbed k r i₁ y₁) =
           s(parallelEmbed k r i₂ x₂, parallelEmbed k r i₂ y₂)) :
    i₁ = i₂ ∧ s(x₁, y₁) = s(x₂, y₂) := by
  have hi_eq : ∀ {a b : Fin (r + 2)}, 2 ≤ a.val →
      parallelEmbed k r i₁ a = parallelEmbed k r i₂ b → i₁ = i₂ ∧ a = b := fun ha hEq =>
    parallelEmbed_internal_inj ha (parallelEmbed_ge_two_of_eq ha hEq) hEq
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases parallel_edge_has_internal h01 h1 with hx1 | hy1
    · obtain ⟨hi, rfl⟩ := hi_eq hx1 hx
      subst hi
      have hye := (parallelEmbed k r i₁).injective hy
      exact ⟨rfl, by rw [hye]⟩
    · obtain ⟨hi, rfl⟩ := hi_eq hy1 hy
      subst hi
      have hxe := (parallelEmbed k r i₁).injective hx
      exact ⟨rfl, by rw [hxe]⟩
  · rcases parallel_edge_has_internal h01 h1 with hx1 | hy1
    · obtain ⟨hi, rfl⟩ := hi_eq hx1 hx
      subst hi
      have hye := (parallelEmbed k r i₁).injective hy
      exact ⟨rfl, by rw [hye, Sym2.eq_swap]⟩
    · obtain ⟨hi, rfl⟩ := hi_eq hy1 hy
      subst hi
      have hxe := (parallelEmbed k r i₁).injective hx
      exact ⟨rfl, by rw [hxe, Sym2.eq_swap]⟩

/-- Exact edge count of `H^{∥k}` when `¬ H.Adj 0 1`. -/
theorem parallelPower_edgeSet_ncard {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) (k : ℕ) :
    (parallelPower H k).edgeSet.ncard = k * H.edgeSet.ncard := by
  let S : Set (Fin k × Sym2 (Fin (r + 2))) := Set.univ ×ˢ H.edgeSet
  let f : Fin k × Sym2 (Fin (r + 2)) → Sym2 (Fin (2 + k * r)) :=
    fun p => Sym2.map (parallelEmbed k r p.1) p.2
  have hS : S.ncard = k * H.edgeSet.ncard := by
    change (Set.univ ×ˢ H.edgeSet).ncard = _
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hS]
  symm
  refine Set.ncard_congr (fun p _ => f p) ?_ ?_ ?_
  · rintro ⟨i, e⟩ ⟨_, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      exact (mem_edgeSet _).mpr ⟨i, x, y, rfl, rfl, (mem_edgeSet H).mp he⟩
  · rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ ⟨_, he₁⟩ ⟨_, he₂⟩ hfeq
    revert he₁ he₂ hfeq
    refine Sym2.ind (fun x₁ y₁ => ?_) e₁
    refine Sym2.ind (fun x₂ y₂ => ?_) e₂
    intro he₁ he₂ hfeq
    obtain ⟨hi, he⟩ := parallel_edge_unique_copy h01
      ((mem_edgeSet H).mp he₁) ((mem_edgeSet H).mp he₂) hfeq
    exact Prod.ext hi he
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, x, y, rfl, rfl, hadj⟩ := (mem_edgeSet _).mp he
      exact ⟨(i, s(x, y)), ⟨trivial, (mem_edgeSet H).mpr hadj⟩, rfl⟩

/-- The spine `01` is absent from `H^{∥k}` when `¬ H.Adj 0 1`. -/
private lemma parallelPower_not_adj_zero_one {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) (k : ℕ) :
    ¬ (parallelPower H k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rintro ⟨i, x, y, hx, hy, hadj⟩
  have hx0 : x = term0 r := by
    apply (parallelEmbed k r i).injective
    rw [← hx]; rfl
  have hy1 : y = term1 r := by
    apply (parallelEmbed k r i).injective
    rw [← hy]; rfl
  exact h01 (hx0 ▸ hy1 ▸ hadj)

/-- Exact edge count of `H^{∥k} + 01` when `¬ H.Adj 0 1`. -/
theorem spinedParallelPower_edgeSet_ncard {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) (k : ℕ) :
    (spinedParallelPower H k).edgeSet.ncard = k * H.edgeSet.ncard + 1 := by
  unfold spinedParallelPower
  have hne : (⟨0, by omega⟩ : Fin (2 + k * r)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hnotmem : s((⟨0, by omega⟩ : Fin (2 + k * r)), ⟨1, by omega⟩) ∉ (parallelPower H k).edgeSet := by
    intro hm
    exact parallelPower_not_adj_zero_one h01 k ((mem_edgeSet _).mp hm)
  have hset : (parallelPower H k ⊔ SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨1, by omega⟩)}).edgeSet =
      insert s((⟨0, by omega⟩ : Fin (2 + k * r)), ⟨1, by omega⟩) (parallelPower H k).edgeSet := by
    ext e
    simp only [edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simp [Sym2.mk_isDiag_iff]⟩
      · exact Or.inl h
  rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _), parallelPower_edgeSet_ncard h01 k]

/-- Pull back a subgraph `A ≤ parallelPower H k` to copy `i : Fin k`. -/
private def restrictCopy {r k : ℕ} (H : SimpleGraph (Fin (r + 2)))
    (A : SimpleGraph (Fin (2 + k * r))) (i : Fin k) : SimpleGraph (Fin (r + 2)) where
  Adj x y := H.Adj x y ∧ A.Adj (parallelEmbed k r i x) (parallelEmbed k r i y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

/-- Assemble a `k`-tuple of subgraphs `f : Fin k → SimpleGraph (Fin (r + 2))` into `parallelPower H k`. -/
private def assembleParallel {r k : ℕ} (f : Fin k → SimpleGraph (Fin (r + 2))) :
    SimpleGraph (Fin (2 + k * r)) where
  Adj u v := ∃ (i : Fin k) (x y : Fin (r + 2)),
    u = parallelEmbed k r i x ∧ v = parallelEmbed k r i y ∧ (f i).Adj x y
  symm := ⟨fun _ _ => by
    rintro ⟨i, x, y, rfl, rfl, h⟩
    exact ⟨i, y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨i, x, y, hx, hy, h⟩
    have hxy : x = y := (parallelEmbed k r i).injective (hx.symm.trans hy)
    exact (f i).loopless.irrefl x (hxy ▸ h)⟩

private lemma restrictCopy_assembleParallel {r k : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r))
    (f : Fin k → SimpleGraph (Fin (r + 2))) (hf : ∀ i, f i ≤ H) (i : Fin k) :
    restrictCopy H (assembleParallel f) i = f i := by
  ext x y
  constructor
  · rintro ⟨hHxy, j, a, b, ha, hb, hab⟩
    have heq : s(parallelEmbed k r i x, parallelEmbed k r i y) =
               s(parallelEmbed k r j a, parallelEmbed k r j b) := by rw [ha, hb]
    obtain ⟨rfl, hxy⟩ := parallel_edge_unique_copy h01 hHxy (hf j hab) heq
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · intro h
    exact ⟨hf i h, i, x, y, rfl, rfl, h⟩

private lemma assembleParallel_restrictCopy {r k : ℕ} {H : SimpleGraph (Fin (r + 2))}
    {A : SimpleGraph (Fin (2 + k * r))} (hA : A ≤ parallelPower H k) :
    assembleParallel (restrictCopy H A) = A := by
  ext u v
  constructor
  · rintro ⟨i, x, y, rfl, rfl, _, hAxy⟩
    exact hAxy
  · intro hAuv
    obtain ⟨i, x, y, rfl, rfl, hHxy⟩ := hA hAuv
    exact ⟨i, x, y, rfl, rfl, hHxy, hAuv⟩

private lemma walk_in_copy_of_parallel {r k : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (_h01 : ¬ H.Adj (term0 r) (term1 r))
    {f : Fin k → SimpleGraph (Fin (r + 2))} (_hf : ∀ i, f i ≤ H)
    {u v : Fin (2 + k * r)} (q : (assembleParallel f).Walk u v) (hv : v.val < 2) :
    ∀ (i : Fin k) (x : Fin (r + 2)), 2 ≤ x.val → u = parallelEmbed k r i x →
      (f i).Reachable (term0 r) x ∨ (f i).Reachable (term1 r) x := by
  induction q with
  | nil =>
    intro i x hx hu
    have hval := congrArg Fin.val hu
    rw [parallelEmbed_val_ge_two hx] at hval
    omega
  | @cons a b c hadj q' ih =>
    intro i x hx hu
    subst hu
    obtain ⟨j, x', y', hx', hy', hxy'⟩ := hadj
    have hge_x' : 2 ≤ x'.val := parallelEmbed_ge_two_of_eq hx hx'
    obtain ⟨rfl, rfl⟩ := parallelEmbed_internal_inj hx hge_x' hx'
    by_cases hy2 : 2 ≤ y'.val
    · rcases ih hv i y' hy2 hy' with h0 | h1
      · exact Or.inl (h0.trans hxy'.symm.reachable)
      · exact Or.inr (h1.trans hxy'.symm.reachable)
    · rcases (show y'.val = 0 ∨ y'.val = 1 by omega) with h0 | h1
      · have hy0 : y' = term0 r := Fin.ext h0
        exact Or.inl ((hy0 ▸ hxy'.symm).reachable)
      · have hy1 : y' = term1 r := Fin.ext h1
        exact Or.inr ((hy1 ▸ hxy'.symm).reachable)

private lemma parallel_connected_iff {r k : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r))
    {f : Fin k → SimpleGraph (Fin (r + 2))} (hf : ∀ i, f i ≤ H) :
    (assembleParallel f).Connected ↔
      (∀ i : Fin k, TouchesTwo (f i)) ∧ ∃ i : Fin k, (f i).Reachable (term0 r) (term1 r) := by
  let A := assembleParallel f
  have hlift : ∀ (i : Fin k) {x y : Fin (r + 2)},
      (f i).Reachable x y → A.Reachable (parallelEmbed k r i x) (parallelEmbed k r i y) := by
    intro i x y ⟨q⟩
    induction q with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      exact (show A.Adj _ _ from ⟨i, _, _, rfl, rfl, hadj⟩).reachable.trans ih
  constructor
  · intro hc
    constructor
    · intro i x
      by_cases hx : 2 ≤ x.val
      · obtain ⟨q⟩ := hc (parallelEmbed k r i x) ⟨0, by omega⟩
        exact walk_in_copy_of_parallel h01 hf q (by dsimp only; omega) i x hx rfl
      · rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
        · have hx0 : x = term0 r := Fin.ext h0
          rw [hx0]; exact Or.inl (Reachable.refl _)
        · have hx1 : x = term1 r := Fin.ext h1
          rw [hx1]; exact Or.inr (Reachable.refl _)
    · by_contra hnone
      push Not at hnone
      let P : Fin (2 + k * r) → Prop := fun v =>
        if h0 : v.val = 0 then True
        else if h1 : v.val = 1 then False
        else ∃ (i : Fin k) (x : Fin (r + 2)),
          v = parallelEmbed k r i x ∧ (f i).Reachable (term0 r) x
      have hP0 : P ⟨0, by omega⟩ := by simp [P]
      have hP1 : ¬ P ⟨1, by omega⟩ := by simp [P]
      have hP_emb : ∀ (i : Fin k) (x : Fin (r + 2)),
          P (parallelEmbed k r i x) ↔ (f i).Reachable (term0 r) x := by
        intro i x
        by_cases hx0 : x.val = 0
        · have hx : x = term0 r := Fin.ext hx0
          subst hx; rw [parallelEmbed_zero]; simp [P]
        · by_cases hx1 : x.val = 1
          · have hx : x = term1 r := Fin.ext hx1
            subst hx
            have hne01 : ¬ (f i).Reachable (term0 r) (term1 r) := hnone i
            rw [parallelEmbed_one]; simp [P, hne01]
          · have hx2 : 2 ≤ x.val := by omega
            have hv := parallelEmbed_val_ge_two (k := k) (r := r) (i := i) hx2
            have hv0 : (parallelEmbed k r i x).val ≠ 0 := by omega
            have hv1 : (parallelEmbed k r i x).val ≠ 1 := by omega
            simp only [P, hv0, hv1, ↓reduceDIte]
            constructor
            · rintro ⟨j, y, heq, hreach⟩
              have hy2 : 2 ≤ y.val := parallelEmbed_ge_two_of_eq hx2 heq
              obtain ⟨rfl, rfl⟩ := parallelEmbed_internal_inj hx2 hy2 heq
              exact hreach
            · intro hr
              exact ⟨i, x, rfl, hr⟩
      have hinv : ∀ u v, A.Adj u v → (P u ↔ P v) := by
        rintro u v ⟨i, x, y, rfl, rfl, hxy⟩
        rw [hP_emb i x, hP_emb i y]
        exact ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
      have hreach01 : A.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := hc _ _
      obtain ⟨q⟩ := hreach01
      have hprop : ∀ {a b : Fin (2 + k * r)}, A.Walk a b → (P a ↔ P b) := by
        intro a b w
        induction w with
        | nil => exact Iff.rfl
        | cons hadj _ ih => exact (hinv _ _ hadj).trans ih
      exact hP1 ((hprop q).mp hP0)
  · rintro ⟨htouch, i₀, h01_reach⟩
    have : Nonempty (Fin (2 + k * r)) := ⟨⟨0, by omega⟩⟩
    have h01A : A.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have := hlift i₀ h01_reach
      simpa [parallelEmbed, term0, term1] using this
    have hall0 : ∀ v : Fin (2 + k * r), A.Reachable ⟨0, by omega⟩ v := by
      intro v
      by_cases hv0 : v.val = 0
      · have hveq : v = ⟨0, by omega⟩ := Fin.ext hv0
        rw [hveq]
      · by_cases hv1 : v.val = 1
        · have hveq : v = ⟨1, by omega⟩ := Fin.ext hv1
          rw [hveq]; exact h01A
        · have hr : 0 < r := by
            by_contra hr0
            have hr_eq : r = 0 := by omega
            have hvlt : v.val < 2 + k * r := v.isLt
            have hkr : k * r = 0 := by rw [hr_eq, mul_zero]
            omega
          let i : Fin k := ⟨(v.val - 2) / r, by
            have hsub : v.val - 2 < k * r := by have := v.isLt; omega
            exact (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hsub)⟩
          let x : Fin (r + 2) := ⟨2 + (v.val - 2) % r, by
            have := Nat.mod_lt (v.val - 2) hr; omega⟩
          have hv_eq : parallelEmbed k r i x = v := by
            apply Fin.ext
            rw [parallelEmbed_val_ge_two (by dsimp only [x]; omega)]
            dsimp only [i, x]
            have hdiv := Nat.div_add_mod (v.val - 2) r
            have : (v.val - 2) / r * r + (v.val - 2) % r = v.val - 2 := by
              rw [mul_comm]; exact hdiv
            omega
          rw [← hv_eq]
          rcases htouch i x with h0 | h1
          · simpa [parallelEmbed, term0] using hlift i h0
          · exact h01A.trans (by simpa [parallelEmbed, term1] using hlift i h1)
    exact ⟨fun u v => (hall0 u).symm.trans (hall0 v)⟩

/-- Exact connected spanning subgraph count of `H^{∥k}`:
`C(H^{∥k}) + B(H)^k = Y(H)^k`. -/
theorem parallelPower_connectingCount {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) (k : ℕ) :
    connectingCount (parallelPower H k) + sepCountTwo H ^ k = touchCountTwo H ^ k := by
  let Yset : Set (SimpleGraph (Fin (r + 2))) := {A | A ≤ H ∧ TouchesTwo A}
  let Bset : Set (SimpleGraph (Fin (r + 2))) :=
    {A | A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 r) (term1 r)}
  let AllTouch : Set (Fin k → SimpleGraph (Fin (r + 2))) := {f | ∀ i, f i ∈ Yset}
  let AllSep : Set (Fin k → SimpleGraph (Fin (r + 2))) := {f | ∀ i, f i ∈ Bset}
  let Good : Set (Fin k → SimpleGraph (Fin (r + 2))) :=
    {f | (∀ i, f i ∈ Yset) ∧ ∃ i, (f i).Reachable (term0 r) (term1 r)}
  have hYcard : AllTouch.ncard = touchCountTwo H ^ k := by
    have hfin : AllTouch.ncard = (Fintype.piFinset fun _ : Fin k => Yset.toFinset).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext f
      simp [AllTouch, Yset]
    rw [hfin, Fintype.card_piFinset]
    simp [touchCountTwo, Yset, Set.ncard_eq_toFinset_card']
  have hBcard : AllSep.ncard = sepCountTwo H ^ k := by
    have hfin : AllSep.ncard = (Fintype.piFinset fun _ : Fin k => Bset.toFinset).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext f
      simp [AllSep, Bset]
    rw [hfin, Fintype.card_piFinset]
    simp [sepCountTwo, Bset, Set.ncard_eq_toFinset_card']
  have hCcard : connectingCount (parallelPower H k) = Good.ncard := by
    unfold connectingCount
    refine Set.ncard_congr (fun A _ => restrictCopy H A) ?_ ?_ ?_
    · intro A ⟨hAle, hAconn⟩
      have hrec := assembleParallel_restrictCopy hAle
      have hrf : ∀ i, restrictCopy H A i ≤ H := fun i _ _ h => h.1
      rw [← hrec] at hAconn
      obtain ⟨ht, hex⟩ := (parallel_connected_iff h01 hrf).mp hAconn
      exact ⟨fun i => ⟨hrf i, ht i⟩, hex⟩
    · rintro A₁ A₂ ⟨h1le, _⟩ ⟨h2le, _⟩ heq
      rw [← assembleParallel_restrictCopy h1le, ← assembleParallel_restrictCopy h2le, heq]
    · intro f ⟨hfY, hfex⟩
      have hfle : ∀ i, f i ≤ H := fun i => (hfY i).1
      refine ⟨assembleParallel f, ⟨?_, (parallel_connected_iff h01 hfle).mpr ⟨fun i => (hfY i).2, hfex⟩⟩, ?_⟩
      · rintro u v ⟨i, x, y, rfl, rfl, hxy⟩
        exact ⟨i, x, y, rfl, rfl, hfle i hxy⟩
      · funext i
        exact restrictCopy_assembleParallel h01 f hfle i
  have hunion : AllTouch = Good ∪ AllSep := by
    ext f
    simp only [Set.mem_union, Set.mem_ofPred_eq, AllTouch, Good, AllSep, Yset, Bset]
    constructor
    · intro hf
      by_cases hex : ∃ i, (f i).Reachable (term0 r) (term1 r)
      · exact Or.inl ⟨hf, hex⟩
      · push Not at hex
        exact Or.inr fun i => ⟨(hf i).1, (hf i).2, hex i⟩
    · rintro (⟨hf, _⟩ | hf)
      · exact hf
      · exact fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hdisj : Disjoint Good AllSep := by
    rw [Set.disjoint_left]
    rintro f ⟨_, i, hr⟩ hsep
    exact (hsep i).2.2 hr
  rw [hCcard, ← hBcard, ← hYcard, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Exact connected spanning subgraph count of `H^{∥k} + 01`:
`C(H^{∥k} + 01) + B(H)^k = 2 * Y(H)^k`. -/
theorem spinedParallelPower_connectingCount {r : ℕ} {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) (k : ℕ) :
    connectingCount (spinedParallelPower H k) + sepCountTwo H ^ k = 2 * touchCountTwo H ^ k := by
  let e01 : Sym2 (Fin (2 + k * r)) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  let S0 := {A : SimpleGraph (Fin (2 + k * r)) |
    A ≤ spinedParallelPower H k ∧ A.Connected ∧ e01 ∉ A.edgeSet}
  let S1 := {A : SimpleGraph (Fin (2 + k * r)) |
    A ≤ spinedParallelPower H k ∧ A.Connected ∧ e01 ∈ A.edgeSet}
  have hsplit : connectingCount (spinedParallelPower H k) = S0.ncard + S1.ncard := by
    unfold connectingCount
    have hunion : {A | A ≤ spinedParallelPower H k ∧ A.Connected} = S0 ∪ S1 := by
      ext A; simp only [Set.mem_union, Set.mem_ofPred_eq, S0, S1]; tauto
    have hdisj : Disjoint S0 S1 := by
      rw [Set.disjoint_left]; intro A h0 h1; exact h0.2.2 h1.2.2
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hS0 : S0.ncard = connectingCount (parallelPower H k) := by
    unfold connectingCount
    congr 1
    ext A
    simp only [Set.mem_ofPred_eq, S0]
    constructor
    · rintro ⟨hAle, hAc, hne⟩
      refine ⟨fun u v huv => ?_, hAc⟩
      rcases hAle huv with h1 | h2
      · exact h1
      · have heq : s(u, v) = e01 := h2.1
        exact False.elim (hne (heq ▸ (mem_edgeSet A).mpr huv))
    · rintro ⟨hAle, hAc⟩
      refine ⟨le_trans hAle le_sup_left, hAc, fun hmem => ?_⟩
      exact parallelPower_not_adj_zero_one h01 k (hAle ((mem_edgeSet A).mp hmem))
  let Yset : Set (SimpleGraph (Fin (r + 2))) := {A | A ≤ H ∧ TouchesTwo A}
  let AllTouch : Set (Fin k → SimpleGraph (Fin (r + 2))) := {f | ∀ i, f i ∈ Yset}
  have hYcard : AllTouch.ncard = touchCountTwo H ^ k := by
    have hfin : AllTouch.ncard = (Fintype.piFinset fun _ : Fin k => Yset.toFinset).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext f; simp [AllTouch, Yset]
    rw [hfin, Fintype.card_piFinset]
    simp [touchCountTwo, Yset, Set.ncard_eq_toFinset_card']
  have hS1 : S1.ncard = AllTouch.ncard := by
    let spine := SimpleGraph.fromEdgeSet ({e01} : Set (Sym2 (Fin (2 + k * r))))
    have hne01 : (⟨0, by omega⟩ : Fin (2 + k * r)) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hspine_adj : spine.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := ⟨rfl, hne01⟩
    have hdel_le : ∀ {A : SimpleGraph (Fin (2 + k * r))},
        A ≤ spinedParallelPower H k → A.deleteEdges {e01} ≤ parallelPower H k := by
      intro A hAle u v huv
      obtain ⟨hAuv, hne⟩ := deleteEdges_adj.mp huv
      rcases hAle hAuv with h1 | h2
      · exact h1
      · exact False.elim (hne h2.1)
    refine Set.ncard_congr (fun A _ => restrictCopy H (A.deleteEdges {e01})) ?_ ?_ ?_
    · intro A ⟨hAle, hAc, _⟩ i
      have hrf : ∀ j, restrictCopy H (A.deleteEdges {e01}) j ≤ H := fun j _ _ h => h.1
      refine ⟨hrf i, fun x => ?_⟩
      by_cases hx : 2 ≤ x.val
      · obtain ⟨q⟩ := hAc (parallelEmbed k r i x) ⟨0, by omega⟩
        -- Walk q avoids e01 until reaching {0, 1}, so its prefix lies in assembleParallel (restrictCopy H (A.deleteEdges {e01}))
        have hstep : ∀ {u v : Fin (2 + k * r)} (w : A.Walk u v), v.val < 2 →
            ∀ (j : Fin k) (y : Fin (r + 2)), 2 ≤ y.val → u = parallelEmbed k r j y →
              (restrictCopy H (A.deleteEdges {e01}) j).Reachable (term0 r) y ∨
              (restrictCopy H (A.deleteEdges {e01}) j).Reachable (term1 r) y := by
          intro u v w
          induction w with
          | nil =>
            intro hv j y hy hu
            have := congrArg Fin.val hu
            rw [parallelEmbed_val_ge_two hy] at this; omega
          | @cons a b c hadj q' ih =>
            intro hv j y hy hu
            subst hu
            have hne_e01 : s(parallelEmbed k r j y, b) ≠ e01 := by
              intro hEq
              have hval := parallelEmbed_val_ge_two (k := k) (r := r) (i := j) hy
              rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h1, _⟩
              · have h0v := congrArg Fin.val h0; dsimp only at h0v; omega
              · have h1v := congrArg Fin.val h1; dsimp only at h1v; omega
            have hdel : (A.deleteEdges {e01}).Adj (parallelEmbed k r j y) b :=
              deleteEdges_adj.mpr ⟨hadj, by simpa using hne_e01⟩
            obtain ⟨j', y', z', hy', hz', hH⟩ := hdel_le hAle hdel
            have hge_y' : 2 ≤ y'.val := parallelEmbed_ge_two_of_eq hy hy'
            obtain ⟨rfl, rfl⟩ := parallelEmbed_internal_inj hy hge_y' hy'
            have hR : (restrictCopy H (A.deleteEdges {e01}) j).Adj y z' :=
              ⟨hH, hz' ▸ hdel⟩
            by_cases hz2 : 2 ≤ z'.val
            · rcases ih hv j z' hz2 hz' with h0 | h1
              · exact Or.inl (h0.trans hR.symm.reachable)
              · exact Or.inr (h1.trans hR.symm.reachable)
            · rcases (show z'.val = 0 ∨ z'.val = 1 by omega) with h0 | h1
              · have hz0 : z' = term0 r := Fin.ext h0
                exact Or.inl ((hz0 ▸ hR.symm).reachable)
              · have hz1 : z' = term1 r := Fin.ext h1
                exact Or.inr ((hz1 ▸ hR.symm).reachable)
        exact hstep q (by dsimp only; omega) i x hx rfl
      · rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
        · have hx0 : x = term0 r := Fin.ext h0
          rw [hx0]; exact Or.inl (Reachable.refl _)
        · have hx1 : x = term1 r := Fin.ext h1
          rw [hx1]; exact Or.inr (Reachable.refl _)
    · rintro A₁ A₂ ⟨h1le, _, h1e⟩ ⟨h2le, _, h2e⟩ heq
      have hd1 := assembleParallel_restrictCopy (hdel_le h1le)
      have hd2 := assembleParallel_restrictCopy (hdel_le h2le)
      have hdeq : A₁.deleteEdges {e01} = A₂.deleteEdges {e01} := by rw [← hd1, ← hd2, heq]
      apply SimpleGraph.edgeSet_injective
      ext e
      by_cases he : e = e01
      · subst he; exact ⟨fun _ => h2e, fun _ => h1e⟩
      · have hmem : ∀ A : SimpleGraph (Fin (2 + k * r)),
            e ∈ (A.deleteEdges {e01}).edgeSet ↔ e ∈ A.edgeSet := by
          intro A; rw [edgeSet_deleteEdges]; simp [he]
        rw [← hmem A₁, ← hmem A₂, hdeq]
    · intro f hf
      have hfle : ∀ i, f i ≤ H := fun i => (hf i).1
      let A := assembleParallel f ⊔ spine
      have hAle : A ≤ spinedParallelPower H k := by
        refine sup_le (le_trans ?_ le_sup_left) le_sup_right
        rintro u v ⟨i, x, y, rfl, rfl, hxy⟩
        exact ⟨i, x, y, rfl, rfl, hfle i hxy⟩
      have he01A : e01 ∈ A.edgeSet := (mem_edgeSet A).mpr (Or.inr hspine_adj)
      have hAc : A.Connected := by
        have : Nonempty (Fin (2 + k * r)) := ⟨⟨0, by omega⟩⟩
        have h01A : A.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          (show A.Adj _ _ from Or.inr hspine_adj).reachable
        have hlift : ∀ (i : Fin k) {x y : Fin (r + 2)},
            (f i).Reachable x y → A.Reachable (parallelEmbed k r i x) (parallelEmbed k r i y) := by
          intro i x y ⟨q⟩
          induction q with
          | nil => exact Reachable.refl _
          | cons hadj _ ih =>
            exact (show A.Adj _ _ from Or.inl ⟨i, _, _, rfl, rfl, hadj⟩).reachable.trans ih
        have hall0 : ∀ v : Fin (2 + k * r), A.Reachable ⟨0, by omega⟩ v := by
          intro v
          by_cases hv0 : v.val = 0
          · have hveq : v = ⟨0, by omega⟩ := Fin.ext hv0
            rw [hveq]
          · by_cases hv1 : v.val = 1
            · have hveq : v = ⟨1, by omega⟩ := Fin.ext hv1
              rw [hveq]; exact h01A
            · have hr : 0 < r := by
                by_contra hr0
                have hr_eq : r = 0 := by omega
                have hlt : v.val < 2 + k * r := v.isLt
                have hkr : k * r = 0 := by rw [hr_eq, mul_zero]
                omega
              let i : Fin k := ⟨(v.val - 2) / r,
                (Nat.div_lt_iff_lt_mul hr).mpr (by
                  have hsub : v.val - 2 < k * r := by have := v.isLt; omega
                  simpa [mul_comm] using hsub)⟩
              let x : Fin (r + 2) := ⟨2 + (v.val - 2) % r, by have := Nat.mod_lt (v.val - 2) hr; omega⟩
              have hv_eq : parallelEmbed k r i x = v := by
                apply Fin.ext
                rw [parallelEmbed_val_ge_two (by dsimp only [x]; omega)]
                dsimp only [i, x]
                have hdiv := Nat.div_add_mod (v.val - 2) r
                have : (v.val - 2) / r * r + (v.val - 2) % r = v.val - 2 := by rw [mul_comm]; exact hdiv
                omega
              rw [← hv_eq]
              rcases (hf i).2 x with h0 | h1
              · simpa [parallelEmbed, term0] using hlift i h0
              · exact h01A.trans (by simpa [parallelEmbed, term1] using hlift i h1)
        exact ⟨fun u v => (hall0 u).symm.trans (hall0 v)⟩
      have hdel_eq : A.deleteEdges {e01} = assembleParallel f := by
        apply SimpleGraph.edgeSet_injective
        ext e
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        dsimp only [A]
        rw [edgeSet_sup, Set.mem_union]
        constructor
        · rintro ⟨h1 | h2, hne⟩
          · exact h1
          · rw [edgeSet_fromEdgeSet] at h2; exact False.elim (hne h2.1)
        · intro he
          refine ⟨Or.inl he, fun heq => ?_⟩
          rw [heq] at he
          have : (parallelPower H k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            obtain ⟨i, x, y, hx, hy, hxy⟩ := (mem_edgeSet _).mp he
            exact ⟨i, x, y, hx, hy, hfle i hxy⟩
          exact parallelPower_not_adj_zero_one h01 k this
      refine ⟨A, ⟨hAle, hAc, he01A⟩, ?_⟩
      funext i
      rw [hdel_eq]
      exact restrictCopy_assembleParallel h01 f hfle i
  have hp := parallelPower_connectingCount h01 k
  rw [hsplit, hS0, hS1, hYcard]
  omega

/-- Universal Parallel-Book Exclusion: for EVERY `r ≥ 1`, EVERY 2-terminal graph
`H : SimpleGraph (Fin (r + 2))` with `¬ H.Adj 0 1`, and EVERY `k ≥ 3`,
the `k`-fold parallel book `H^{∥k}` is NEVER half-connected. -/
theorem parallelPower_not_half {r : ℕ} (hr : 1 ≤ r) {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsHalfConnected (parallelPower H k) := by
  intro hhalf
  unfold IsHalfConnected at hhalf
  rw [parallelPower_edgeSet_ncard h01 k] at hhalf
  have hcnt := parallelPower_connectingCount h01 k
  have hsub : connectingCount (parallelPower H k) = touchCountTwo H ^ k - sepCountTwo H ^ k := by omega
  rw [hsub] at hhalf
  have hBY : sepCountTwo H ≤ touchCountTwo H := by
    rw [touchCountTwo_eq_add_sep]; omega
  have hYm := touchCountTwo_lt_two_pow hr H
  obtain ⟨hk2, _, _⟩ := parallel_diophantine hBY hYm (by omega) hhalf
  omega

/-- Exact characterization of `k = 2` parallel doubles `H ∥ H`:
`H ∥ H` is half-connected if and only if `Y(H) / 2^|E(H)| = 3/4` and `B(H) / 2^|E(H)| = 1/4`. -/
theorem parallelPower_two_half_iff {r : ℕ} (hr : 1 ≤ r) {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) :
    IsHalfConnected (parallelPower H 2) ↔
      4 * touchCountTwo H = 3 * 2 ^ H.edgeSet.ncard ∧
      4 * sepCountTwo H = 2 ^ H.edgeSet.ncard := by
  have hcnt := parallelPower_connectingCount h01 2
  have hedge := parallelPower_edgeSet_ncard h01 2
  have hBY : sepCountTwo H ≤ touchCountTwo H := by
    rw [touchCountTwo_eq_add_sep]; omega
  constructor
  · intro hhalf
    unfold IsHalfConnected at hhalf
    rw [hedge] at hhalf
    have hsub : connectingCount (parallelPower H 2) = touchCountTwo H ^ 2 - sepCountTwo H ^ 2 := by omega
    rw [hsub] at hhalf
    obtain ⟨_, hY, hB⟩ := parallel_diophantine hBY (touchCountTwo_lt_two_pow hr H) le_rfl hhalf
    exact ⟨hY, hB⟩
  · rintro ⟨hY, hB⟩
    unfold IsHalfConnected
    rw [hedge]
    have hpow : 2 ^ (2 * H.edgeSet.ncard) = (2 ^ H.edgeSet.ncard) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow]
    have h16 : 16 * (2 * connectingCount (parallelPower H 2)) = 16 * (2 ^ H.edgeSet.ncard) ^ 2 := by
      have hsq : 16 * (connectingCount (parallelPower H 2) + sepCountTwo H ^ 2) =
          16 * touchCountTwo H ^ 2 := by rw [hcnt]
      have h1 : 16 * touchCountTwo H ^ 2 = (4 * touchCountTwo H) ^ 2 := by ring
      have h2 : 16 * sepCountTwo H ^ 2 = (4 * sepCountTwo H) ^ 2 := by ring
      nlinarith [hY, hB, h1, h2, hsq]
    omega

/-- Universal Spined Parallel-Book Exclusion: for EVERY `r ≥ 1`, EVERY 2-terminal graph
`H : SimpleGraph (Fin (r + 2))` with `¬ H.Adj 0 1`, and EVERY `k ≥ 2`,
the spined `k`-fold parallel book `H^{∥k} + 01` is NEVER half-connected. -/
theorem spinedParallelPower_not_half {r : ℕ} (hr : 1 ≤ r) {H : SimpleGraph (Fin (r + 2))}
    (h01 : ¬ H.Adj (term0 r) (term1 r)) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsHalfConnected (spinedParallelPower H k) := by
  intro hhalf
  unfold IsHalfConnected at hhalf
  rw [spinedParallelPower_edgeSet_ncard h01 k] at hhalf
  have hcnt := spinedParallelPower_connectingCount h01 k
  have hsub : connectingCount (spinedParallelPower H k) = 2 * touchCountTwo H ^ k - sepCountTwo H ^ k := by omega
  rw [hsub, pow_succ'] at hhalf
  have heq : 2 * touchCountTwo H ^ k - sepCountTwo H ^ k = 2 ^ (k * H.edgeSet.ncard) := by omega
  have hBY : sepCountTwo H ≤ touchCountTwo H := by
    rw [touchCountTwo_eq_add_sep]; omega
  exact spined_parallel_diophantine hBY (touchCountTwo_lt_two_pow hr H) hk heq

/-! ### Part 3: General 2-terminal edge substitution `G[H]` (`edgeSub G H`) -/

/-- Oriented edge pairs `(u, v)` with `u < v` and `G.Adj u v`. -/
noncomputable def edgePairs {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

lemma edgePairs_card {N : ℕ} (G : SimpleGraph (Fin N)) :
    (edgePairs G).card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset (edgePairs G)]
  refine Set.ncard_congr (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    exact (mem_edgeSet G).mpr hmem.2
  · intro p₁ p₂ hp₁ hp₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.1
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact False.elim (lt_asymm h1 (ha ▸ hb ▸ h2))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := (mem_edgeSet G).mp he
      have hne : x ≠ y := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩), rfl⟩
      · exact ⟨(y, x), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩),
          Sym2.eq_swap⟩

/-- Enumeration of `edgePairs G` by `Fin (edgePairs G).card`. -/
noncomputable def edgeEquiv {N : ℕ} (G : SimpleGraph (Fin N)) :
    edgePairs G ≃ Fin (edgePairs G).card :=
  (edgePairs G).equivFin

/-- Smaller endpoint `end0 G i` of the `i`-th edge of `G`. -/
noncomputable def end0 {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) : Fin N :=
  ((edgeEquiv G).symm i).1.1

/-- Larger endpoint `end1 G i` of the `i`-th edge of `G`. -/
noncomputable def end1 {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) : Fin N :=
  ((edgeEquiv G).symm i).1.2

private lemma end0_lt_end1 {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) :
    end0 G i < end1 G i :=
  (Finset.mem_filter.mp ((edgeEquiv G).symm i).2).2.1

private lemma end0_adj_end1 {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) :
    G.Adj (end0 G i) (end1 G i) :=
  (Finset.mem_filter.mp ((edgeEquiv G).symm i).2).2.2

private lemma ends_sym2_inj {N : ℕ} (G : SimpleGraph (Fin N))
    {i₁ i₂ : Fin (edgePairs G).card}
    (heq : s(end0 G i₁, end1 G i₁) = s(end0 G i₂, end1 G i₂)) : i₁ = i₂ := by
  have h1 := end0_lt_end1 G i₁
  have h2 := end0_lt_end1 G i₂
  have hpair : (end0 G i₁, end1 G i₁) = (end0 G i₂, end1 G i₂) := by
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact False.elim (lt_asymm h1 (ha ▸ hb ▸ h2))
  exact (edgeEquiv G).symm.injective (Subtype.ext hpair)

/-- Embedding of the `i`-th copy of `H : SimpleGraph (Fin (r + 2))` onto edge `i` of `G`. -/
noncomputable def subEmbed {N : ℕ} (G : SimpleGraph (Fin N)) (r : ℕ)
    (i : Fin (edgePairs G).card) : Fin (r + 2) ↪ Fin (N + (edgePairs G).card * r) where
  toFun v :=
    if h0 : v.val = 0 then ⟨(end0 G i).val, by have := (end0 G i).isLt; omega⟩
    else if h1 : v.val = 1 then ⟨(end1 G i).val, by have := (end1 G i).isLt; omega⟩
    else ⟨N + i.val * r + (v.val - 2), by
      have hi : i.val + 1 ≤ (edgePairs G).card := i.isLt
      have hv : v.val - 2 < r := by omega
      have hmul : i.val * r + r ≤ (edgePairs G).card * r := by
        calc i.val * r + r = (i.val + 1) * r := by ring
          _ ≤ (edgePairs G).card * r := Nat.mul_le_mul_right r hi
      omega⟩
  inj' := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only at hval
    have hlt01 : (end0 G i).val < (end1 G i).val := end0_lt_end1 G i
    have h0lt : (end0 G i).val < N := (end0 G i).isLt
    have h1lt : (end1 G i).val < N := (end1 G i).isLt
    split_ifs at hval <;> (dsimp only at hval; exact Fin.ext (by omega))

private lemma subEmbed_zero {N r : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) :
    subEmbed G r i (term0 r) = ⟨(end0 G i).val, by have := (end0 G i).isLt; omega⟩ := by
  apply Fin.ext
  unfold subEmbed term0
  dsimp only [Function.Embedding.coeFn_mk]
  simp

private lemma subEmbed_one {N r : ℕ} (G : SimpleGraph (Fin N)) (i : Fin (edgePairs G).card) :
    subEmbed G r i (term1 r) = ⟨(end1 G i).val, by have := (end1 G i).isLt; omega⟩ := by
  apply Fin.ext
  unfold subEmbed term1
  dsimp only [Function.Embedding.coeFn_mk]
  simp

private lemma subEmbed_val_ge_two {N r : ℕ} (G : SimpleGraph (Fin N))
    {i : Fin (edgePairs G).card} {x : Fin (r + 2)} (hx : 2 ≤ x.val) :
    (subEmbed G r i x).val = N + i.val * r + (x.val - 2) := by
  change (if h0 : x.val = 0 then (⟨(end0 G i).val, _⟩ : Fin (N + (edgePairs G).card * r))
    else if h1 : x.val = 1 then ⟨(end1 G i).val, _⟩
    else ⟨N + i.val * r + (x.val - 2), _⟩).val = _
  rw [dif_neg (by omega), dif_neg (by omega)]

private lemma subEmbed_ge_two_of_eq {N r : ℕ} (G : SimpleGraph (Fin N))
    {i₁ i₂ : Fin (edgePairs G).card} {a b : Fin (r + 2)}
    (ha : 2 ≤ a.val) (heq : subEmbed G r i₁ a = subEmbed G r i₂ b) :
    2 ≤ b.val := by
  by_contra hlt
  have hv := congrArg Fin.val heq
  rw [subEmbed_val_ge_two G ha] at hv
  rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
  · have hb : b = term0 r := Fin.ext hb0
    rw [hb, subEmbed_zero] at hv; dsimp only at hv; have := (end0 G i₂).isLt; omega
  · have hb : b = term1 r := Fin.ext hb1
    rw [hb, subEmbed_one] at hv; dsimp only at hv; have := (end1 G i₂).isLt; omega

private lemma subEmbed_internal_inj {N r : ℕ} (G : SimpleGraph (Fin N))
    {i₁ i₂ : Fin (edgePairs G).card} {x₁ x₂ : Fin (r + 2)}
    (hx₁ : 2 ≤ x₁.val) (hx₂ : 2 ≤ x₂.val)
    (heq : subEmbed G r i₁ x₁ = subEmbed G r i₂ x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  have hv := congrArg Fin.val heq
  rw [subEmbed_val_ge_two G hx₁, subEmbed_val_ge_two G hx₂] at hv
  have h1 : i₁.val * r + (x₁.val - 2) = i₂.val * r + (x₂.val - 2) := by omega
  have hr : 0 < r := by omega
  have hdiv : i₁.val = i₂.val := by
    have ha : (i₁.val * r + (x₁.val - 2)) / r = i₁.val := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
    have hb : (i₂.val * r + (x₂.val - 2)) / r = i₂.val := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
    rw [← ha, ← hb, h1]
  exact ⟨Fin.ext hdiv, Fin.ext (by rw [hdiv] at h1; omega)⟩

private lemma sub_edge_unique_copy {N r : ℕ} (G : SimpleGraph (Fin N))
    {i₁ i₂ : Fin (edgePairs G).card} {x₁ y₁ x₂ y₂ : Fin (r + 2)}
    (hne₁ : x₁ ≠ y₁) (hne₂ : x₂ ≠ y₂)
    (heq : s(subEmbed G r i₁ x₁, subEmbed G r i₁ y₁) =
           s(subEmbed G r i₂ x₂, subEmbed G r i₂ y₂)) :
    i₁ = i₂ ∧ s(x₁, y₁) = s(x₂, y₂) := by
  have hi_int : ∀ {a b : Fin (r + 2)}, 2 ≤ a.val →
      subEmbed G r i₁ a = subEmbed G r i₂ b → i₁ = i₂ ∧ a = b := fun ha hEq =>
    subEmbed_internal_inj G ha (subEmbed_ge_two_of_eq G ha hEq) hEq
  by_cases hx1 : 2 ≤ x₁.val
  · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨hi, rfl⟩ := hi_int hx1 hx
      subst hi
      exact ⟨rfl, by rw [(subEmbed G r i₁).injective hy]⟩
    · obtain ⟨hi, rfl⟩ := hi_int hx1 hx
      subst hi
      exact ⟨rfl, by rw [(subEmbed G r i₁).injective hy, Sym2.eq_swap]⟩
  · by_cases hy1 : 2 ≤ y₁.val
    · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨hi, rfl⟩ := hi_int hy1 hy
        subst hi
        exact ⟨rfl, by rw [(subEmbed G r i₁).injective hx]⟩
      · obtain ⟨hi, rfl⟩ := hi_int hy1 hy
        subst hi
        exact ⟨rfl, by rw [(subEmbed G r i₁).injective hx, Sym2.eq_swap]⟩
    · -- Both x₁, y₁ < 2 and x₁ ≠ y₁, so {x₁, y₁} = {term0 r, term1 r}
      have hxy1 : (x₁ = term0 r ∧ y₁ = term1 r) ∨ (x₁ = term1 r ∧ y₁ = term0 r) := by
        have hne_val : x₁.val ≠ y₁.val := fun h => hne₁ (Fin.ext h)
        rcases (show x₁.val = 0 ∨ x₁.val = 1 by omega) with h0 | h1 <;>
          rcases (show y₁.val = 0 ∨ y₁.val = 1 by omega) with k0 | k1
        · omega
        · exact Or.inl ⟨Fin.ext h0, Fin.ext k1⟩
        · exact Or.inr ⟨Fin.ext h1, Fin.ext k0⟩
        · omega
      have hlt2 : ∀ {z : Fin (r + 2)}, (subEmbed G r i₂ z).val < N → z.val < 2 := by
        intro z hz
        by_contra hge
        have hval := subEmbed_val_ge_two G (i := i₂) (show 2 ≤ z.val by omega)
        omega
      have h1ltN : (subEmbed G r i₁ x₁).val < N ∧ (subEmbed G r i₁ y₁).val < N := by
        rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [subEmbed_zero, subEmbed_one]; exact ⟨(end0 G i₁).isLt, (end1 G i₁).isLt⟩
        · rw [subEmbed_one, subEmbed_zero]; exact ⟨(end1 G i₁).isLt, (end0 G i₁).isLt⟩
      have hx2 : x₂.val < 2 := by
        rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact hlt2 (hx ▸ h1ltN.1)
        · exact hlt2 (hy ▸ h1ltN.2)
      have hy2 : y₂.val < 2 := by
        rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨hx, _⟩
        · exact hlt2 (hy ▸ h1ltN.2)
        · exact hlt2 (hx ▸ h1ltN.1)
      have hxy2 : (x₂ = term0 r ∧ y₂ = term1 r) ∨ (x₂ = term1 r ∧ y₂ = term0 r) := by
        have hne_val : x₂.val ≠ y₂.val := fun h => hne₂ (Fin.ext h)
        rcases (show x₂.val = 0 ∨ x₂.val = 1 by omega) with h0 | h1 <;>
          rcases (show y₂.val = 0 ∨ y₂.val = 1 by omega) with k0 | k1
        · omega
        · exact Or.inl ⟨Fin.ext h0, Fin.ext k1⟩
        · exact Or.inr ⟨Fin.ext h1, Fin.ext k0⟩
        · omega
      have hs1 : s(x₁, y₁) = s(term0 r, term1 r) := by
        rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have hs2 : s(x₂, y₂) = s(term0 r, term1 r) := by
        rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have hsym_eq : s(end0 G i₁, end1 G i₁) = s(end0 G i₂, end1 G i₂) := by
        have hmap1 : s(subEmbed G r i₁ x₁, subEmbed G r i₁ y₁) =
            s((⟨(end0 G i₁).val, by have := (end0 G i₁).isLt; omega⟩ : Fin (N + (edgePairs G).card * r)),
              ⟨(end1 G i₁).val, by have := (end1 G i₁).isLt; omega⟩) := by
          rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [subEmbed_zero, subEmbed_one]
          · rw [subEmbed_one, subEmbed_zero, Sym2.eq_swap]
        have hmap2 : s(subEmbed G r i₂ x₂, subEmbed G r i₂ y₂) =
            s((⟨(end0 G i₂).val, by have := (end0 G i₂).isLt; omega⟩ : Fin (N + (edgePairs G).card * r)),
              ⟨(end1 G i₂).val, by have := (end1 G i₂).isLt; omega⟩) := by
          rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [subEmbed_zero, subEmbed_one]
          · rw [subEmbed_one, subEmbed_zero, Sym2.eq_swap]
        rw [hmap1, hmap2] at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : end0 G i₁ = end0 G i₂ := Fin.ext (congrArg (Fin.val : Fin (N + (edgePairs G).card * r) → ℕ) ha)
          have hb' : end1 G i₁ = end1 G i₂ := Fin.ext (congrArg (Fin.val : Fin (N + (edgePairs G).card * r) → ℕ) hb)
          rw [ha', hb']
        · have ha' : end0 G i₁ = end1 G i₂ := Fin.ext (congrArg (Fin.val : Fin (N + (edgePairs G).card * r) → ℕ) ha)
          have hb' : end1 G i₁ = end0 G i₂ := Fin.ext (congrArg (Fin.val : Fin (N + (edgePairs G).card * r) → ℕ) hb)
          rw [ha', hb', Sym2.eq_swap]
      exact ⟨ends_sym2_inj G hsym_eq, hs1.trans hs2.symm⟩

/-- General 2-terminal edge substitution `G[H]`: replace every edge of `G` by a fresh
copy of the 2-terminal block `H : SimpleGraph (Fin (r + 2))` attached at terminals `0, 1`. -/
noncomputable def edgeSub {N r : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (Fin (r + 2))) :
    SimpleGraph (Fin (N + (edgePairs G).card * r)) where
  Adj u v := ∃ (i : Fin (edgePairs G).card) (x y : Fin (r + 2)),
    u = subEmbed G r i x ∧ v = subEmbed G r i y ∧ H.Adj x y
  symm := ⟨fun _ _ => by
    rintro ⟨i, x, y, rfl, rfl, h⟩
    exact ⟨i, y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨i, x, y, hx, hy, h⟩
    have hxy : x = y := (subEmbed G r i).injective (hx.symm.trans hy)
    exact H.loopless.irrefl x (hxy ▸ h)⟩

/-- Exact edge count of `G[H]`: `|E(G[H])| = |E(G)| * |E(H)|`. -/
theorem edgeSub_edgeSet_ncard {N r : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (Fin (r + 2))) :
    (edgeSub G H).edgeSet.ncard = G.edgeSet.ncard * H.edgeSet.ncard := by
  let S : Set (Fin (edgePairs G).card × Sym2 (Fin (r + 2))) := Set.univ ×ˢ H.edgeSet
  let f : Fin (edgePairs G).card × Sym2 (Fin (r + 2)) → Sym2 (Fin (N + (edgePairs G).card * r)) :=
    fun p => Sym2.map (subEmbed G r p.1) p.2
  have hS : S.ncard = G.edgeSet.ncard * H.edgeSet.ncard := by
    change (Set.univ ×ˢ H.edgeSet).ncard = _
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, edgePairs_card]
  rw [← hS]
  symm
  refine Set.ncard_congr (fun p _ => f p) ?_ ?_ ?_
  · rintro ⟨i, e⟩ ⟨_, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      exact (mem_edgeSet _).mpr ⟨i, x, y, rfl, rfl, (mem_edgeSet H).mp he⟩
  · rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ ⟨_, he₁⟩ ⟨_, he₂⟩ hfeq
    revert he₁ he₂ hfeq
    refine Sym2.ind (fun x₁ y₁ => ?_) e₁
    refine Sym2.ind (fun x₂ y₂ => ?_) e₂
    intro he₁ he₂ hfeq
    have hadj₁ : H.Adj x₁ y₁ := (mem_edgeSet H).mp he₁
    have hadj₂ : H.Adj x₂ y₂ := (mem_edgeSet H).mp he₂
    obtain ⟨hi, he⟩ := sub_edge_unique_copy G (H.ne_of_adj hadj₁) (H.ne_of_adj hadj₂) hfeq
    exact Prod.ext hi he
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, x, y, rfl, rfl, hadj⟩ := (mem_edgeSet _).mp he
      exact ⟨(i, s(x, y)), ⟨trivial, (mem_edgeSet H).mpr hadj⟩, rfl⟩

/-- Pull back a spanning subgraph `A ≤ edgeSub G H` to copy `i`. -/
private noncomputable def restrictSub {N r : ℕ} (G : SimpleGraph (Fin N))
    (H : SimpleGraph (Fin (r + 2)))
    (A : SimpleGraph (Fin (N + (edgePairs G).card * r)))
    (i : Fin (edgePairs G).card) : SimpleGraph (Fin (r + 2)) where
  Adj x y := H.Adj x y ∧ A.Adj (subEmbed G r i x) (subEmbed G r i y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

/-- Assemble a tuple of copy subgraphs `f : Fin M → SimpleGraph (Fin (r + 2))` into `edgeSub G H`. -/
private noncomputable def assembleSub {N r : ℕ} (G : SimpleGraph (Fin N))
    (f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2))) :
    SimpleGraph (Fin (N + (edgePairs G).card * r)) where
  Adj u v := ∃ (i : Fin (edgePairs G).card) (x y : Fin (r + 2)),
    u = subEmbed G r i x ∧ v = subEmbed G r i y ∧ (f i).Adj x y
  symm := ⟨fun _ _ => by
    rintro ⟨i, x, y, rfl, rfl, h⟩
    exact ⟨i, y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨i, x, y, hx, hy, h⟩
    have hxy : x = y := (subEmbed G r i).injective (hx.symm.trans hy)
    exact (f i).loopless.irrefl x (hxy ▸ h)⟩

private lemma restrictSub_assembleSub {N r : ℕ} (G : SimpleGraph (Fin N))
    {H : SimpleGraph (Fin (r + 2))}
    (f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2)))
    (hf : ∀ i, f i ≤ H) (i : Fin (edgePairs G).card) :
    restrictSub G H (assembleSub G f) i = f i := by
  ext x y
  constructor
  · rintro ⟨hHxy, j, a, b, ha, hb, hab⟩
    have heq : s(subEmbed G r i x, subEmbed G r i y) =
               s(subEmbed G r j a, subEmbed G r j b) := by rw [ha, hb]
    obtain ⟨rfl, hxy⟩ := sub_edge_unique_copy G (H.ne_of_adj hHxy) ((f j).ne_of_adj hab) heq
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · intro h
    exact ⟨hf i h, i, x, y, rfl, rfl, h⟩

private lemma assembleSub_restrictSub {N r : ℕ} (G : SimpleGraph (Fin N))
    {H : SimpleGraph (Fin (r + 2))}
    {A : SimpleGraph (Fin (N + (edgePairs G).card * r))} (hA : A ≤ edgeSub G H) :
    assembleSub G (restrictSub G H A) = A := by
  ext u v
  constructor
  · rintro ⟨i, x, y, rfl, rfl, _, hAxy⟩
    exact hAxy
  · intro hAuv
    obtain ⟨i, x, y, rfl, rfl, hHxy⟩ := hA hAuv
    exact ⟨i, x, y, rfl, rfl, hHxy, hAuv⟩

/-- The induced host spanning subgraph `hostSub G f ≤ G` keeping edge `i` iff copy `i`
connects its two terminals `0` and `1`. -/
private noncomputable def hostSub {N r : ℕ} (G : SimpleGraph (Fin N))
    (f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2))) : SimpleGraph (Fin N) where
  Adj u v := ∃ i : Fin (edgePairs G).card,
    s(u, v) = s(end0 G i, end1 G i) ∧ (f i).Reachable (term0 r) (term1 r)
  symm := ⟨fun _ _ => by
    rintro ⟨i, he, hr⟩
    exact ⟨i, Sym2.eq_swap.trans he, hr⟩⟩
  loopless := ⟨fun u => by
    rintro ⟨i, he, _⟩
    rcases Sym2.eq_iff.mp he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd (h0.symm.trans h1) (ne_of_lt (end0_lt_end1 G i))
    · exact absurd (h1.symm.trans h0) (ne_of_lt (end0_lt_end1 G i))⟩

private lemma hostSub_le {N r : ℕ} (G : SimpleGraph (Fin N))
    (f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2))) :
    hostSub G f ≤ G := by
  rintro u v ⟨i, he, _⟩
  have hadj := end0_adj_end1 G i
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

private lemma hostSub_adj_end_iff {N r : ℕ} (G : SimpleGraph (Fin N))
    (f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2)))
    (i : Fin (edgePairs G).card) :
    (hostSub G f).Adj (end0 G i) (end1 G i) ↔ (f i).Reachable (term0 r) (term1 r) := by
  constructor
  · rintro ⟨j, he, hr⟩
    have hij := ends_sym2_inj G he
    exact hij ▸ hr
  · intro hr
    exact ⟨i, rfl, hr⟩

private lemma walk_in_copy_of_sub {N r : ℕ} (G : SimpleGraph (Fin N))
    {f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2))}
    {u v : Fin (N + (edgePairs G).card * r)} (q : (assembleSub G f).Walk u v) (hv : v.val < N) :
    ∀ (i : Fin (edgePairs G).card) (x : Fin (r + 2)), 2 ≤ x.val → u = subEmbed G r i x →
      (f i).Reachable (term0 r) x ∨ (f i).Reachable (term1 r) x := by
  induction q with
  | nil =>
    intro i x hx hu
    have hval := congrArg Fin.val hu
    rw [subEmbed_val_ge_two G hx] at hval
    omega
  | @cons a b c hadj q' ih =>
    intro i x hx hu
    subst hu
    obtain ⟨j, x', y', hx', hy', hxy'⟩ := hadj
    have hge_x' : 2 ≤ x'.val := subEmbed_ge_two_of_eq G hx hx'
    obtain ⟨rfl, rfl⟩ := subEmbed_internal_inj G hx hge_x' hx'
    by_cases hy2 : 2 ≤ y'.val
    · rcases ih hv i y' hy2 hy' with h0 | h1
      · exact Or.inl (h0.trans hxy'.symm.reachable)
      · exact Or.inr (h1.trans hxy'.symm.reachable)
    · rcases (show y'.val = 0 ∨ y'.val = 1 by omega) with h0 | h1
      · have hy0 : y' = term0 r := Fin.ext h0
        exact Or.inl ((hy0 ▸ hxy'.symm).reachable)
      · have hy1 : y' = term1 r := Fin.ext h1
        exact Or.inr ((hy1 ▸ hxy'.symm).reachable)

private lemma edgeSub_connected_iff {N r : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N))
    {f : Fin (edgePairs G).card → SimpleGraph (Fin (r + 2))} :
    (assembleSub G f).Connected ↔
      (∀ i, TouchesTwo (f i)) ∧ (hostSub G f).Connected := by
  let A := assembleSub G f
  have hlift : ∀ (i : Fin (edgePairs G).card) {x y : Fin (r + 2)},
      (f i).Reachable x y → A.Reachable (subEmbed G r i x) (subEmbed G r i y) := by
    intro i x y ⟨q⟩
    induction q with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      exact (show A.Adj _ _ from ⟨i, _, _, rfl, rfl, hadj⟩).reachable.trans ih
  constructor
  · intro hc
    have htouch : ∀ i, TouchesTwo (f i) := by
      intro i x
      by_cases hx : 2 ≤ x.val
      · obtain ⟨q⟩ := hc (subEmbed G r i x) ⟨0, by omega⟩
        exact walk_in_copy_of_sub G q (by dsimp only; omega) i x hx rfl
      · rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
        · have hx0 : x = term0 r := Fin.ext h0
          rw [hx0]; exact Or.inl (Reachable.refl _)
        · have hx1 : x = term1 r := Fin.ext h1
          rw [hx1]; exact Or.inr (Reachable.refl _)
    refine ⟨htouch, ?_⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    let P : Fin (N + (edgePairs G).card * r) → Prop := fun v =>
      if hv : v.val < N then (hostSub G f).Reachable a ⟨v.val, hv⟩
      else ∃ (i : Fin (edgePairs G).card) (x : Fin (r + 2)),
        v = subEmbed G r i x ∧
        (((f i).Reachable (term0 r) x ∧ (hostSub G f).Reachable a (end0 G i)) ∨
         (¬ (f i).Reachable (term0 r) x ∧ (hostSub G f).Reachable a (end1 G i)))
    have hP_emb : ∀ (i : Fin (edgePairs G).card) (x : Fin (r + 2)),
        P (subEmbed G r i x) ↔
        (((f i).Reachable (term0 r) x ∧ (hostSub G f).Reachable a (end0 G i)) ∨
         (¬ (f i).Reachable (term0 r) x ∧ (hostSub G f).Reachable a (end1 G i))) := by
      intro i x
      by_cases hx0 : x.val = 0
      · have hx : x = term0 r := Fin.ext hx0
        subst hx
        rw [subEmbed_zero]
        have hlt : (end0 G i).val < N := (end0 G i).isLt
        simp only [P, hlt, ↓reduceDIte, Reachable.refl, true_and, not_true_eq_false, false_and, or_false]
      · by_cases hx1 : x.val = 1
        · have hx : x = term1 r := Fin.ext hx1
          subst hx
          rw [subEmbed_one]
          have hlt : (end1 G i).val < N := (end1 G i).isLt
          simp only [P, hlt, ↓reduceDIte]
          by_cases h01 : (f i).Reachable (term0 r) (term1 r)
          · have hadj : (hostSub G f).Adj (end0 G i) (end1 G i) :=
              (hostSub_adj_end_iff G f i).mpr h01
            simp only [h01, true_and, not_true_eq_false, false_and, or_false]
            exact ⟨fun h => h.trans hadj.symm.reachable, fun h => h.trans hadj.reachable⟩
          · simp [h01]
        · have hx2 : 2 ≤ x.val := by omega
          have hval := subEmbed_val_ge_two G (i := i) hx2
          have hnotlt : ¬ (subEmbed G r i x).val < N := by omega
          simp only [P, hnotlt, ↓reduceDIte]
          constructor
          · rintro ⟨j, y, heq, hprop⟩
            have hy2 : 2 ≤ y.val := subEmbed_ge_two_of_eq G hx2 heq
            obtain ⟨rfl, rfl⟩ := subEmbed_internal_inj G hx2 hy2 heq
            exact hprop
          · intro hprop
            exact ⟨i, x, rfl, hprop⟩
    have hinv : ∀ u v, A.Adj u v → (P u ↔ P v) := by
      rintro u v ⟨i, x, y, rfl, rfl, hxy⟩
      rw [hP_emb i x, hP_emb i y]
      have hreq : (f i).Reachable (term0 r) x ↔ (f i).Reachable (term0 r) y :=
        ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
      simp only [hreq]
    have hPa : P ⟨a.val, by have := a.isLt; omega⟩ := by
      simp only [P, a.isLt, ↓reduceDIte]; exact Reachable.refl a
    obtain ⟨q⟩ := hc ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩
    have hprop : ∀ {u v : Fin (N + (edgePairs G).card * r)}, A.Walk u v → (P u ↔ P v) := by
      intro u v w
      induction w with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hinv _ _ hadj).trans ih
    have hPb := (hprop q).mp hPa
    simp only [P, b.isLt, ↓reduceDIte] at hPb
    exact hPb
  · rintro ⟨htouch, hhost⟩
    have : Nonempty (Fin (N + (edgePairs G).card * r)) := ⟨⟨0, by omega⟩⟩
    have hhost_lift : ∀ {a b : Fin N}, (hostSub G f).Reachable a b →
        A.Reachable ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩ := by
      intro a b ⟨q⟩
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hadj _ ih =>
        obtain ⟨i, he, h01⟩ := hadj
        have hstep : A.Reachable ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ := by
          have hl := hlift i h01
          rw [subEmbed_zero, subEmbed_one] at hl
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hl
          · exact hl.symm
        exact hstep.trans ih
    have hall0 : ∀ v : Fin (N + (edgePairs G).card * r), A.Reachable ⟨0, by omega⟩ v := by
      intro v
      by_cases hv : v.val < N
      · exact hhost_lift (hhost ⟨0, by omega⟩ ⟨v.val, hv⟩)
      · have hr : 0 < r := by
          by_contra hr0
          have hlt : v.val < N + (edgePairs G).card * r := v.isLt
          have hmr : (edgePairs G).card * r = 0 := by rw [show r = 0 by omega, mul_zero]
          omega
        let i : Fin (edgePairs G).card := ⟨(v.val - N) / r,
          (Nat.div_lt_iff_lt_mul hr).mpr (by
            have hsub : v.val - N < (edgePairs G).card * r := by have := v.isLt; omega
            simpa [mul_comm] using hsub)⟩
        let x : Fin (r + 2) := ⟨2 + (v.val - N) % r, by have := Nat.mod_lt (v.val - N) hr; omega⟩
        have hv_eq : subEmbed G r i x = v := by
          apply Fin.ext
          rw [subEmbed_val_ge_two G (by dsimp only [x]; omega)]
          dsimp only [i, x]
          have hdiv := Nat.div_add_mod (v.val - N) r
          have : (v.val - N) / r * r + (v.val - N) % r = v.val - N := by rw [mul_comm]; exact hdiv
          omega
        rw [← hv_eq]
        rcases htouch i x with h0 | h1
        · have hl := hlift i h0
          rw [subEmbed_zero] at hl
          exact (hhost_lift (hhost ⟨0, by omega⟩ (end0 G i))).trans hl
        · have hl := hlift i h1
          rw [subEmbed_one] at hl
          exact (hhost_lift (hhost ⟨0, by omega⟩ (end1 G i))).trans hl
    exact ⟨fun u v => (hall0 u).symm.trans (hall0 v)⟩

/-- Exact Potts / reliability-polynomial formula for general 2-terminal edge substitution `G[H]`:
`C(G[H]) = ∑_{F ≤ G, F.Connected} C(H)^|E(F)| * B(H)^(|E(G)| - |E(F)|)`. -/
theorem edgeSub_connectingCount {N r : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N))
    (H : SimpleGraph (Fin (r + 2))) :
    connectingCount (edgeSub G H) =
      ∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
        connectingCount H ^ F.edgeSet.ncard *
          sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard) := by
  let M := (edgePairs G).card
  let GoodTuple : Finset (Fin M → SimpleGraph (Fin (r + 2))) :=
    Finset.univ.filter fun f =>
      (∀ i, f i ≤ H ∧ TouchesTwo (f i)) ∧ (hostSub G f).Connected
  let ConnG : Finset (SimpleGraph (Fin N)) :=
    Finset.univ.filter fun F => F ≤ G ∧ F.Connected
  have hCcard : connectingCount (edgeSub G H) = GoodTuple.card := by
    unfold connectingCount
    rw [← Set.ncard_coe_finset GoodTuple]
    refine Set.ncard_congr (fun A _ => restrictSub G H A) ?_ ?_ ?_
    · intro A ⟨hAle, hAc⟩
      have hrec := assembleSub_restrictSub G hAle
      rw [← hrec] at hAc
      obtain ⟨ht, hh⟩ := (edgeSub_connected_iff hN G).mp hAc
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => ⟨fun _ _ h => h.1, ht i⟩, hh⟩)
    · rintro A₁ A₂ ⟨h1le, _⟩ ⟨h2le, _⟩ heq
      rw [← assembleSub_restrictSub G h1le, ← assembleSub_restrictSub G h2le, heq]
    · intro f hf
      have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
      have hfle : ∀ i, f i ≤ H := fun i => (hf'.1 i).1
      refine ⟨assembleSub G f, ⟨?_, (edgeSub_connected_iff hN G).mpr ⟨fun i => (hf'.1 i).2, hf'.2⟩⟩, ?_⟩
      · rintro u v ⟨i, x, y, rfl, rfl, hxy⟩
        exact ⟨i, x, y, rfl, rfl, hfle i hxy⟩
      · funext i
        exact restrictSub_assembleSub G f hfle i
  rw [hCcard, Finset.card_eq_sum_card_fiberwise (f := hostSub G) (t := ConnG)]
  · refine Finset.sum_congr rfl fun F hF => ?_
    have hFle : F ≤ G := (Finset.mem_filter.mp hF).2.1
    have hFc : F.Connected := (Finset.mem_filter.mp hF).2.2
    let Cset : Finset (SimpleGraph (Fin (r + 2))) :=
      Finset.univ.filter fun A => A ≤ H ∧ A.Connected
    let Bset : Finset (SimpleGraph (Fin (r + 2))) :=
      Finset.univ.filter fun A => A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 r) (term1 r)
    have hCset : Cset.card = connectingCount H := by
      unfold connectingCount; rw [← Set.ncard_coe_finset Cset]; congr 1; ext A; simp [Cset]
    have hBset : Bset.card = sepCountTwo H := by
      unfold sepCountTwo; rw [← Set.ncard_coe_finset Bset]; congr 1; ext A; simp [Bset]
    let fiberPi : Finset (Fin M → SimpleGraph (Fin (r + 2))) :=
      Fintype.piFinset fun i : Fin M =>
        if F.Adj (end0 G i) (end1 G i) then Cset else Bset
    have hfib_eq : GoodTuple.filter (fun f => hostSub G f = F) = fiberPi := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodTuple, fiberPi,
        Fintype.mem_piFinset]
      have hconn_iff : ∀ A : SimpleGraph (Fin (r + 2)),
          A.Connected ↔ TouchesTwo A ∧ A.Reachable (term0 r) (term1 r) := by
        intro A
        constructor
        · intro hc; exact ⟨fun v => Or.inl (hc (term0 r) v), hc (term0 r) (term1 r)⟩
        · rintro ⟨ht, h01⟩
          have : Nonempty (Fin (r + 2)) := ⟨term0 r⟩
          refine ⟨fun u v => ?_⟩
          have h0u : A.Reachable (term0 r) u := by rcases ht u with h | h; exact h; exact h01.trans h
          have h0v : A.Reachable (term0 r) v := by rcases ht v with h | h; exact h; exact h01.trans h
          exact h0u.symm.trans h0v
      constructor
      · rintro ⟨⟨hf1, _⟩, hhost_eq⟩ i
        have hadj_iff : F.Adj (end0 G i) (end1 G i) ↔ (f i).Reachable (term0 r) (term1 r) := by
          rw [← hhost_eq]; exact hostSub_adj_end_iff G f i
        split_ifs with hFadj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf1 i).1,
            (hconn_iff (f i)).mpr ⟨(hf1 i).2, hadj_iff.mp hFadj⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf1 i).1, (hf1 i).2,
            fun hr => hFadj (hadj_iff.mpr hr)⟩
      · intro hpi
        have hf1 : ∀ i, f i ≤ H ∧ TouchesTwo (f i) := by
          intro i
          have hi := hpi i
          split_ifs at hi
          · have hm := (Finset.mem_filter.mp hi).2
            exact ⟨hm.1, ((hconn_iff (f i)).mp hm.2).1⟩
          · have hm := (Finset.mem_filter.mp hi).2
            exact ⟨hm.1, hm.2.1⟩
        have hhost_eq : hostSub G f = F := by
          ext u v
          constructor
          · rintro ⟨i, he, h01⟩
            have hi := hpi i
            have hFadj : F.Adj (end0 G i) (end1 G i) := by
              by_contra hnF
              rw [if_neg hnF] at hi
              exact (Finset.mem_filter.mp hi).2.2.2 h01
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hFadj
            · exact hFadj.symm
          · intro hFuv
            have hGuv : G.Adj u v := hFle hFuv
            have hne : u ≠ v := G.ne_of_adj hGuv
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · let p : edgePairs G := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hGuv⟩⟩
              let i := edgeEquiv G p
              have he0 : end0 G i = u := by simp [end0, i, p]
              have he1 : end1 G i = v := by simp [end1, i, p]
              have hFi : F.Adj (end0 G i) (end1 G i) := by rwa [he0, he1]
              have hi := hpi i
              rw [if_pos hFi] at hi
              have h01 : (f i).Reachable (term0 r) (term1 r) :=
                ((hconn_iff (f i)).mp (Finset.mem_filter.mp hi).2.2).2
              exact ⟨i, by rw [he0, he1], h01⟩
            · let p : edgePairs G := ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hGuv.symm⟩⟩
              let i := edgeEquiv G p
              have he0 : end0 G i = v := by simp [end0, i, p]
              have he1 : end1 G i = u := by simp [end1, i, p]
              have hFi : F.Adj (end0 G i) (end1 G i) := by rw [he0, he1]; exact hFuv.symm
              have hi := hpi i
              rw [if_pos hFi] at hi
              have h01 : (f i).Reachable (term0 r) (term1 r) :=
                ((hconn_iff (f i)).mp (Finset.mem_filter.mp hi).2.2).2
              exact ⟨i, by rw [he0, he1, Sym2.eq_swap], h01⟩
        exact ⟨⟨hf1, hhost_eq ▸ hFc⟩, hhost_eq⟩
    rw [hfib_eq, Fintype.card_piFinset]
    let InF : Finset (Fin M) := Finset.univ.filter fun i => F.Adj (end0 G i) (end1 G i)
    have hInF_card : InF.card = F.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset InF]
      refine Set.ncard_congr (fun i _ => s(end0 G i, end1 G i)) ?_ ?_ ?_
      · intro i hi
        exact (mem_edgeSet F).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      · intro i₁ i₂ _ _ heq
        exact ends_sym2_inj G heq
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hFuv : F.Adj u v := (mem_edgeSet F).mp he
          have hGuv : G.Adj u v := hFle hFuv
          rcases lt_or_gt_of_ne (G.ne_of_adj hGuv) with hlt | hgt
          · let p : edgePairs G := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hGuv⟩⟩
            let i := edgeEquiv G p
            have he0 : end0 G i = u := by simp [end0, i, p]
            have he1 : end1 G i = v := by simp [end1, i, p]
            exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he0, he1]⟩),
              by rw [he0, he1]⟩
          · let p : edgePairs G := ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hGuv.symm⟩⟩
            let i := edgeEquiv G p
            have he0 : end0 G i = v := by simp [end0, i, p]
            have he1 : end1 G i = u := by simp [end1, i, p]
            exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he0, he1]; exact hFuv.symm⟩),
              by rw [he0, he1, Sym2.eq_swap]⟩
    have hprod_split :
        ∏ i : Fin M, (if F.Adj (end0 G i) (end1 G i) then Cset else Bset).card =
        (∏ i ∈ InF, Cset.card) * (∏ i ∈ InFᶜ, Bset.card) := by
      have h1 : ∏ i : Fin M, (if F.Adj (end0 G i) (end1 G i) then Cset else Bset).card =
          (∏ i ∈ InF, (if F.Adj (end0 G i) (end1 G i) then Cset else Bset).card) *
          (∏ i ∈ InFᶜ, (if F.Adj (end0 G i) (end1 G i) then Cset else Bset).card) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [h1]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_pos (Finset.mem_filter.mp hi).2]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : ¬ F.Adj (end0 G i) (end1 G i) := by
          intro h; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hnot]
    rw [hprod_split, Finset.prod_const, Finset.prod_const, hCset, hBset, hInF_card,
      Finset.card_compl, Fintype.card_fin, hInF_card]
    have hM : M = G.edgeSet.ncard := edgePairs_card G
    rw [hM]
  · intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hostSub_le G f, hf'.2⟩

/-- Parity obstruction for general 2-terminal edge substitutions `G[H]`:
whenever `C(H)` is odd and `B(H)` is even, `G[H]` is never half-connected for any
host `G` with `N ≥ 2` and `|E(G)| ≥ 1` and any block `H` with `|E(H)| ≥ 1`. -/
theorem edgeSub_odd_not_half {N r : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    (H : SimpleGraph (Fin (r + 2)))
    (hG_e : 1 ≤ G.edgeSet.ncard) (hH_e : 1 ≤ H.edgeSet.ncard)
    (hC_odd : connectingCount H % 2 = 1) (hB_even : sepCountTwo H % 2 = 0) :
    ¬ IsHalfConnected (edgeSub G H) := by
  intro hhalf
  unfold IsHalfConnected at hhalf
  rw [edgeSub_edgeSet_ncard, edgeSub_connectingCount (by omega)] at hhalf
  by_cases hGc : G.Connected
  · -- G ∈ ConnG contributes C(H)^|E(G)| (odd); every other F < G has |E(G)| - |E(F)| ≥ 1 (even)
    let ConnG := Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected
    have hGmem : G ∈ ConnG := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hGc⟩
    have hsum_mod : (∑ F ∈ ConnG, connectingCount H ^ F.edgeSet.ncard *
        sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard)) % 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ hGmem, Nat.sub_self, pow_zero, mul_one]
      have hrest_even : (∑ F ∈ ConnG.erase G, connectingCount H ^ F.edgeSet.ncard *
          sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard)) % 2 = 0 := by
        have hdvd : ∀ F ∈ ConnG.erase G,
            2 ∣ connectingCount H ^ F.edgeSet.ncard *
              sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard) := by
          intro F hF
          have hne : F ≠ G := (Finset.mem_erase.mp hF).1
          have hle : F ≤ G := (Finset.mem_filter.mp (Finset.mem_erase.mp hF).2).2.1
          have hlt : F.edgeSet.ncard < G.edgeSet.ncard := by
            refine Set.ncard_lt_ncard ⟨edgeSet_mono hle, fun hsub => hne ?_⟩ (Set.toFinite _)
            exact SimpleGraph.edgeSet_injective (Set.Subset.antisymm (edgeSet_mono hle) hsub)
          have hpos : 1 ≤ G.edgeSet.ncard - F.edgeSet.ncard := by omega
          have h2B : 2 ∣ sepCountTwo H := Nat.dvd_of_mod_eq_zero hB_even
          have h2pow : 2 ∣ sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard) := by
            rw [show G.edgeSet.ncard - F.edgeSet.ncard = (G.edgeSet.ncard - F.edgeSet.ncard - 1) + 1 by omega,
              pow_succ]
            exact dvd_mul_of_dvd_right h2B _
          exact dvd_mul_of_dvd_right h2pow _
        exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum hdvd)
      rw [Nat.add_mod, pow_odd_mod_two hC_odd, hrest_even]
    have hprod_ge2 : 2 ≤ G.edgeSet.ncard * H.edgeSet.ncard := by
      -- Wait: if |E(G)| = 1 and N ≥ 2 and G is connected, then N = 2 and |E(G)| = 1;
      -- if |E(H)| = 1 then C(H) ≤ 1 and B(H) even => wait: 2 * C(G[H]) = 2^1 forces C(G[H])=1,
      -- which CAN happen if G = K_2 and H = K_2! Wait: for K_2, B(K_2) = 1 (odd), not even!
      by_contra hlt
      have hG1 : G.edgeSet.ncard = 1 := by nlinarith
      have hH1 : H.edgeSet.ncard = 1 := by nlinarith
      have hY : touchCountTwo H ≤ 2 ^ H.edgeSet.ncard := touchCountTwo_le_two_pow H
      rw [touchCountTwo_eq_add_sep, hH1] at hY
      -- C(H) odd (≥ 1), B(H) even, C(H) + B(H) ≤ 2 => C(H) = 1, B(H) = 0
      -- If C(H) = 1 and |E(H)| = 1, H has 1 edge and is connected on Fin (r + 2), so r = 0 and H = K_2,
      -- whose sepCountTwo = 1 (⊥ touches {0, 1}), contradicting B(H) = 0!
      have hC1 : connectingCount H = 1 := by omega
      have hB0 : sepCountTwo H = 0 := by omega
      have hHconn : H.Connected := by
        obtain ⟨A, hAle, hAc⟩ := Set.nonempty_of_ncard_ne_zero (show connectingCount H ≠ 0 by omega)
        have : Nonempty (Fin (r + 2)) := ⟨term0 r⟩
        exact ⟨fun u v => (hAc u v).mono hAle⟩
      have hr0 : r = 0 := by
        by_contra hrne
        have hr1 : 1 ≤ r := by omega
        -- With 1 edge, H cannot connect 3+ vertices
        have hYlt := touchCountTwo_lt_two_pow hr1 H
        rw [touchCountTwo_eq_add_sep, hH1, hC1, hB0] at hYlt
        -- Wait: 1 < 2 is true! Instead: a 1-edge graph on ≥ 3 vertices cannot be connected!
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (show H.edgeSet.ncard ≠ 0 by omega)
        have hsing : H.edgeSet = {e} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨he, fun e' he' => by
            by_contra hne
            have h2 : ({e, e'} : Set _).ncard ≤ H.edgeSet.ncard :=
              Set.ncard_le_ncard (Set.pair_subset he he') (Set.toFinite _)
            rw [Set.ncard_pair (Ne.symm hne), hH1] at h2
            omega⟩
        induction e using Sym2.ind with
        | _ u v =>
          have h3 : ∃ w : Fin (r + 2), w ≠ u ∧ w ≠ v := by
            have hcard : ({u, v} : Finset (Fin (r + 2))).card ≤ 2 := Finset.card_le_two
            have hlt3 : ({u, v} : Finset (Fin (r + 2))).card < (Finset.univ : Finset (Fin (r + 2))).card := by
              rw [Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact ⟨w, hw.1, hw.2⟩
          obtain ⟨w, hwu, hwv⟩ := h3
          obtain ⟨q⟩ := hHconn w u
          cases q with
          | nil => exact hwu rfl
          | @cons _ z _ hadj _ =>
            have hmem : s(w, z) ∈ ({s(u, v)} : Set _) := hsing ▸ (mem_edgeSet H).mpr hadj
            rcases Sym2.eq_iff.mp hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hwu rfl
            · exact hwv rfl
      subst hr0
      have hbot_mem : (⊥ : SimpleGraph (Fin 2)) ∈
          {A : SimpleGraph (Fin 2) | A ≤ H ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 0) (term1 0)} := by
        refine ⟨bot_le, fun v => ?_, ?_⟩
        · rcases (show v.val = 0 ∨ v.val = 1 by omega) with h0 | h1
          · exact Or.inl (by rw [show v = term0 0 from Fin.ext h0])
          · exact Or.inr (by rw [show v = term1 0 from Fin.ext h1])
        · rintro ⟨w⟩
          cases w with
          | cons hadj _ => exact hadj
      have hBpos : 0 < sepCountTwo H := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨⊥, hbot_mem⟩
      omega
    have h4 : 2 ^ (G.edgeSet.ncard * H.edgeSet.ncard) % 4 = 0 := by
      rw [show G.edgeSet.ncard * H.edgeSet.ncard = (G.edgeSet.ncard * H.edgeSet.ncard - 2) + 2 by omega,
        pow_add]
      omega
    change 2 * (∑ F ∈ ConnG, connectingCount H ^ F.edgeSet.ncard *
        sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard)) =
        2 ^ (G.edgeSet.ncard * H.edgeSet.ncard) at hhalf
    omega
  · -- G is disconnected, so ConnG is empty and C(G[H]) = 0
    have hempty : (Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro F _ ⟨hFle, hFc⟩
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      exact hGc ⟨fun u v => (hFc u v).mono hFle⟩
    rw [hempty, Finset.sum_empty, mul_zero] at hhalf
    exact absurd hhalf.symm (Nat.ne_of_gt (Nat.two_pow_pos _))

/-- Low boundary-touching reliability obstruction for general 2-terminal edge substitutions:
whenever `2 * (C(H) + B(H)) ≤ 2 ^ |E(H)|` (`R_touch(H) ≤ 1/2`), `G[H]` has reliability
strictly below `1/2` for every host `G` with `N ≥ 2` and `|E(G)| ≥ 2`. -/
theorem edgeSub_low_touch_not_half {N r : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    (H : SimpleGraph (Fin (r + 2)))
    (hG_e : 2 ≤ G.edgeSet.ncard) (_hH_e : 1 ≤ H.edgeSet.ncard)
    (hlow : 2 * touchCountTwo H ≤ 2 ^ H.edgeSet.ncard) :
    ¬ IsHalfConnected (edgeSub G H) := by
  intro hhalf
  unfold IsHalfConnected at hhalf
  rw [edgeSub_edgeSet_ncard, edgeSub_connectingCount (by omega)] at hhalf
  -- Bound the sum over connected F ≤ G by the sum over ALL F ≤ G, which equals (C(H) + B(H))^|E(G)|
  let M := (edgePairs G).card
  have hM : M = G.edgeSet.ncard := edgePairs_card G
  have hle_all :
      (∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
        connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard)) ≤
      touchCountTwo H ^ G.edgeSet.ncard := by
    let AllF := Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G
    have hsub : (Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected) ⊆ AllF := by
      intro F hF; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    calc (∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
            connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard))
        ≤ ∑ F ∈ AllF,
            connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard) :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
            connectingCount H ^ S.card * sepCountTwo H ^ (M - S.card) := by
          refine Finset.sum_bij (fun F _ => Finset.univ.filter fun i : Fin M => F.Adj (end0 G i) (end1 G i))
            ?_ ?_ ?_ ?_
          · intro F _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
          · intro F₁ hF₁ F₂ hF₂ heq
            have h1 : F₁ ≤ G := (Finset.mem_filter.mp hF₁).2
            have h2 : F₂ ≤ G := (Finset.mem_filter.mp hF₂).2
            ext u v
            by_cases hG : G.Adj u v
            · rcases lt_or_gt_of_ne (G.ne_of_adj hG) with hlt | hgt
              · let p : edgePairs G := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hG⟩⟩
                let i := edgeEquiv G p
                have he0 : end0 G i = u := by simp [end0, i, p]
                have he1 : end1 G i = v := by simp [end1, i, p]
                have hm : i ∈ (Finset.univ.filter fun j : Fin M => F₁.Adj (end0 G j) (end1 G j)) ↔
                    i ∈ (Finset.univ.filter fun j : Fin M => F₂.Adj (end0 G j) (end1 G j)) := by rw [heq]
                simpa [he0, he1] using hm
              · let p : edgePairs G := ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hG.symm⟩⟩
                let i := edgeEquiv G p
                have he0 : end0 G i = v := by simp [end0, i, p]
                have he1 : end1 G i = u := by simp [end1, i, p]
                have hm : i ∈ (Finset.univ.filter fun j : Fin M => F₁.Adj (end0 G j) (end1 G j)) ↔
                    i ∈ (Finset.univ.filter fun j : Fin M => F₂.Adj (end0 G j) (end1 G j)) := by rw [heq]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, he0, he1] at hm
                exact ⟨fun h => (hm.mp h.symm).symm, fun h => (hm.mpr h.symm).symm⟩
            · exact ⟨fun h => False.elim (hG (h1 h)), fun h => False.elim (hG (h2 h))⟩
          · intro S _
            let F : SimpleGraph (Fin N) :=
              { Adj u v := ∃ i ∈ S, s(u, v) = s(end0 G i, end1 G i)
                symm := ⟨fun _ _ => by rintro ⟨i, hi, he⟩; exact ⟨i, hi, Sym2.eq_swap.trans he⟩⟩
                loopless := ⟨fun u => by
                  rintro ⟨i, _, he⟩
                  rcases Sym2.eq_iff.mp he with ⟨h0, h1⟩ | ⟨h0, h1⟩
                  · exact absurd (h0.symm.trans h1) (ne_of_lt (end0_lt_end1 G i))
                  · exact absurd (h1.symm.trans h0) (ne_of_lt (end0_lt_end1 G i))⟩ }
            refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rintro u v ⟨i, _, he⟩
              have hadj := end0_adj_end1 G i
              rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj
              · exact hadj.symm
            · ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
              constructor
              · rintro ⟨j, hj, he⟩; exact ends_sym2_inj G he ▸ hj
              · intro hi; exact ⟨i, hi, rfl⟩
          · intro F hF
            have hFle : F ≤ G := (Finset.mem_filter.mp hF).2
            have hcard : (Finset.univ.filter fun i : Fin M => F.Adj (end0 G i) (end1 G i)).card =
                F.edgeSet.ncard := by
              rw [← Set.ncard_coe_finset]
              refine Set.ncard_congr (fun i _ => s(end0 G i, end1 G i)) ?_ ?_ ?_
              · intro i hi; exact (mem_edgeSet F).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
              · intro i₁ i₂ _ _ heq; exact ends_sym2_inj G heq
              · intro e he
                induction e using Sym2.ind with
                | _ u v =>
                  have hFuv : F.Adj u v := (mem_edgeSet F).mp he
                  have hGuv : G.Adj u v := hFle hFuv
                  rcases lt_or_gt_of_ne (G.ne_of_adj hGuv) with hlt | hgt
                  · let p : edgePairs G := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hGuv⟩⟩
                    let i := edgeEquiv G p
                    have he0 : end0 G i = u := by simp [end0, i, p]
                    have he1 : end1 G i = v := by simp [end1, i, p]
                    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he0, he1]⟩),
                      by rw [he0, he1]⟩
                  · let p : edgePairs G := ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hGuv.symm⟩⟩
                    let i := edgeEquiv G p
                    have he0 : end0 G i = v := by simp [end0, i, p]
                    have he1 : end1 G i = u := by simp [end1, i, p]
                    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he0, he1]; exact hFuv.symm⟩),
                      by rw [he0, he1, Sym2.eq_swap]⟩
            rw [hcard, hM]
      _ = (connectingCount H + sepCountTwo H) ^ M := by
          have hbin : (connectingCount H + sepCountTwo H) ^ M =
              ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
                connectingCount H ^ S.card * sepCountTwo H ^ (M - S.card) := by
            have h1 : (connectingCount H + sepCountTwo H) ^ M =
                ∏ _i : Fin M, (connectingCount H + sepCountTwo H) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [h1, Finset.prod_add]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS),
              Finset.card_univ, Fintype.card_fin]
          exact hbin.symm
      _ = touchCountTwo H ^ G.edgeSet.ncard := by
          rw [touchCountTwo_eq_add_sep, hM]
  -- Now 2 * C(G[H]) ≤ 2 * Y^|E(G)| and (2Y)^|E(G)| ≤ 2^(|E(G)|*|E(H)|), so since |E(G)| ≥ 2:
  have hpow_le : (2 * touchCountTwo H) ^ G.edgeSet.ncard ≤ 2 ^ (G.edgeSet.ncard * H.edgeSet.ncard) := by
    calc (2 * touchCountTwo H) ^ G.edgeSet.ncard
        ≤ (2 ^ H.edgeSet.ncard) ^ G.edgeSet.ncard := Nat.pow_le_pow_left hlow _
      _ = 2 ^ (G.edgeSet.ncard * H.edgeSet.ncard) := by rw [← pow_mul, mul_comm]
  rw [mul_pow] at hpow_le
  have h2pow : 4 ≤ 2 ^ G.edgeSet.ncard := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ G.edgeSet.ncard := Nat.pow_le_pow_right (by omega) hG_e
  have hYpos : 0 < touchCountTwo H ^ G.edgeSet.ncard := by
    by_contra h0
    have hZ : touchCountTwo H ^ G.edgeSet.ncard = 0 := by omega
    rw [hZ] at hle_all
    have hC0 : (∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
        connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (G.edgeSet.ncard - F.edgeSet.ncard)) = 0 := by omega
    rw [hC0, mul_zero] at hhalf
    exact absurd hhalf.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  nlinarith

/-! ### Part 4: Necklaces / rings of 2-terminal blocks `C_k[H]` and `l`-subdivisions `G[P_{l+1}]` -/

/-- The `k`-cycle graph `C_k` on `Fin k` (`k ≥ 3`). -/
def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma cycleGraph_step_adj {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleGraph k).Adj i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  refine ⟨?_, Or.inl rfl⟩
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  by_cases hlast : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have : i.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma cycleGraph_edgeSet_ncard {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).edgeSet.ncard = k := by
  let f : Fin k → Sym2 (Fin k) := fun i => s(i, ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  trans (Set.univ : Set (Fin k)).ncard
  · symm
    refine Set.ncard_congr (fun i _ => f i) ?_ ?_ ?_
    · intro i _
      exact (mem_edgeSet _).mpr (cycleGraph_step_adj hk i)
    · intro i j _ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hv1 : i.val = (j.val + 1) % k := congrArg Fin.val h1
        have hv2 : (i.val + 1) % k = j.val := congrArg Fin.val h2
        by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hi] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
        · have hj' : j.val + 1 = k := by omega
          rw [Nat.mod_eq_of_lt hi] at hv2; rw [hj', Nat.mod_self] at hv1; omega
        · have hi' : i.val + 1 = k := by omega
          rw [hi', Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
        · have hi' : i.val + 1 = k := by omega
          have hj' : j.val + 1 = k := by omega
          rw [hi', Nat.mod_self] at hv2; rw [hj', Nat.mod_self] at hv1; omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, h1 | h2⟩ := (mem_edgeSet _).mp he
        · refine ⟨u, trivial, ?_⟩
          dsimp only [f]
          congr 1; exact Fin.ext h1
        · refine ⟨v, trivial, ?_⟩
          dsimp only [f]
          rw [Sym2.eq_swap]; congr 1; exact Fin.ext h2
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma cycleGraph_delete_one_connected {k : ℕ} (hk : 3 ≤ k) (i₀ : Fin k) :
    ((cycleGraph k).deleteEdges
      {s(i₀, ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩)}).Connected := by
  let e₀ : Sym2 (Fin k) := s(i₀, ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  let G' := (cycleGraph k).deleteEdges {e₀}
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let step : ℕ → Fin k := fun t => ⟨(i₀.val + 1 + t) % k, Nat.mod_lt _ (by omega)⟩
  have hreach_step : ∀ t : ℕ, t < k → G'.Reachable (step 0) (step t) := by
    intro t
    induction t with
    | zero => intro _; exact Reachable.refl _
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hne_i0 : step t ≠ i₀ := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [step] at hv
        have h1 : (i₀.val + (1 + t)) % k = i₀.val := by rwa [show i₀.val + 1 + t = i₀.val + (1 + t) by omega] at hv
        have h2 : (1 + t) % k = 0 := by
          have hd : k ∣ 1 + t := by
            have hq := Nat.div_add_mod (i₀.val + (1 + t)) k
            exact ⟨(i₀.val + (1 + t)) / k, by omega⟩
          exact Nat.mod_eq_zero_of_dvd hd
        have hlt : 1 + t < k := by omega
        rw [Nat.mod_eq_of_lt hlt] at h2
        omega
      have hsucc_eq : step (t + 1) = ⟨((step t).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp only [step]
        rw [Nat.add_mod ((i₀.val + 1 + t) % k) 1 k, Nat.mod_mod, ← Nat.add_mod,
          show i₀.val + 1 + t + 1 = i₀.val + 1 + (t + 1) by omega]
      have hadjC : (cycleGraph k).Adj (step t) (step (t + 1)) := by
        rw [hsucc_eq]; exact cycleGraph_step_adj hk (step t)
      have hne_e : s(step t, step (t + 1)) ≠ e₀ := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hne_i0 h1
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp only [step] at hv1 hv2
          have ht0 : t = 0 := by
            by_cases h0 : t = 0
            · exact h0
            · have hlt : t < k := by omega
              have hmod : ((i₀.val + 1) % k + t) % k = (i₀.val + 1) % k := by
                rw [Nat.add_mod ((i₀.val + 1) % k) t k, Nat.mod_mod, ← Nat.add_mod]; exact hv1
              have hd : k ∣ t := by
                have hq := Nat.div_add_mod ((i₀.val + 1) % k + t) k
                exact ⟨((i₀.val + 1) % k + t) / k, by omega⟩
              have := Nat.le_of_dvd (by omega) hd
              omega
          subst ht0
          have h2mod : (i₀.val + 2) % k = i₀.val := by
            rw [show i₀.val + 1 + (0 + 1) = i₀.val + 2 by omega] at hv2; exact hv2
          have hd : k ∣ 2 := by
            have hq := Nat.div_add_mod (i₀.val + 2) k
            exact ⟨(i₀.val + 2) / k, by omega⟩
          have := Nat.le_of_dvd (by omega) hd
          omega
      have hadj' : G'.Adj (step t) (step (t + 1)) :=
        deleteEdges_adj.mpr ⟨hadjC, by simpa using hne_e⟩
      exact hprev.trans hadj'.reachable
  have hall : ∀ v : Fin k, G'.Reachable (step 0) v := by
    intro v
    let t := (v.val + k - (i₀.val + 1) % k) % k
    have ht : t < k := Nat.mod_lt _ (by omega)
    have hst : step t = v := by
      apply Fin.ext
      dsimp only [step, t]
      have h1 : (i₀.val + 1 + (v.val + k - (i₀.val + 1) % k) % k) % k =
          ((i₀.val + 1) % k + (v.val + k - (i₀.val + 1) % k)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i₀.val + 1) % k), Nat.mod_mod, ← Nat.add_mod]
      have hlt : (i₀.val + 1) % k < k := Nat.mod_lt _ (by omega)
      have hsum : (i₀.val + 1) % k + (v.val + k - (i₀.val + 1) % k) = v.val + k := by omega
      rw [h1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    rw [← hst]
    exact hreach_step t ht
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

private lemma cycleGraph_connected_subgraphs {k : ℕ} (hk : 3 ≤ k) (F : SimpleGraph (Fin k))
    (hFle : F ≤ cycleGraph k) (hFc : F.Connected) :
    F = cycleGraph k ∨ ∃ e ∈ (cycleGraph k).edgeSet, F = (cycleGraph k).deleteEdges {e} := by
  by_cases hfull : F = cycleGraph k
  · exact Or.inl hfull
  · right
    -- Missing edge set is nonempty
    have hmiss : ∃ e ∈ (cycleGraph k).edgeSet, e ∉ F.edgeSet := by
      by_contra hall
      push Not at hall
      apply hfull
      apply SimpleGraph.edgeSet_injective
      exact Set.Subset.antisymm (edgeSet_mono hFle) hall
    obtain ⟨e₁, he₁C, he₁F⟩ := hmiss
    refine ⟨e₁, he₁C, ?_⟩
    -- If there were a second missing edge e₂ ≠ e₁, F would be disconnected!
    by_contra hne_del
    have hmiss2 : ∃ e₂ ∈ (cycleGraph k).edgeSet, e₂ ≠ e₁ ∧ e₂ ∉ F.edgeSet := by
      by_contra hnone
      push Not at hnone
      apply hne_del
      apply SimpleGraph.edgeSet_injective
      ext e
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro heF; exact ⟨edgeSet_mono hFle heF, fun h => he₁F (h ▸ heF)⟩
      · rintro ⟨heC, hne⟩; exact hnone e heC hne
    obtain ⟨e₂, he₂C, hne12, he₂F⟩ := hmiss2
    -- Write e₁ = s(i₁, i₁+1) and e₂ = s(i₂, i₂+1) with i₁ ≠ i₂
    have hrep : ∀ e ∈ (cycleGraph k).edgeSet,
        ∃ i : Fin k, e = s(i, ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, h1 | h2⟩ := (mem_edgeSet _).mp he
        · exact ⟨u, by congr 1; exact Fin.ext h1.symm⟩
        · exact ⟨v, by rw [Sym2.eq_swap]; congr 1; exact Fin.ext h2.symm⟩
    obtain ⟨i₁, rfl⟩ := hrep e₁ he₁C
    obtain ⟨i₂, rfl⟩ := hrep e₂ he₂C
    have hi_ne : i₁ ≠ i₂ := fun h => hne12 (by rw [h])
    -- Define the arc P from (i₁+1)%k to i₂ (inclusive) going forward around the cycle!
    let dist : Fin k → ℕ := fun v => (v.val + k - (i₁.val + 1) % k) % k
    let d₂ := dist i₂
    have hd₂_lt : d₂ < k := Nat.mod_lt _ (by omega)
    have hd₁ : dist i₁ = k - 1 := by
      dsimp only [dist]
      have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
      by_cases hlast : i₁.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast]
        have : i₁.val + k - (i₁.val + 1) = k - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hlast' : i₁.val + 1 = k := by omega
        rw [hlast', Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
        omega
    have hd₂_lt_d₁ : d₂ < k - 1 := by
      by_contra hge
      have heq : dist i₂ = k - 1 := by omega
      have : i₂.val = i₁.val := by
        dsimp only [dist] at heq
        have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
        by_cases hlast : i₁.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlast] at heq
          by_cases hge2 : i₁.val + 1 ≤ i₂.val
          · have hsub : i₂.val + k - (i₁.val + 1) = (i₂.val - (i₁.val + 1)) + k := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · have hsub : i₂.val + k - (i₁.val + 1) < k := by omega
            rw [Nat.mod_eq_of_lt hsub] at heq; omega
        · have hlast' : i₁.val + 1 = k := by omega
          rw [hlast', Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i₂.isLt] at heq
          omega
      exact hi_ne (Fin.ext this.symm)
    let P : Fin k → Prop := fun v => dist v ≤ d₂
    have hPi₂ : P i₂ := le_rfl
    have hnotPi₁ : ¬ P i₁ := by dsimp only [P]; rw [hd₁]; omega
    have hdist_step : ∀ u : Fin k,
        dist ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (dist u + 1) % k := by
      intro u
      dsimp only [dist]
      have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
      by_cases hu : u.val + 1 < k
      · rw [Nat.mod_eq_of_lt hu]
        rw [Nat.add_mod ((u.val + k - (i₁.val + 1) % k) % k) 1 k, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      · have hu' : u.val + 1 = k := by omega
        rw [hu', Nat.mod_self, zero_add]
        have h1 : (u.val + k - (i₁.val + 1) % k + 1) = (k - (i₁.val + 1) % k) + k := by omega
        rw [Nat.add_mod ((u.val + k - (i₁.val + 1) % k) % k) 1 k, Nat.mod_mod, ← Nat.add_mod,
          h1, Nat.add_mod_right]
    have hinv : ∀ u v : Fin k, F.Adj u v → (P u ↔ P v) := by
      have hstep_inv : ∀ u : Fin k,
          F.Adj u ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ →
          (P u ↔ P ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro u hadj
        have hne1 : u ≠ i₁ := fun h => he₁F (by rw [← h]; exact (mem_edgeSet F).mpr hadj)
        have hne2 : u ≠ i₂ := fun h => he₂F (by rw [← h]; exact (mem_edgeSet F).mpr hadj)
        have hdu1 : dist u ≠ k - 1 := by
          intro h
          have : u = i₁ := by
            dsimp only [dist] at h
            have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
            apply Fin.ext
            by_cases hlast : i₁.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlast] at h
              by_cases hge2 : i₁.val + 1 ≤ u.val
              · have hsub : u.val + k - (i₁.val + 1) = (u.val - (i₁.val + 1)) + k := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
              · have hsub : u.val + k - (i₁.val + 1) < k := by omega
                rw [Nat.mod_eq_of_lt hsub] at h; omega
            · have hlast' : i₁.val + 1 = k := by omega
              rw [hlast', Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] at h
              omega
          exact hne1 this
        have hdu2 : dist u ≠ d₂ := by
          intro h
          have : u = i₂ := by
            have h1 : (dist u + (i₁.val + 1) % k) % k = u.val := by
              dsimp only [dist]
              have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show u.val + k - (i₁.val + 1) % k + (i₁.val + 1) % k = u.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
            have h2 : (dist i₂ + (i₁.val + 1) % k) % k = i₂.val := by
              dsimp only [dist]
              have hlt : (i₁.val + 1) % k < k := Nat.mod_lt _ (by omega)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show i₂.val + k - (i₁.val + 1) % k + (i₁.val + 1) % k = i₂.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i₂.isLt]
            exact Fin.ext (by rw [← h1, h, h2])
          exact hne2 this
        dsimp only [P]
        rw [hdist_step u]
        have hdult : dist u < k := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      intro u v hadj
      obtain ⟨_, h1 | h2⟩ := hFle hadj
      · have hv : v = ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
        rw [hv] at hadj ⊢
        exact hstep_inv u hadj
      · have hu : u = ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
        rw [hu] at hadj ⊢
        exact (hstep_inv v hadj.symm).symm
    obtain ⟨q⟩ := hFc i₂ i₁
    have hprop : ∀ {a b : Fin k}, F.Walk a b → (P a ↔ P b) := by
      intro a b w
      induction w with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hinv _ _ hadj).trans ih
    exact hnotPi₁ ((hprop q).mp hPi₂)

/-- Exact connected spanning subgraph count of a necklace / ring of `k` copies of `H`:
`C(C_k[H]) = C(H)^(k - 1) * (C(H) + k * B(H))` for all `k ≥ 3`. -/
theorem ringOfBlocks_connectingCount {k r : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin (r + 2))) :
    connectingCount (edgeSub (cycleGraph k) H) =
      connectingCount H ^ (k - 1) * (connectingCount H + k * sepCountTwo H) := by
  rw [edgeSub_connectingCount (by omega), cycleGraph_edgeSet_ncard hk]
  let ConnC := Finset.univ.filter fun F : SimpleGraph (Fin k) => F ≤ cycleGraph k ∧ F.Connected
  let DelSet := ((cycleGraph k).edgeSet.toFinset).image fun e => (cycleGraph k).deleteEdges {e}
  have hCconn : (cycleGraph k).Connected := by
    have hdel := cycleGraph_delete_one_connected hk ⟨0, by omega⟩
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun u v => (hdel u v).mono (deleteEdges_le _)⟩
  have hConn_eq : ConnC = insert (cycleGraph k) DelSet := by
    ext F
    simp only [ConnC, DelSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨hFle, hFc⟩
      rcases cycleGraph_connected_subgraphs hk F hFle hFc with rfl | ⟨e, he, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, he, rfl⟩
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ⟨le_rfl, hCconn⟩
      · refine ⟨deleteEdges_le _, ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨_, h1 | h2⟩ := (mem_edgeSet _).mp he
          · have hv : v = ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
            rw [hv]; exact cycleGraph_delete_one_connected hk u
          · have hu : u = ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
            rw [hu, Sym2.eq_swap]; exact cycleGraph_delete_one_connected hk v
  have hnotmem : cycleGraph k ∉ DelSet := by
    intro hm
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
    have heC : e ∈ (cycleGraph k).edgeSet := Set.mem_toFinset.mp he
    have he_del : e ∈ ((cycleGraph k).deleteEdges {e}).edgeSet := heq.symm ▸ heC
    rw [edgeSet_deleteEdges] at he_del
    exact he_del.2 rfl
  have hDel_inj : Set.InjOn (fun e : Sym2 (Fin k) => (cycleGraph k).deleteEdges {e})
      ↑((cycleGraph k).edgeSet.toFinset) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    have h1 : e₁ ∈ (cycleGraph k).edgeSet := Set.mem_toFinset.mp (Finset.mem_coe.mp he₁)
    by_contra hne
    have hmem : e₁ ∈ ((cycleGraph k).deleteEdges {e₂}).edgeSet := by
      rw [edgeSet_deleteEdges]; exact ⟨h1, hne⟩
    rw [← heq, edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  have hDel_card : DelSet.card = k := by
    dsimp only [DelSet]
    rw [Finset.card_image_of_injOn hDel_inj, ← Set.ncard_eq_toFinset_card',
      cycleGraph_edgeSet_ncard hk]
  change ∑ F ∈ ConnC, connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (k - F.edgeSet.ncard) = _
  rw [hConn_eq, Finset.sum_insert hnotmem, cycleGraph_edgeSet_ncard hk, Nat.sub_self, pow_zero, mul_one]
  have hDel_sum : ∑ F ∈ DelSet, connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (k - F.edgeSet.ncard) =
      k * (connectingCount H ^ (k - 1) * sepCountTwo H) := by
    have hconst : ∀ F ∈ DelSet,
        connectingCount H ^ F.edgeSet.ncard * sepCountTwo H ^ (k - F.edgeSet.ncard) =
        connectingCount H ^ (k - 1) * sepCountTwo H := by
      intro F hF
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hF
      have heC : e ∈ (cycleGraph k).edgeSet := Set.mem_toFinset.mp he
      have hcard : ((cycleGraph k).deleteEdges {e}).edgeSet.ncard = k - 1 := by
        rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heC,
          cycleGraph_edgeSet_ncard hk]
      rw [hcard, show k - (k - 1) = 1 by omega, pow_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hDel_card]
  rw [hDel_sum]
  have hpowk : connectingCount H ^ k = connectingCount H ^ (k - 1) * connectingCount H := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hpowk]
  ring

private lemma two_pow_sub_two_ge {k : ℕ} (hk : 4 ≤ k) : k ≤ 2 ^ (k - 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k < 4
    · have : k + 1 = 4 := by omega
      rw [this]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
      rw [hpow]
      omega

/-- Universal Necklace / Ring-of-Blocks Theorem: for EVERY `k ≥ 3`, `r : ℕ`, and
2-terminal block `H : SimpleGraph (Fin (r + 2))`, the ring of blocks `C_k[H]` is
half-connected IF AND ONLY IF `k = 3`, `r = 0`, and `H = K_2` (so `C_k[H] ≅ K_3`). -/
theorem ringOfBlocks_half_iff {k r : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin (r + 2))) :
    IsHalfConnected (edgeSub (cycleGraph k) H) ↔ k = 3 ∧ r = 0 ∧ H.Adj (term0 r) (term1 r) := by
  constructor
  · intro hhalf
    unfold IsHalfConnected at hhalf
    rw [edgeSub_edgeSet_ncard, cycleGraph_edgeSet_ncard hk,
      ringOfBlocks_connectingCount hk H] at hhalf
    let C := connectingCount H
    let B := sepCountTwo H
    let m := H.edgeSet.ncard
    change 2 * (C ^ (k - 1) * (C + k * B)) = 2 ^ (k * m) at hhalf
    have hCpos : 0 < C := by
      by_contra h0
      have hC0 : C = 0 := by omega
      rw [hC0, zero_pow (by omega), zero_mul, mul_zero] at hhalf
      exact absurd hhalf.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
    have hCB : C + B ≤ 2 ^ m := by
      dsimp only [C, B, m]; rw [← touchCountTwo_eq_add_sep]; exact touchCountTwo_le_two_pow H
    have hClt : C < 2 ^ m := by
      dsimp only [C, m]
      rw [← all_count H]
      unfold connectingCount
      refine Set.ncard_lt_ncard ⟨fun _ h => h.1, fun hsub => ?_⟩ (Set.toFinite _)
      have hbot : (⊥ : SimpleGraph (Fin (r + 2))).Connected :=
        (hsub (show (⊥ : SimpleGraph (Fin (r + 2))) ≤ H from bot_le)).2
      obtain ⟨w⟩ := hbot (term0 r) (term1 r)
      cases w with
      | cons hadj _ => exact hadj
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      rw [this, pow_zero] at hClt; omega
    -- C and (C + k * B) both divide 2^(k * m - 1), so both are powers of 2
    have hdiv_eq : C ^ (k - 1) * (C + k * B) = 2 ^ (k * m - 1) := by
      have h2pow : 2 ^ (k * m) = 2 * 2 ^ (k * m - 1) := by
        have hkm : 1 ≤ k * m := by nlinarith
        conv_lhs => rw [show k * m = (k * m - 1) + 1 by omega, pow_succ']
      rw [h2pow] at hhalf
      omega
    have hCpow : ∃ c : ℕ, C = 2 ^ c := by
      have hmul : C * (C ^ (k - 2) * (C + k * B)) = 2 ^ (k * m - 1) := by
        have : C ^ (k - 1) = C * C ^ (k - 2) := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        rw [← hdiv_eq, this]; ring
      exact exists_pow_two_of_mul_eq_pow_two hmul
    obtain ⟨c, hc⟩ := hCpow
    obtain ⟨d, hd⟩ := exists_pow_two_of_mul_eq_pow_two (by rw [mul_comm]; exact hdiv_eq)
    have hcle : c ≤ m - 1 := by
      have hlt : 2 ^ c < 2 ^ m := hc ▸ hClt
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      omega
    have hexp : (k - 1) * c + d = k * m - 1 := by
      rw [hd, hc, ← pow_mul, ← pow_add] at hdiv_eq
      have := Nat.pow_right_injective (by omega : 2 ≤ 2) hdiv_eq
      rwa [mul_comm] at this
    have hd_ge : m + k - 2 ≤ d := by
      have h1 : (k - 1) * c ≤ (k - 1) * (m - 1) := Nat.mul_le_mul_left _ hcle
      have h2 : (k - 1) * (m - 1) + (m + k - 2) = k * m - 1 := by
        zify [show 1 ≤ k by omega, show 1 ≤ m by omega,
          show 1 ≤ k * m by nlinarith, show 2 ≤ m + k by omega]
        ring
      omega
    have hupper : 2 ^ d < k * 2 ^ m := by
      rw [← hd]
      have h1 : C + k * B + (k - 1) * C = k * (C + B) := by
        have : (k - 1) * C + C = k * C := by
          calc (k - 1) * C + C = ((k - 1) + 1) * C := by ring
            _ = k * C := by rw [show (k - 1) + 1 = k by omega]
        linarith
      have h2 : k * (C + B) ≤ k * 2 ^ m := Nat.mul_le_mul_left k hCB
      have h3 : 1 ≤ (k - 1) * C := by nlinarith
      omega
    have hlower : 2 ^ (k - 2) * 2 ^ m ≤ 2 ^ d := by
      rw [← pow_add, show k - 2 + m = m + k - 2 by omega]
      exact Nat.pow_le_pow_right (by omega) hd_ge
    have hk_lt : 2 ^ (k - 2) < k := by
      have hlt : 2 ^ (k - 2) * 2 ^ m < k * 2 ^ m := lt_of_le_of_lt hlower hupper
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hk3 : k = 3 := by
      by_contra hne
      have hk4 : 4 ≤ k := by omega
      have := two_pow_sub_two_ge hk4
      omega
    subst hk3
    -- Now k = 3: 2^(m+1) ≤ 2^d < 3 * 2^m forces d = m + 1, c = m - 1, C = B = 2^(m-1), C + B = 2^m
    have hd_eq : d = m + 1 := by
      have hd_le : d ≤ m + 1 := by
        by_contra hgt
        have hge2 : m + 2 ≤ d := by omega
        have h4 : 4 * 2 ^ m ≤ 2 ^ d := by
          calc 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hge2
        omega
      omega
    have hc_eq : c = m - 1 := by omega
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hB_eq : B = 2 ^ (m - 1) := by
      have h2d : 2 ^ d = 4 * 2 ^ (m - 1) := by
        rw [hd_eq, show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
      rw [hc, hc_eq, h2d] at hd
      omega
    have hY_full : touchCountTwo H = 2 ^ m := by
      rw [touchCountTwo_eq_add_sep]
      change C + B = 2 ^ m
      rw [hc, hc_eq, hB_eq, h2m]; ring
    have hr0 : r = 0 := by
      by_contra hrne
      have hlt_r : touchCountTwo H < 2 ^ m := touchCountTwo_lt_two_pow (show 1 ≤ r by omega) H
      omega
    subst hr0
    refine ⟨rfl, rfl, ?_⟩
    by_contra hno
    have hempty : H.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ x y =>
        intro hadj
        have hxy : H.Adj x y := (mem_edgeSet H).mp hadj
        have hne : x.val ≠ y.val := fun h => H.ne_of_adj hxy (Fin.ext h)
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1 <;>
          rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
        · omega
        · have hx' : x = term0 0 := Fin.ext hx0
          have hy' : y = term1 0 := Fin.ext hy1
          exact hno (hx' ▸ hy' ▸ hxy)
        · have hy' : y = term0 0 := Fin.ext hy0
          have hx' : x = term1 0 := Fin.ext hx1
          exact hno (hy' ▸ hx' ▸ hxy.symm)
        · omega
    have : m = 0 := by dsimp only [m]; rw [hempty, Set.ncard_empty]
    omega
  · rintro ⟨rfl, rfl, hadj⟩
    unfold IsHalfConnected
    rw [edgeSub_edgeSet_ncard, cycleGraph_edgeSet_ncard (by omega),
      ringOfBlocks_connectingCount (by omega) H]
    have hHtop : H = ⊤ := by
      ext x y
      simp only [top_adj]
      constructor
      · exact H.ne_of_adj
      · intro hne
        have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1 <;>
          rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
        · omega
        · have hx' : x = term0 0 := Fin.ext hx0
          have hy' : y = term1 0 := Fin.ext hy1
          exact hx' ▸ hy' ▸ hadj
        · have hy' : y = term0 0 := Fin.ext hy0
          have hx' : x = term1 0 := Fin.ext hx1
          exact hy' ▸ hx' ▸ hadj.symm
        · omega
    have hHm : H.edgeSet.ncard = 1 := by
      rw [hHtop]
      have hset : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(term0 0, term1 0)} := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeSet, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · intro hne
            have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
            rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1 <;>
              rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
            · omega
            · exact Or.inl ⟨Fin.ext hx0, Fin.ext hy1⟩
            · exact Or.inr ⟨Fin.ext hx1, Fin.ext hy0⟩
            · omega
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (intro h; have := congrArg Fin.val h; dsimp only [term0, term1] at this; omega)
      rw [hset, Set.ncard_singleton]
    have hHC : connectingCount H = 1 := by
      rw [hHtop]
      unfold connectingCount
      have hset : {A : SimpleGraph (Fin 2) | A ≤ ⊤ ∧ A.Connected} = {⊤} := by
        ext A
        simp only [Set.mem_ofPred_eq, le_top, true_and, Set.mem_singleton_iff]
        constructor
        · intro hc
          ext x y
          simp only [top_adj]
          constructor
          · exact A.ne_of_adj
          · intro hne
            obtain ⟨w⟩ := hc x y
            cases w with
            | nil => exact False.elim (hne rfl)
            | @cons _ z _ hxz _ =>
              have hz : z = y := by
                have h1 : x.val ≠ z.val := fun h => A.ne_of_adj hxz (Fin.ext h)
                have h2 : x.val ≠ y.val := fun h => hne (Fin.ext h)
                exact Fin.ext (by omega)
              exact hz ▸ hxz
        · rintro rfl
          have : Nonempty (Fin 2) := ⟨term0 0⟩
          refine ⟨fun u v => ?_⟩
          by_cases huv : u = v
          · rw [huv]
          · exact (show (⊤ : SimpleGraph (Fin 2)).Adj u v from huv).reachable
      rw [hset, Set.ncard_singleton]
    have hHB : sepCountTwo H = 1 := by
      rw [hHtop]
      unfold sepCountTwo
      have hset : {A : SimpleGraph (Fin 2) | A ≤ ⊤ ∧ TouchesTwo A ∧ ¬ A.Reachable (term0 0) (term1 0)} = {⊥} := by
        ext A
        simp only [Set.mem_ofPred_eq, le_top, true_and, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, hnr⟩
          ext x y
          simp only [bot_adj, iff_false]
          intro hxy
          have hval : x.val ≠ y.val := fun h => A.ne_of_adj hxy (Fin.ext h)
          rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1 <;>
            rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
          · omega
          · have hx' : x = term0 0 := Fin.ext hx0
            have hy' : y = term1 0 := Fin.ext hy1
            exact hnr (hx' ▸ hy' ▸ hxy.reachable)
          · have hy' : y = term0 0 := Fin.ext hy0
            have hx' : x = term1 0 := Fin.ext hx1
            exact hnr (hy' ▸ hx' ▸ hxy.symm.reachable)
          · omega
        · rintro rfl
          refine ⟨fun v => ?_, ?_⟩
          · rcases (show v.val = 0 ∨ v.val = 1 by omega) with h0 | h1
            · exact Or.inl (by rw [show v = term0 0 from Fin.ext h0])
            · exact Or.inr (by rw [show v = term1 0 from Fin.ext h1])
          · rintro ⟨w⟩
            cases w with
            | cons hadj _ => exact hadj
      rw [hset, Set.ncard_singleton]
    rw [hHm, hHC, hHB]
    norm_num

/-- Exact classification of half-connected cycles `C_k` (`k ≥ 3`): `IsHalfConnected (cycleGraph k) ↔ k = 3`. -/
theorem cycleGraph_half_iff {k : ℕ} (hk : 3 ≤ k) :
    IsHalfConnected (cycleGraph k) ↔ k = 3 := by
  have hcnt : connectingCount (cycleGraph k) = k + 1 := by
    let ConnC := Finset.univ.filter fun F : SimpleGraph (Fin k) => F ≤ cycleGraph k ∧ F.Connected
    let DelSet := ((cycleGraph k).edgeSet.toFinset).image fun e => (cycleGraph k).deleteEdges {e}
    have hCconn : (cycleGraph k).Connected := by
      have hdel := cycleGraph_delete_one_connected hk ⟨0, by omega⟩
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      exact ⟨fun u v => (hdel u v).mono (deleteEdges_le _)⟩
    have hConn_eq : ConnC = insert (cycleGraph k) DelSet := by
      ext F
      simp only [ConnC, DelSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, Set.mem_toFinset]
      constructor
      · rintro ⟨hFle, hFc⟩
        rcases cycleGraph_connected_subgraphs hk F hFle hFc with rfl | ⟨e, he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, he, rfl⟩
      · rintro (rfl | ⟨e, he, rfl⟩)
        · exact ⟨le_rfl, hCconn⟩
        · refine ⟨deleteEdges_le _, ?_⟩
          induction e using Sym2.ind with
          | _ u v =>
            obtain ⟨_, h1 | h2⟩ := (mem_edgeSet _).mp he
            · have hv : v = ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
              rw [hv]; exact cycleGraph_delete_one_connected hk u
            · have hu : u = ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
              rw [hu, Sym2.eq_swap]; exact cycleGraph_delete_one_connected hk v
    have hnotmem : cycleGraph k ∉ DelSet := by
      intro hm
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      have heC : e ∈ (cycleGraph k).edgeSet := Set.mem_toFinset.mp he
      have he_del : e ∈ ((cycleGraph k).deleteEdges {e}).edgeSet := heq.symm ▸ heC
      rw [edgeSet_deleteEdges] at he_del
      exact he_del.2 rfl
    have hDel_inj : Set.InjOn (fun e : Sym2 (Fin k) => (cycleGraph k).deleteEdges {e})
        ↑((cycleGraph k).edgeSet.toFinset) := by
      intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      have h1 : e₁ ∈ (cycleGraph k).edgeSet := Set.mem_toFinset.mp (Finset.mem_coe.mp he₁)
      by_contra hne
      have hmem : e₁ ∈ ((cycleGraph k).deleteEdges {e₂}).edgeSet := by
        rw [edgeSet_deleteEdges]; exact ⟨h1, hne⟩
      rw [← heq, edgeSet_deleteEdges] at hmem
      exact hmem.2 rfl
    have hDel_card : DelSet.card = k := by
      dsimp only [DelSet]
      rw [Finset.card_image_of_injOn hDel_inj, ← Set.ncard_eq_toFinset_card',
        cycleGraph_edgeSet_ncard hk]
    have hcc : connectingCount (cycleGraph k) = ConnC.card := by
      unfold connectingCount; rw [← Set.ncard_coe_finset ConnC]; congr 1; ext F; simp [ConnC]
    rw [hcc, hConn_eq, Finset.card_insert_of_notMem hnotmem, hDel_card]
  unfold IsHalfConnected
  rw [hcnt, cycleGraph_edgeSet_ncard hk]
  constructor
  · intro heq
    by_contra hne
    have hk4 : 4 ≤ k := by omega
    have hpow := two_pow_sub_two_ge hk4
    have h2k : 2 ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
      ring
    omega
  · rintro rfl; norm_num

/-- The `l`-edge path block `P_{l+1}` on `Fin ((l - 1) + 2)` (`l ≥ 2`), with terminals
`0` and `1` at opposite ends of the path `0 — 2 — 3 — ... — l — 1`. -/
def pathBlock (l : ℕ) : SimpleGraph (Fin ((l - 1) + 2)) :=
  SimpleGraph.fromRel fun u v : Fin ((l - 1) + 2) =>
    -- order along path: pos(0) = 0, pos(2) = 1, ..., pos(l) = l-1, pos(1) = l
    (if u.val = 0 then 0 else if u.val = 1 then l else u.val - 1) + 1 =
    (if v.val = 0 then 0 else if v.val = 1 then l else v.val - 1)

private def pathPos (l : ℕ) (v : Fin ((l - 1) + 2)) : ℕ :=
  if v.val = 0 then 0 else if v.val = 1 then l else v.val - 1

private lemma pathPos_lt {l : ℕ} (hl : 2 ≤ l) (v : Fin ((l - 1) + 2)) : pathPos l v ≤ l := by
  unfold pathPos
  split_ifs <;> omega

private lemma pathPos_inj {l : ℕ} (hl : 2 ≤ l) {u v : Fin ((l - 1) + 2)}
    (h : pathPos l u = pathPos l v) : u = v := by
  unfold pathPos at h
  split_ifs at h <;> exact Fin.ext (by omega)

private def pathVert {l : ℕ} (hl : 2 ≤ l) (i : Fin (l + 1)) : Fin ((l - 1) + 2) :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if hl' : i.val = l then ⟨1, by omega⟩
  else ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma pathPos_pathVert {l : ℕ} (hl : 2 ≤ l) (i : Fin (l + 1)) :
    pathPos l (pathVert hl i) = i.val := by
  unfold pathPos pathVert
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases hl' : i.val = l
    · have hl0 : l ≠ 0 := by omega
      simp [hl', hl0]
    · simp only [h0, hl', ↓reduceDIte]
      have hi : 1 ≤ i.val := by omega
      rw [if_neg (by omega), if_neg (by omega)]
      omega

private lemma pathBlock_adj_iff {l : ℕ} (_hl : 2 ≤ l) (u v : Fin ((l - 1) + 2)) :
    (pathBlock l).Adj u v ↔ pathPos l u + 1 = pathPos l v ∨ pathPos l v + 1 = pathPos l u := by
  unfold pathBlock pathPos
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun heq => by subst heq; omega, h⟩

private lemma pathBlock_edgeSet_ncard {l : ℕ} (hl : 2 ≤ l) :
    (pathBlock l).edgeSet.ncard = l := by
  let f : Fin l → Sym2 (Fin ((l - 1) + 2)) :=
    fun i => s(pathVert hl ⟨i.val, by omega⟩, pathVert hl ⟨i.val + 1, by omega⟩)
  trans (Set.univ : Set (Fin l)).ncard
  · symm
    refine Set.ncard_congr (fun i _ => f i) ?_ ?_ ?_
    · intro i _
      rw [mem_edgeSet, pathBlock_adj_iff hl, pathPos_pathVert hl, pathPos_pathVert hl]
      exact Or.inl rfl
    · intro i j _ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hp := congrArg (pathPos l) h1
        rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp
        exact Fin.ext hp
      · have hp1 := congrArg (pathPos l) h1
        have hp2 := congrArg (pathPos l) h2
        rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp1 hp2
        dsimp only at hp1 hp2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := (pathBlock_adj_iff hl u v).mp ((mem_edgeSet _).mp he)
        have hpu := pathPos_lt hl u
        have hpv := pathPos_lt hl v
        rcases hadj with h1 | h2
        · refine ⟨⟨pathPos l u, by omega⟩, trivial, ?_⟩
          dsimp only [f]
          have hu : pathVert hl ⟨pathPos l u, by omega⟩ = u :=
            pathPos_inj hl (pathPos_pathVert hl _)
          have hv : pathVert hl ⟨pathPos l u + 1, by omega⟩ = v :=
            pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h1)
          rw [hu, hv]
        · refine ⟨⟨pathPos l v, by omega⟩, trivial, ?_⟩
          dsimp only [f]
          have hv : pathVert hl ⟨pathPos l v, by omega⟩ = v :=
            pathPos_inj hl (pathPos_pathVert hl _)
          have hu : pathVert hl ⟨pathPos l v + 1, by omega⟩ = u :=
            pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h2)
          rw [hv, hu, Sym2.eq_swap]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma pathBlock_reach_prefix {l : ℕ} (hl : 2 ≤ l) {A : SimpleGraph (Fin ((l - 1) + 2))}
    {j : ℕ} (hj : j ≤ l)
    (hstep : ∀ i : ℕ, (hi : i < j) →
      A.Adj (pathVert hl ⟨i, by omega⟩) (pathVert hl ⟨i + 1, by omega⟩)) :
    ∀ t : ℕ, (ht : t ≤ j) → A.Reachable (term0 (l - 1)) (pathVert hl ⟨t, by omega⟩) := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : pathVert hl ⟨0, by omega⟩ = term0 (l - 1) := by
      apply Fin.ext; unfold pathVert term0; simp
    rw [h0]
  | succ t ih =>
    intro ht
    exact (ih (by omega)).trans (hstep t (by omega)).reachable

private lemma pathBlock_reach_suffix {l : ℕ} (hl : 2 ≤ l) {A : SimpleGraph (Fin ((l - 1) + 2))}
    {j : ℕ} (_hj : j ≤ l)
    (hstep : ∀ i : ℕ, (hi : j ≤ i) → (hi2 : i < l) →
      A.Adj (pathVert hl ⟨i, by omega⟩) (pathVert hl ⟨i + 1, by omega⟩)) :
    ∀ d : ℕ, (hd : j + d ≤ l) → A.Reachable (term1 (l - 1)) (pathVert hl ⟨l - d, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro _
    have h1 : pathVert hl ⟨l - 0, by omega⟩ = term1 (l - 1) := by
      apply Fin.ext; unfold pathVert term1; simp [show l ≠ 0 by omega]
    rw [h1]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hadj := hstep (l - (d + 1)) (by omega) (by omega)
    have heq : (⟨l - (d + 1) + 1, by omega⟩ : Fin (l + 1)) = ⟨l - d, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq] at hadj
    exact hprev.trans hadj.symm.reachable

private lemma pathBlock_no_jump {l : ℕ} (hl : 2 ≤ l) {A : SimpleGraph (Fin ((l - 1) + 2))}
    (hAle : A ≤ pathBlock l) {i : ℕ} (hi : i < l)
    (hmiss : ¬ A.Adj (pathVert hl ⟨i, by omega⟩) (pathVert hl ⟨i + 1, by omega⟩))
    {u v : Fin ((l - 1) + 2)} (hreach : A.Reachable u v) :
    pathPos l u ≤ i ↔ pathPos l v ≤ i := by
  obtain ⟨q⟩ := hreach
  induction q with
  | nil => exact Iff.rfl
  | @cons a b c hadj _ ih =>
    have hadjP := (pathBlock_adj_iff hl a b).mp (hAle hadj)
    have hstep : pathPos l a ≤ i ↔ pathPos l b ≤ i := by
      rcases hadjP with h1 | h2
      · constructor
        · intro ha
          by_contra hb
          have hpa : pathPos l a = i := by omega
          have hpb : pathPos l b = i + 1 := by omega
          have hae : a = pathVert hl ⟨i, by omega⟩ := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact hpa)
          have hbe : b = pathVert hl ⟨i + 1, by omega⟩ := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact hpb)
          exact hmiss (hae ▸ hbe ▸ hadj)
        · intro hb; omega
      · constructor
        · intro ha; omega
        · intro hb
          by_contra ha
          have hpb : pathPos l b = i := by omega
          have hpa : pathPos l a = i + 1 := by omega
          have hbe : b = pathVert hl ⟨i, by omega⟩ := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact hpb)
          have hae : a = pathVert hl ⟨i + 1, by omega⟩ := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact hpa)
          exact hmiss (hbe ▸ hae ▸ hadj.symm)
    exact hstep.trans ih

private lemma pathBlock_connectingCount {l : ℕ} (hl : 2 ≤ l) :
    connectingCount (pathBlock l) = 1 := by
  unfold connectingCount
  have hset : {A : SimpleGraph (Fin ((l - 1) + 2)) | A ≤ pathBlock l ∧ A.Connected} = {pathBlock l} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAle, hAc⟩
      apply le_antisymm hAle
      intro u v huv
      have hadjP := (pathBlock_adj_iff hl u v).mp huv
      have hpu := pathPos_lt hl u
      have hpv := pathPos_lt hl v
      by_contra hnot
      rcases hadjP with h1 | h2
      · have hmiss : ¬ A.Adj (pathVert hl ⟨pathPos l u, by omega⟩) (pathVert hl ⟨pathPos l u + 1, by omega⟩) := by
          have hu : pathVert hl ⟨pathPos l u, by omega⟩ = u := pathPos_inj hl (pathPos_pathVert hl _)
          have hv : pathVert hl ⟨pathPos l u + 1, by omega⟩ = v := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h1)
          rwa [hu, hv]
        have hiff := pathBlock_no_jump hl hAle (i := pathPos l u) (by omega) hmiss (hAc u v)
        omega
      · have hmiss : ¬ A.Adj (pathVert hl ⟨pathPos l v, by omega⟩) (pathVert hl ⟨pathPos l v + 1, by omega⟩) := by
          have hv : pathVert hl ⟨pathPos l v, by omega⟩ = v := pathPos_inj hl (pathPos_pathVert hl _)
          have hu : pathVert hl ⟨pathPos l v + 1, by omega⟩ = u := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h2)
          rw [hv, hu]; exact fun h => hnot h.symm
        have hiff := pathBlock_no_jump hl hAle (i := pathPos l v) (by omega) hmiss (hAc v u)
        omega
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      have : Nonempty (Fin ((l - 1) + 2)) := ⟨term0 (l - 1)⟩
      have hall := pathBlock_reach_prefix hl (A := pathBlock l) (j := l) le_rfl (fun i hi => by
        rw [pathBlock_adj_iff hl, pathPos_pathVert hl, pathPos_pathVert hl]; exact Or.inl rfl)
      have h0 : ∀ v : Fin ((l - 1) + 2), (pathBlock l).Reachable (term0 (l - 1)) v := by
        intro v
        have hv : pathVert hl ⟨pathPos l v, by have := pathPos_lt hl v; omega⟩ = v :=
          pathPos_inj hl (pathPos_pathVert hl _)
        rw [← hv]
        exact hall (pathPos l v) (pathPos_lt hl v)
      exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  rw [hset, Set.ncard_singleton]

private lemma pathBlock_sepCountTwo {l : ℕ} (hl : 2 ≤ l) :
    sepCountTwo (pathBlock l) = l := by
  unfold sepCountTwo
  let f : Fin l → SimpleGraph (Fin ((l - 1) + 2)) := fun i =>
    (pathBlock l).deleteEdges {s(pathVert hl ⟨i.val, by omega⟩, pathVert hl ⟨i.val + 1, by omega⟩)}
  trans (Set.univ : Set (Fin l)).ncard
  · symm
    refine Set.ncard_congr (fun i _ => f i) ?_ ?_ ?_
    · intro i _
      refine ⟨deleteEdges_le _, fun v => ?_, ?_⟩
      · have hpv := pathPos_lt hl v
        have hv : pathVert hl ⟨pathPos l v, by omega⟩ = v := pathPos_inj hl (pathPos_pathVert hl _)
        by_cases hle : pathPos l v ≤ i.val
        · left
          rw [← hv]
          exact pathBlock_reach_prefix hl (j := i.val) (by omega) (fun t ht => by
            refine deleteEdges_adj.mpr ⟨?_, ?_⟩
            · rw [pathBlock_adj_iff hl, pathPos_pathVert hl, pathPos_pathVert hl]; exact Or.inl rfl
            · intro hmem
              rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
              · have hp := congrArg (pathPos l) h1; rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp; dsimp only at hp; omega
              · have hp1 := congrArg (pathPos l) h1; rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp1; dsimp only at hp1; omega)
            (pathPos l v) hle
        · right
          have hgeq : i.val + 1 ≤ pathPos l v := by omega
          have hd : i.val + 1 + (l - pathPos l v) ≤ l := by omega
          have hv2 : pathVert hl ⟨l - (l - pathPos l v), by omega⟩ = v := by
            have : (⟨l - (l - pathPos l v), by omega⟩ : Fin (l + 1)) = ⟨pathPos l v, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [this, hv]
          rw [← hv2]
          exact pathBlock_reach_suffix hl (j := i.val + 1) (by omega) (fun t ht1 ht2 => by
            refine deleteEdges_adj.mpr ⟨?_, ?_⟩
            · rw [pathBlock_adj_iff hl, pathPos_pathVert hl, pathPos_pathVert hl]; exact Or.inl rfl
            · intro hmem
              rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨_, h2⟩
              · have hp := congrArg (pathPos l) h1; rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp; dsimp only at hp; omega
              · have hp := congrArg (pathPos l) h2; rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp; dsimp only at hp; omega)
            (l - pathPos l v) hd
      · intro h01
        have hmiss : ¬ (f i).Adj (pathVert hl ⟨i.val, by omega⟩) (pathVert hl ⟨i.val + 1, by omega⟩) := by
          intro h; exact (deleteEdges_adj.mp h).2 rfl
        have hiff := pathBlock_no_jump hl (deleteEdges_le _) i.isLt hmiss h01
        have hp0 : pathPos l (term0 (l - 1)) = 0 := by simp [pathPos, term0]
        have hp1 : pathPos l (term1 (l - 1)) = l := by simp [pathPos, term1]
        rw [hp0, hp1] at hiff
        omega
    · intro i j _ _ heq
      by_contra hne
      have hadj : (f j).Adj (pathVert hl ⟨i.val, by omega⟩) (pathVert hl ⟨i.val + 1, by omega⟩) := by
        refine deleteEdges_adj.mpr ⟨?_, ?_⟩
        · rw [pathBlock_adj_iff hl, pathPos_pathVert hl, pathPos_pathVert hl]; exact Or.inl rfl
        · intro hmem
          rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hp := congrArg (pathPos l) h1; rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp
            exact hne (Fin.ext hp)
          · have hp1 := congrArg (pathPos l) h1; have hp2 := congrArg (pathPos l) h2
            rw [pathPos_pathVert hl, pathPos_pathVert hl] at hp1 hp2; dsimp only at hp1 hp2; omega
      rw [← heq] at hadj
      exact (deleteEdges_adj.mp hadj).2 rfl
    · intro A ⟨hAle, hAtouch, hA01⟩
      have hex : ∃ i : Fin l, ¬ A.Adj (pathVert hl ⟨i.val, by omega⟩) (pathVert hl ⟨i.val + 1, by omega⟩) := by
        by_contra hall
        push Not at hall
        have h01 := pathBlock_reach_prefix hl (A := A) (j := l) le_rfl (fun i hi => hall ⟨i, hi⟩) l le_rfl
        have h1 : pathVert hl ⟨l, by omega⟩ = term1 (l - 1) := by
          apply Fin.ext; unfold pathVert term1; simp [show l ≠ 0 by omega]
        exact hA01 (h1 ▸ h01)
      obtain ⟨i, hi_miss⟩ := hex
      refine ⟨i, trivial, ?_⟩
      ext u v
      constructor
      · intro hadjF
        obtain ⟨hP, hne_e⟩ := deleteEdges_adj.mp hadjF
        by_contra hnotA
        have hadjP := (pathBlock_adj_iff hl u v).mp hP
        have hpu := pathPos_lt hl u
        have hpv := pathPos_lt hl v
        have hj_ex : ∃ j : Fin l, j ≠ i ∧
            ¬ A.Adj (pathVert hl ⟨j.val, by omega⟩) (pathVert hl ⟨j.val + 1, by omega⟩) := by
          rcases hadjP with h1 | h2
          · let j : Fin l := ⟨pathPos l u, by omega⟩
            have hu : pathVert hl ⟨j.val, by omega⟩ = u := pathPos_inj hl (pathPos_pathVert hl _)
            have hv : pathVert hl ⟨j.val + 1, by omega⟩ = v := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h1)
            refine ⟨j, fun hji => hne_e (by rw [← hji, hu, hv]; rfl), ?_⟩
            rwa [hu, hv]
          · let j : Fin l := ⟨pathPos l v, by omega⟩
            have hv : pathVert hl ⟨j.val, by omega⟩ = v := pathPos_inj hl (pathPos_pathVert hl _)
            have hu : pathVert hl ⟨j.val + 1, by omega⟩ = u := pathPos_inj hl (by rw [pathPos_pathVert hl]; exact h2)
            refine ⟨j, fun hji => hne_e (by rw [← hji, hv, hu, Sym2.eq_swap]; rfl), ?_⟩
            rw [hv, hu]; exact fun h => hnotA h.symm
        obtain ⟨j, hji, hj_miss⟩ := hj_ex
        have hp0 : pathPos l (term0 (l - 1)) = 0 := by simp [pathPos, term0]
        have hp1 : pathPos l (term1 (l - 1)) = l := by simp [pathPos, term1]
        rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
        · let w := pathVert hl ⟨j.val + 1, by omega⟩
          have hpw : pathPos l w = j.val + 1 := pathPos_pathVert hl _
          rcases hAtouch w with h0w | h1w
          · have hiff := pathBlock_no_jump hl hAle j.isLt hj_miss h0w
            rw [hp0, hpw] at hiff; omega
          · have hiff := pathBlock_no_jump hl hAle i.isLt hi_miss h1w
            rw [hp1, hpw] at hiff; omega
        · let w := pathVert hl ⟨i.val + 1, by omega⟩
          have hpw : pathPos l w = i.val + 1 := pathPos_pathVert hl _
          rcases hAtouch w with h0w | h1w
          · have hiff := pathBlock_no_jump hl hAle i.isLt hi_miss h0w
            rw [hp0, hpw] at hiff; omega
          · have hiff := pathBlock_no_jump hl hAle j.isLt hj_miss h1w
            rw [hp1, hpw] at hiff; omega
      · intro hAuv
        refine deleteEdges_adj.mpr ⟨hAle hAuv, fun hmem => ?_⟩
        rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hi_miss hAuv
        · exact hi_miss hAuv.symm
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact connected spanning subgraph count of the `l`-fold edge subdivision `G[P_{l+1}]`:
`C(G[P_{l+1}]) = ∑_{F ≤ G, F.Connected} l^(|E(G)| - |E(F)|)`. -/
theorem subdivision_connectingCount {N l : ℕ} (hN : 1 ≤ N) (hl : 2 ≤ l)
    (G : SimpleGraph (Fin N)) :
    connectingCount (edgeSub G (pathBlock l)) =
      ∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
        l ^ (G.edgeSet.ncard - F.edgeSet.ncard) := by
  rw [edgeSub_connectingCount hN G (pathBlock l), pathBlock_connectingCount hl,
    pathBlock_sepCountTwo hl]
  simp

private lemma add_one_le_two_pow_sub_one {l : ℕ} (hl : 3 ≤ l) : l + 1 ≤ 2 ^ (l - 1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h3 : l < 3
    · have : l + 1 = 3 := by omega
      rw [this]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (l + 1 - 1) = 2 * 2 ^ (l - 1) := by
        rw [show l + 1 - 1 = (l - 1) + 1 by omega, pow_succ']
      rw [hpow]
      omega

/-- Universal `l`-Subdivision Exclusion: for EVERY `N ≥ 2`, EVERY graph
`G : SimpleGraph (Fin N)`, and EVERY subdivision length `l ≥ 2`, the `l`-fold
subdivision `G[P_{l+1}]` is NEVER half-connected. -/
theorem subdivision_not_half {N l : ℕ} (hN : 2 ≤ N) (hl : 2 ≤ l)
    (G : SimpleGraph (Fin N)) :
    ¬ IsHalfConnected (edgeSub G (pathBlock l)) := by
  by_cases hGe0 : G.edgeSet.ncard = 0
  · -- G has 0 edges and N ≥ 2, so G is disconnected => C(G[P_{l+1}]) = 0
    intro hhalf
    unfold IsHalfConnected at hhalf
    rw [subdivision_connectingCount (by omega) hl G] at hhalf
    have hempty : (Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro F _ ⟨hFle, hFc⟩
      obtain ⟨w⟩ := hFc ⟨0, by omega⟩ ⟨1, by omega⟩
      cases w with
      | cons hadj _ =>
        have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨s(⟨0, by omega⟩, _), (mem_edgeSet G).mpr (hFle hadj)⟩
        omega
    rw [hempty, Finset.sum_empty, mul_zero] at hhalf
    exact absurd hhalf.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  · have hGe1 : 1 ≤ G.edgeSet.ncard := by omega
    by_cases hl2 : l = 2
    · subst hl2
      exact edgeSub_odd_not_half hN G (pathBlock 2) hGe1
        (by rw [pathBlock_edgeSet_ncard (by omega)]; omega)
        (by rw [pathBlock_connectingCount (by omega)])
        (by rw [pathBlock_sepCountTwo (by omega)])
    · have hl3 : 3 ≤ l := by omega
      by_cases hGe2 : 2 ≤ G.edgeSet.ncard
      · refine edgeSub_low_touch_not_half hN G (pathBlock l) hGe2
          (by rw [pathBlock_edgeSet_ncard hl]; omega) ?_
        rw [touchCountTwo_eq_add_sep, pathBlock_connectingCount hl, pathBlock_sepCountTwo hl,
          pathBlock_edgeSet_ncard hl]
        have hle := add_one_le_two_pow_sub_one hl3
        have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
        rw [hpow]; omega
      · -- |E(G)| = 1 and l ≥ 3: C(G[P_{l+1}]) ≤ 1, while 2^l ≥ 8
        have hGe_eq1 : G.edgeSet.ncard = 1 := by omega
        intro hhalf
        unfold IsHalfConnected at hhalf
        rw [edgeSub_edgeSet_ncard, hGe_eq1, one_mul, pathBlock_edgeSet_ncard hl,
          subdivision_connectingCount (by omega) hl G] at hhalf
        have hle1 : (∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
            l ^ (1 - F.edgeSet.ncard)) ≤ 1 := by
          have hsub : (Finset.univ.filter fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected) ⊆ {G} := by
            intro F hF
            obtain ⟨hFle, hFc⟩ := (Finset.mem_filter.mp hF).2
            rw [Finset.mem_singleton]
            apply SimpleGraph.edgeSet_injective
            have hFpos : 1 ≤ F.edgeSet.ncard := by
              obtain ⟨w⟩ := hFc ⟨0, by omega⟩ ⟨1, by omega⟩
              cases w with
              | cons hadj _ =>
                exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(⟨0, by omega⟩, _), (mem_edgeSet F).mpr hadj⟩
            exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hFle) (by omega) (Set.toFinite _)
          calc (∑ F ∈ Finset.univ.filter (fun F : SimpleGraph (Fin N) => F ≤ G ∧ F.Connected),
                  l ^ (1 - F.edgeSet.ncard))
              ≤ ∑ F ∈ ({G} : Finset _), l ^ (1 - F.edgeSet.ncard) := Finset.sum_le_sum_of_subset hsub
            _ = 1 := by rw [Finset.sum_singleton, hGe_eq1, Nat.sub_self, pow_zero]
        rw [hGe_eq1] at hhalf
        have h2l : 8 ≤ 2 ^ l := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl3
        omega

end OMA.S_half_connected_spanning_subgraphs.ParallelAndRingBooks
