import Reach
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace F03

variable {m : ℕ} {a : ℕ → ℕ}

/-- The drift coordinate `S(n) = t(n) - a(n)` separating the linear clock from the height. -/
def drift (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ := clock m n - a n

/-- For all `n ≥ 2`, the orbit stays strictly below the clock `m * n + (m - 1)`. -/
theorem a_lt_clock (hm : 1 ≤ m) (ha : Orbit m a) : ∀ n, 2 ≤ n → a n < clock m n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [two ha]
    have := clock_ge hm 2
    omega
  | succ n hn ih =>
    have hclk : clock m (n + 1) = clock m n + m := by
      simpa [Nat.mul_one] using clock_add m n 1
    by_cases hz : a n = 0
    · rw [restart ha (by omega) hz, hclk]
      omega
    · have hp : 0 < a n := Nat.pos_of_ne_zero hz
      have hs := step ha (by omega) hp
      omega

theorem drift_restart (ha : Orbit m a) {z : ℕ} (hz : 1 ≤ z) (h0 : a z = 0) :
    drift m a (z + 1) = m := by
  unfold drift
  rw [restart ha hz h0]
  have hclk : clock m (z + 1) = clock m z + m := by
    simpa [Nat.mul_one] using clock_add m z 1
  omega

theorem drift_step (hm : 1 ≤ m) (ha : Orbit m a) {n : ℕ} (hn : 2 ≤ n) (hp : 0 < a n) :
    drift m a (n + 1) = drift m a n + m + Nat.gcd (a n) (clock m n) := by
  have hlt := a_lt_clock hm ha n hn
  have hgle := Nat.gcd_le_left (clock m n) hp
  have hs := step ha (by omega) hp
  rw [← change_gcd] at hs
  have hclk : clock m (n + 1) = clock m n + m := by
    simpa [Nat.mul_one] using clock_add m n 1
  unfold drift
  omega

theorem clock_eq_drift (hm : 1 ≤ m) (ha : Orbit m a) {n : ℕ} (hn : 2 ≤ n) :
    clock m (n + a n) = (m + 1) * a n + drift m a n := by
  have hlt := a_lt_clock hm ha n hn
  have hadd := clock_add m n (a n)
  unfold drift
  have : a n + (clock m n - a n) = clock m n := by omega
  nlinarith

theorem gcd_dvd_drift (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    Nat.gcd (a n) (clock m n) ∣ drift m a n := by
  unfold drift
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem gcd_le_drift (hm : 1 ≤ m) (ha : Orbit m a) {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (a n) (clock m n) ≤ drift m a n := by
  have hlt := a_lt_clock hm ha n hn
  have hpos : 0 < drift m a n := by unfold drift; omega
  exact Nat.le_of_dvd hpos (gcd_dvd_drift m a n)

/-- The clock `m * n + (m - 1)` is always coprime to `m`. -/
theorem clock_coprime_m (hm : 1 ≤ m) (n : ℕ) : Nat.Coprime (clock m n) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd (clock m n) m ∣ clock m n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (clock m n) m ∣ m := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (clock m n) m ∣ m * (n + 1) := dvd_mul_of_dvd_left h2 (n + 1)
  have heq : m * (n + 1) = clock m n + 1 := by
    unfold clock
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq] at h3
  exact (Nat.dvd_add_iff_right h1).mpr h3

/-- Any two consecutive non-unit gcd jumps (with no intervening reset) are pairwise coprime. -/
theorem consecutive_jumps_coprime (hm : 1 ≤ m) (ha : Orbit m a) {n i d r : ℕ}
    (h : Previous m a n i d r) (hi : 0 < a i) :
    Nat.Coprime d (Nat.gcd (a n) (clock m n)) := by
  let g := Nat.gcd (a n) (clock m n)
  let k := Nat.gcd d g
  change k = 1
  apply Nat.dvd_one.mp
  have hkd : k ∣ d := Nat.gcd_dvd_left _ _
  have hkg : k ∣ g := Nat.gcd_dvd_right _ _
  have hdi : d ≤ a i := by
    rw [← h.jump]
    exact Nat.gcd_le_left _ hi
  have hstep : a (i + 1) = a i - d := by
    have hs := step ha (by have := h.index; omega) hi
    rw [← change_gcd, h.jump] at hs
    exact hs
  have hsum : i + a i = (n + a n) + (d - 1) := by
    have := h.distance
    have := h.height
    have := h.large
    omega
  have hT : clock m (i + a i) = clock m (n + a n) + m * (d - 1) := by
    rw [hsum, clock_add]
  have hkdT : d ∣ clock m (i + a i) := by
    rw [← h.jump, change_gcd]
    exact Nat.gcd_dvd_right _ _
  have hkgT : g ∣ clock m (n + a n) := by
    dsimp [g]
    rw [change_gcd]
    exact Nat.gcd_dvd_right _ _
  have hkm : k ∣ m * (d - 1) := by
    have h1 : k ∣ clock m (i + a i) := hkd.trans hkdT
    have h2 : k ∣ clock m (n + a n) := hkg.trans hkgT
    rw [hT] at h1
    exact (Nat.dvd_add_iff_right h2).mpr h1
  have hcop : Nat.Coprime k (d - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd1 : Nat.gcd k (d - 1) ∣ d := (Nat.gcd_dvd_left _ _).trans hkd
    have hd2 : Nat.gcd k (d - 1) ∣ d - 1 := Nat.gcd_dvd_right _ _
    have hsub : d = (d - 1) + 1 := by have := h.large; omega
    rw [hsub] at hd1
    exact (Nat.dvd_add_iff_right hd2).mpr hd1
  have hkm' : k ∣ m := hcop.dvd_of_dvd_mul_right hkm
  have hkclk : k ∣ clock m i := hkd.trans (h.jump ▸ Nat.gcd_dvd_right _ _)
  exact (clock_coprime_m hm i).gcd_eq_one ▸ Nat.dvd_gcd hkclk hkm'

/-- At the very first non-unit jump after any reset, `g * (B - A) = (m + 1) * r + m`,
    forcing `g < (m + 1) * C.minFac ≤ (m + 1) * C`. -/
theorem first_jump_bound (hm : 1 ≤ m) (ha : Orbit m a) {n z d r g A B : ℕ}
    (h : Previous m a n z d r) (hz : a z = 0)
    (hx : a n = g * A) (ht : clock m n = g * B) (hA : 0 < A) (hB : 0 < B) :
    let C := B + m * A
    g * (B - A) = (m + 1) * r + m ∧ g < (m + 1) * C.minFac ∧ g < (m + 1) * C := by
  intro C
  have hzn := h.index
  have hdist := h.distance
  have hht := h.height
  have hres := restart ha (by omega) hz
  have hcz : clock m z = g * A + r := by rw [← hres, hht, hx]
  have hcn : clock m n = clock m z + m * (1 + r) := by
    rw [hdist, Nat.add_assoc, clock_add]
  have hlt := a_lt_clock hm ha n (by omega)
  have hgpos : 0 < g := by
    by_contra hg0
    have : g = 0 := by omega
    rw [this, zero_mul] at ht
    have := clock_ge hm n
    omega
  have hAB : A < B := by
    by_contra hle
    have : g * B ≤ g * A := Nat.mul_le_mul_left g (by omega)
    omega
  have heq : g * (B - A) = (m + 1) * r + m := by
    have hmul : g * A + g * (B - A) = g * B := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hAB)]
    have hlin : g * B = g * A + ((m + 1) * r + m) := by
      rw [← ht, hcn, hcz]; ring
    omega
  have hpb := predecessor_bound ha h hm hx ht hA hB
  have hrl : r < C.minFac := hpb.2.1
  have hgle : g ≤ (m + 1) * r + m := by
    calc
      g = g * 1 := (Nat.mul_one g).symm
      _ ≤ g * (B - A) := Nat.mul_le_mul_left g (by omega)
      _ = (m + 1) * r + m := heq
  have hlt1 : g < (m + 1) * C.minFac := by
    have h1 : (m + 1) * r + m < (m + 1) * (r + 1) := by ring_nf; omega
    have h2 : (m + 1) * (r + 1) ≤ (m + 1) * C.minFac := Nat.mul_le_mul_left (m + 1) hrl
    omega
  have hCpos : 0 < C := by dsimp [C]; omega
  have hlt2 : g < (m + 1) * C := lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left (m + 1) (Nat.minFac_le hCpos))
  exact ⟨heq, hlt1, hlt2⟩

/-- Any common divisor `d ∣ a n` with `clock m (n + a n) = d * M` at the first jump after a reset
    satisfies `d < (m + 1) * M`. In particular, for `m = 8` (`A261308.H2`), `9 * M < d` is impossible. -/
theorem first_jump_no_large_divisor (hm : 1 ≤ m) (ha : Orbit m a) {n z prev r d M : ℕ}
    (h : Previous m a n z prev r) (hz : a z = 0)
    (hpos : 0 < a n) (hd : d ∣ a n) (hT : clock m (n + a n) = d * M) :
    d < (m + 1) * M := by
  let g := Nat.gcd (a n) (clock m n)
  have hd_clk : d ∣ clock m n := by
    have h1 : d ∣ clock m n + m * a n := by rw [← clock_add, hT]; exact dvd_mul_right d M
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd m)).mpr h1
  have hdg : d ∣ g := Nat.dvd_gcd hd hd_clk
  obtain ⟨k, hk⟩ := hdg
  obtain ⟨A, hAeq⟩ := Nat.gcd_dvd_left (a n) (clock m n)
  obtain ⟨B, hBeq⟩ := Nat.gcd_dvd_right (a n) (clock m n)
  change a n = g * A at hAeq
  change clock m n = g * B at hBeq
  have hA : 0 < A := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hAeq; omega)
  have hB : 0 < B := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hBeq; have := clock_ge hm n; have := h.index; have := h.distance; omega)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hk; omega)
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hk; omega)
  have hT' : clock m (n + a n) = g * (B + m * A) := by
    rw [clock_add, hBeq, hAeq]; ring
  have hM : M = k * (B + m * A) := by
    have : d * M = d * (k * (B + m * A)) := by
      calc d * M = clock m (n + a n) := hT.symm
        _ = g * (B + m * A) := hT'
        _ = d * k * (B + m * A) := by rw [hk]
        _ = d * (k * (B + m * A)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hdpos this
  have hfb := (first_jump_bound hm ha h hz hAeq hBeq hA hB).2.2
  have hdle : d ≤ g := by rw [hk]; exact Nat.le_mul_of_pos_right d hkpos
  have hCle : B + m * A ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ hkpos
  calc d ≤ g := hdle
    _ < (m + 1) * (B + m * A) := hfb
    _ ≤ (m + 1) * M := Nat.mul_le_mul_left (m + 1) hCle

/-- For `m = 1` (A261301 / A186253), the first non-unit jump after any reset `z ≥ 2`
    is strictly Rowland-locked: `g = (2 * z + 1).minFac` is always prime. -/
theorem m1_first_jump_prime (ha : Orbit 1 a) {n z d r : ℕ}
    (h : Previous 1 a n z d r) (hz : a z = 0) (hn : 0 < a n)
    (hg1 : 1 < Nat.gcd (a n) (clock 1 n)) :
    Nat.gcd (a n) (clock 1 n) = (2 * z + 1).minFac ∧ (Nat.gcd (a n) (clock 1 n)).Prime := by
  let g := Nat.gcd (a n) (clock 1 n)
  have hzn := h.index
  have hres : a (z + 1) = z := by
    simpa [clock] using restart ha (by omega) hz
  have hsum : n + a n = 2 * z + 1 := by
    have := h.distance; have := h.height; omega
  have hT : clock 1 (n + a n) = 2 * z + 1 := by
    rw [hsum]; unfold clock; omega
  have hg_dvd : g ∣ 2 * z + 1 := by
    dsimp [g]
    rw [change_gcd, hT]
    exact Nat.gcd_dvd_right _ _
  let p := (2 * z + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : 2 * z + 1 ≠ 1)
  have hp_le_g : p ≤ g := Nat.minFac_le_of_dvd hg1 hg_dvd
  have hp_odd : p % 2 = 1 := by
    by_contra hev
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2T : 2 ∣ 2 * z + 1 := h2p.trans (Nat.minFac_dvd _)
    omega
  let j := p / 2
  have hp_eq : 2 * j + 1 = p := by dsimp [j]; omega
  have hp_dvd_zj : p ∣ z - j := by
    have hd1 : p ∣ 2 * z + 1 := Nat.minFac_dvd _
    have hle_j : j ≤ z := by
      have : p ≤ 2 * z + 1 := Nat.minFac_le (by omega)
      omega
    have h2eq : 2 * (z - j) + p = 2 * z + 1 := by omega
    have hd2 : p ∣ 2 * (z - j) := (Nat.dvd_add_iff_left (dvd_refl p)).mpr (h2eq ▸ hd1)
    have hcop2 : Nat.Coprime p 2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : Nat.gcd p 2 ≤ 2 := Nat.gcd_le_right p (by decide)
      have hdvp : Nat.gcd p 2 ∣ p := Nat.gcd_dvd_left _ _
      by_contra hne
      have hpos : 0 < Nat.gcd p 2 := Nat.gcd_pos_of_pos_right p (by decide)
      have h2eq' : Nat.gcd p 2 = 2 := by omega
      rw [h2eq'] at hdvp
      omega
    exact hcop2.dvd_of_dvd_mul_left hd2
  have hr_le : r ≤ j := by
    by_contra! hgt
    have hzj_eq : a n + (r - j) = z - j := by
      have := h.height; omega
    have hcl := h.clear (r - j) (by omega) (by omega)
    rw [hzj_eq, hT] at hcl
    have hdiv : p ∣ Nat.gcd (z - j) (2 * z + 1) := Nat.dvd_gcd hp_dvd_zj (Nat.minFac_dvd _)
    rw [hcl] at hdiv
    have := Nat.le_of_dvd (by decide) hdiv
    have := hp.two_le
    omega
  obtain ⟨A, hAeq⟩ := Nat.gcd_dvd_left (a n) (clock 1 n)
  obtain ⟨B, hBeq⟩ := Nat.gcd_dvd_right (a n) (clock 1 n)
  change a n = g * A at hAeq
  change clock 1 n = g * B at hBeq
  have hA : 0 < A := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hAeq; omega)
  have hB : 0 < B := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hBeq; have := clock_ge (m := 1) le_rfl n; have := h.distance; omega)
  have hfb := (first_jump_bound le_rfl ha h hz hAeq hBeq hA hB).1
  have hAB : 1 ≤ B - A := by
    have hlt := a_lt_clock le_rfl ha n (by have := h.distance; omega)
    by_contra h0
    have : g * B ≤ g * A := Nat.mul_le_mul_left g (by omega)
    omega
  have hg_le_p : g ≤ p := by
    calc g = g * 1 := (Nat.mul_one g).symm
      _ ≤ g * (B - A) := Nat.mul_le_mul_left g hAB
      _ = 2 * r + 1 := by simpa using hfb
      _ ≤ 2 * j + 1 := by omega
      _ = p := hp_eq
  have hgp : g = p := le_antisymm hg_le_p hp_le_g
  exact ⟨hgp, by change g.Prime; rw [hgp]; exact hp⟩

/-- For `m = 1`, `n + a n` is always odd for `n ≥ 3`, unifying unit and jump steps in `(S, T)`. -/
theorem m1_sum_odd (ha : Orbit 1 a) : ∀ n, 3 ≤ n → (n + a n) % 2 = 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 := two ha
    have h3 : a 3 = 2 := by simpa [clock] using restart ha (by decide : 1 ≤ 2) h2
    omega
  | succ n hn ih =>
    by_cases hz : a n = 0
    · have hres : a (n + 1) = n := by simpa [clock] using restart ha (by omega) hz
      omega
    · have hp : 0 < a n := Nat.pos_of_ne_zero hz
      have hs := step ha (by omega) hp
      rw [← change_gcd] at hs
      let g := Nat.gcd (a n) (clock 1 n)
      have hgle : g ≤ a n := Nat.gcd_le_left _ hp
      have hg_dvd : g ∣ n + a n := by
        dsimp [g]
        rw [change_gcd]
        simpa [clock] using Nat.gcd_dvd_right (a n) (clock 1 (n + a n))
      have hg_odd : g % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ n + a n := (Nat.dvd_of_mod_eq_zero (by omega)).trans hg_dvd
        omega
      change a (n + 1) = a n - g at hs
      omega

theorem m1_gcd_eq_drift (ha : Orbit 1 a) {n : ℕ} (hn : 3 ≤ n) :
    Nat.gcd (a n) (clock 1 n) = Nat.gcd (drift 1 a n) (n + a n) := by
  have hodd := m1_sum_odd ha n hn
  have hT : n + a n = 2 * a n + drift 1 a n := by
    simpa [clock] using clock_eq_drift le_rfl ha (n := n) (by omega)
  have hcop2 : Nat.Coprime 2 (n + a n) := by
    rw [Nat.coprime_comm, Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  calc Nat.gcd (a n) (clock 1 n)
      = Nat.gcd (a n) (n + a n) := by rw [change_gcd]; simp [clock]
    _ = Nat.gcd (2 * a n) (n + a n) := (hcop2.gcd_mul_left_cancel (a n)).symm
    _ = Nat.gcd (2 * a n) (drift 1 a n) := by
        rw [hT, Nat.gcd_self_add_right]
    _ = Nat.gcd (drift 1 a n) (2 * a n) := Nat.gcd_comm _ _
    _ = Nat.gcd (drift 1 a n) (n + a n) := by
        rw [hT, Nat.gcd_add_self_right]

/-- Exact sum decomposition of candidate `T = clock m (n + a n)` inside an epoch after reset `z`. -/
theorem epoch_descent (ha : Orbit m a) {z : ℕ} (hz : 2 ≤ z) (h0 : a z = 0)
    (n : ℕ) (hn : z + 1 ≤ n) (hpos : ∀ i, z < i → i < n → 0 < a i) :
    clock m (n + a n) + m * (∑ i ∈ Finset.Ico (z + 1) n, (Nat.gcd (a i) (clock m i) - 1)) =
      (m + 1) * clock m z + m := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    rw [restart ha (by omega) h0, Nat.add_assoc, clock_add]
    have hclk : clock m z + m * (1 + clock m z) = (m + 1) * clock m z + m := by ring
    exact hclk
  | succ k hk ih =>
    have hpi : ∀ i, z < i → i < k → 0 < a i := fun i hi hi' => hpos i hi (by omega)
    have hih := ih hpi
    have hpk := hpos k hk (by omega)
    have hs := step ha (by omega) hpk
    rw [← change_gcd] at hs
    have hgpos := Nat.gcd_pos_of_pos_left (clock m k) hpk
    have hgle := Nat.gcd_le_left (clock m k) hpk
    have hka : k + a k = (k + 1 + a (k + 1)) + (Nat.gcd (a k) (clock m k) - 1) := by omega
    have hclk : clock m (k + a k) =
        clock m (k + 1 + a (k + 1)) + m * (Nat.gcd (a k) (clock m k) - 1) := by
      rw [hka, clock_add]
    rw [Finset.sum_Ico_succ_top hk, Nat.mul_add]
    omega

/-- The accumulated excess `∑ (g_i - 1)` never exceeds the drift `S(n)`. -/
theorem excess_le_drift (hm : 1 ≤ m) (ha : Orbit m a) {z : ℕ} (hz : 2 ≤ z)
    (n : ℕ) (hn : z + 1 ≤ n) (hpos : ∀ i, z < i → i < n → 0 < a i) :
    (∑ i ∈ Finset.Ico (z + 1) n, (Nat.gcd (a i) (clock m i) - 1)) ≤ drift m a n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    exact Nat.zero_le _
  | succ k hk ih =>
    have hpi : ∀ i, z < i → i < k → 0 < a i := fun i hi hi' => hpos i hi (by omega)
    have hih := ih hpi
    have hpk := hpos k hk (by omega)
    have hds := drift_step hm ha (n := k) (by omega) hpk
    rw [Finset.sum_Ico_succ_top hk, hds]
    omega

/-- Number of non-unit jumps strictly inside `[z + 1, n)`. -/
def jumpCount (m : ℕ) (a : ℕ → ℕ) (z n : ℕ) : ℕ :=
  ((Finset.Ico (z + 1) n).filter (fun i => 1 < Nat.gcd (a i) (clock m i))).card

/-- Along any run of `r` unit steps from `i + 1` to `n`, the drift rises by `(m + 1) * r`. -/
theorem drift_unit_run (hm : 1 ≤ m) (ha : Orbit m a) {i r : ℕ} (hi : 2 ≤ i)
    (hpos : ∀ j, j < r → 0 < a (i + 1 + j))
    (hunit : ∀ j, j < r → Nat.gcd (a (i + 1 + j)) (clock m (i + 1 + j)) = 1) :
    drift m a (i + 1 + r) = drift m a (i + 1) + (m + 1) * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (fun j hj => hpos j (by omega)) (fun j hj => hunit j (by omega))
    have hpr := hpos r (by omega)
    have hur := hunit r (by omega)
    have hds := drift_step hm ha (n := i + 1 + r) (by omega) hpr
    rw [hur] at hds
    rw [show i + 1 + (r + 1) = (i + 1 + r) + 1 by omega, hds, h1]
    ring

/-- Exponential upper bound on drift `S(n)` in terms of the number `k` of earlier non-unit jumps
    in a composite-candidate epoch starting at reset `z`. -/
theorem drift_le_exp (hm : 1 ≤ m) (ha : Orbit m a) {z : ℕ} (hz : 2 ≤ z) (h0 : a z = 0) :
    ∀ n, z + 1 ≤ n →
      (∀ i, z < i → i < n → 0 < a i) →
      (∀ i, z < i → i ≤ n → ¬ (clock m (i + a i)).Prime) →
      let T₀ := (m + 1) * clock m z + m
      drift m a n ≤ (2 ^ (jumpCount m a z n + 1) - 1) * ((m + 1) * T₀.sqrt - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hpos hcomp
    let T₀ := (m + 1) * clock m z + m
    have hT₀_ge : 4 ≤ T₀ := by
      have := clock_ge hm z
      dsimp [T₀]; nlinarith
    have hsqrt_ge : 2 ≤ T₀.sqrt := Nat.le_sqrt.mpr (by omega)
    have hms_ge : 4 ≤ (m + 1) * T₀.sqrt := by nlinarith
    obtain ⟨i, d, r, hprev⟩ := previous hm ha n (by omega)
    have hwalk : ∀ u, u ≤ r → a (i + 1 + u) = a n + (r - u) := by
      intro u hu
      induction u with
      | zero => simpa using hprev.height
      | succ u ihu =>
        have hv := ihu (by omega)
        have hcl := hprev.clear (r - u) (by omega) (by omega)
        have hposu : 0 < a (i + 1 + u) := by omega
        have hs := step ha (by have := hprev.index; omega) hposu
        have heq : (i + 1 + u) + a (i + 1 + u) = n + a n := by have := hprev.distance; omega
        rw [heq, hv, hcl] at hs
        rw [show i + 1 + (u + 1) = (i + 1 + u) + 1 by omega, hs]
        omega
    have hi_ge_z : z ≤ i := by
      by_contra! hlt
      have haz := hwalk (z - (i + 1)) (by have := hprev.distance; omega)
      rw [show i + 1 + (z - (i + 1)) = z by omega, h0] at haz
      have := hprev.distance
      omega
    have hunit : ∀ j, j < r → Nat.gcd (a (i + 1 + j)) (clock m (i + 1 + j)) = 1 := by
      intro j hj
      have hv := hwalk j (by omega)
      have heq : (i + 1 + j) + a (i + 1 + j) = n + a n := by have := hprev.distance; omega
      rw [change_gcd, heq, hv]
      exact hprev.clear (r - j) (by omega) (by omega)
    have hrun : drift m a n = drift m a (i + 1) + (m + 1) * r := by
      have hdist := hprev.distance
      have := drift_unit_run hm ha (i := i) (r := r) hprev.index
        (fun j hj => hpos (i + 1 + j) (by omega) (by omega)) hunit
      rwa [← hdist] at this
    have hTn_le : clock m (n + a n) ≤ T₀ := by
      have hdesc := epoch_descent ha hz h0 n hn hpos
      dsimp [T₀]; omega
    have hTn_gt1 : 1 < clock m (n + a n) := by
      have := clock_ge hm (n + a n); omega
    have hr_lt_mf : r < (clock m (n + a n)).minFac :=
      hprev.wait_lt (Nat.minFac_prime (ne_of_gt hTn_gt1)).one_lt (Nat.minFac_dvd _)
    have hmf_le_sqrt : (clock m (n + a n)).minFac ≤ T₀.sqrt := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < clock m (n + a n)) (hcomp n (by omega) le_rfl)
      exact Nat.le_sqrt.mpr (by simpa [sq] using hsq.trans hTn_le)
    have hr_le : r ≤ T₀.sqrt - 1 := by omega
    have hstep_r : m + (m + 1) * r ≤ (m + 1) * T₀.sqrt - 1 := by
      have h1 : (m + 1) * r + m ≤ (m + 1) * (T₀.sqrt - 1) + m := by nlinarith
      have h2 : (m + 1) * (T₀.sqrt - 1) + (m + 1) = (m + 1) * T₀.sqrt := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    let M := (m + 1) * T₀.sqrt - 1
    by_cases hiz : i = z
    · subst hiz
      rw [hrun, drift_restart ha (by omega) h0]
      have hpow : 1 ≤ 2 ^ (jumpCount m a i n + 1) - 1 := by
        have : 2 ≤ 2 ^ (jumpCount m a i n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (jumpCount m a i n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc m + (m + 1) * r ≤ M := hstep_r
        _ = 1 * M := (Nat.one_mul M).symm
        _ ≤ (2 ^ (jumpCount m a i n + 1) - 1) * M := Nat.mul_le_mul_right M hpow
    · have hiz_lt : z + 1 ≤ i := by omega
      have hin_lt : i < n := by have := hprev.distance; omega
      have hih := ih i hin_lt hiz_lt
        (fun j hj hj' => hpos j hj (by omega))
        (fun j hj hj' => hcomp j hj (by omega))
      change drift m a i ≤ (2 ^ (jumpCount m a z i + 1) - 1) * M at hih
      have hpi : 0 < a i := hpos i (by omega) hin_lt
      have hdsi := drift_step hm ha (n := i) (by omega) hpi
      have hgdi := gcd_le_drift hm ha (n := i) (by omega)
      have hjc_lt : jumpCount m a z i + 1 ≤ jumpCount m a z n := by
        unfold jumpCount
        have hsub : (Finset.Ico (z + 1) i).filter (fun j => 1 < Nat.gcd (a j) (clock m j)) ⊂
            (Finset.Ico (z + 1) n).filter (fun j => 1 < Nat.gcd (a j) (clock m j)) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hiz_lt, hin_lt⟩, ?_⟩, ?_⟩
            · rw [hprev.jump]; exact hprev.large
            · simp
          · intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
            obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h3, by omega⟩, h2⟩
        exact Finset.card_lt_card hsub
      have hpow_le : 2 * (2 ^ (jumpCount m a z i + 1) - 1) + 1 ≤ 2 ^ (jumpCount m a z n + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ (jumpCount m a z i + 1) := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (jumpCount m a z i + 2) ≤ 2 ^ (jumpCount m a z n + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ (jumpCount m a z i + 2) = 2 * 2 ^ (jumpCount m a z i + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      calc drift m a n
          = drift m a i + m + Nat.gcd (a i) (clock m i) + (m + 1) * r := by rw [hrun, hdsi]
        _ ≤ 2 * drift m a i + (m + (m + 1) * r) := by omega
        _ ≤ 2 * ((2 ^ (jumpCount m a z i + 1) - 1) * M) + M := by
            have := Nat.mul_le_mul_left 2 hih
            omega
        _ = (2 * (2 ^ (jumpCount m a z i + 1) - 1) + 1) * M := by ring
        _ ≤ (2 ^ (jumpCount m a z n + 1) - 1) * M := Nat.mul_le_mul_right M hpow_le

/-- Universal lower bound on the number of non-unit jumps `k` needed for ANY composite zero `z'`
    after reset `z` (valid uniformly for all `m ≥ 1`, covering all 9 F03 problems). -/
theorem bad_zero_jump_bound (hm : 1 ≤ m) (ha : Orbit m a) {z z' : ℕ}
    (hz : 2 ≤ z) (h0 : a z = 0) (hzz' : z < z')
    (hpos : ∀ i, z < i → i < z' → 0 < a i)
    (h0' : a z' = 0) (hbad : ¬ (clock m z').Prime) :
    let T₀ := (m + 1) * clock m z + m
    let k := jumpCount m a z z'
    T₀ ≤ (m + 1) * (2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1) ∧
    T₀ < (m + 1) ^ 4 * 4 ^ (k + 1) := by
  intro T₀ k
  have hcomp : ∀ i, z < i → i ≤ z' → ¬ (clock m (i + a i)).Prime := by
    intro i hi hiz' hpr
    have hlt : a i < (clock m (i + a i)).minFac := by
      rw [hpr.minFac_eq]
      have h1 := a_lt_clock hm ha i (by omega)
      have h2 := clock_add m i (a i)
      omega
    have hterm := (terminal ha (by omega : 1 ≤ i) hpr.one_lt).mpr hlt
    by_cases hle : z' ≤ i + a i
    · have hz'eq := hterm (z' - i) (by omega)
      rw [show i + (z' - i) = z' by omega, h0'] at hz'eq
      have : i + a i = z' := by omega
      rw [this] at hpr
      exact hbad hpr
    · have hz0 := hterm (a i) le_rfl
      rw [Nat.sub_self] at hz0
      have := hpos (i + a i) (by omega) (by omega)
      omega
  have hdrift := drift_le_exp hm ha hz h0 z' (by omega) hpos hcomp
  have hdrift_eq : drift m a z' = clock m z' := by unfold drift; rw [h0', Nat.sub_zero]
  have hdesc := epoch_descent ha hz h0 z' (by omega) hpos
  have hex := excess_le_drift hm ha hz z' (by omega) hpos
  rw [h0', Nat.add_zero] at hdesc
  rw [hdrift_eq] at hdrift hex
  have hT₀_le_m1 : T₀ ≤ (m + 1) * clock m z' := by
    dsimp [T₀]
    nlinarith
  have h1 : T₀ ≤ (m + 1) * (2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1) := by
    calc T₀ ≤ (m + 1) * clock m z' := hT₀_le_m1
      _ ≤ (m + 1) * ((2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1)) := Nat.mul_le_mul_left _ hdrift
      _ = (m + 1) * (2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1) := by ring
  have hT₀_ge : 4 ≤ T₀ := by dsimp [T₀]; have := clock_ge hm z; nlinarith
  have hsqrt_ge : 2 ≤ T₀.sqrt := Nat.le_sqrt.mpr (by omega)
  have hms_ge : 4 ≤ (m + 1) * T₀.sqrt := by nlinarith
  have hpow_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hstrict : T₀ < (m + 1) ^ 2 * 2 ^ (k + 1) * T₀.sqrt := by
    have hA : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by omega
    have hB : (m + 1) * T₀.sqrt - 1 < (m + 1) * T₀.sqrt := by omega
    have hlt' : (2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1) <
        2 ^ (k + 1) * ((m + 1) * T₀.sqrt) := by
      calc (2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1)
          ≤ 2 ^ (k + 1) * ((m + 1) * T₀.sqrt - 1) := Nat.mul_le_mul_right _ (le_of_lt hA)
        _ < 2 ^ (k + 1) * ((m + 1) * T₀.sqrt) := Nat.mul_lt_mul_of_pos_left hB (by omega)
    have hlt'' := Nat.mul_lt_mul_of_pos_left hlt' (by omega : 0 < m + 1)
    calc T₀ ≤ (m + 1) * ((2 ^ (k + 1) - 1) * ((m + 1) * T₀.sqrt - 1)) := by
            simpa [Nat.mul_assoc] using h1
      _ < (m + 1) * (2 ^ (k + 1) * ((m + 1) * T₀.sqrt)) := hlt''
      _ = (m + 1) ^ 2 * 2 ^ (k + 1) * T₀.sqrt := by ring
  have h2 : T₀ < (m + 1) ^ 4 * 4 ^ (k + 1) := by
    have hsq := Nat.pow_lt_pow_left hstrict (by decide : 2 ≠ 0)
    have hsqrt_sq : T₀.sqrt ^ 2 ≤ T₀ := Nat.sqrt_le' T₀
    have h4 : (2 ^ (k + 1)) ^ 2 = 4 ^ (k + 1) := by
      calc (2 ^ (k + 1)) ^ 2 = 2 ^ ((k + 1) * 2) := (Nat.pow_mul 2 (k + 1) 2).symm
        _ = 2 ^ (2 * (k + 1)) := by rw [Nat.mul_comm]
        _ = (2 ^ 2) ^ (k + 1) := Nat.pow_mul 2 2 (k + 1)
        _ = 4 ^ (k + 1) := by norm_num
    have hchain : T₀ * T₀ < ((m + 1) ^ 4 * 4 ^ (k + 1)) * T₀ := by
      calc T₀ * T₀ = T₀ ^ 2 := by ring
        _ < ((m + 1) ^ 2 * 2 ^ (k + 1) * T₀.sqrt) ^ 2 := hsq
        _ = (m + 1) ^ 4 * (2 ^ (k + 1)) ^ 2 * T₀.sqrt ^ 2 := by ring
        _ = (m + 1) ^ 4 * 4 ^ (k + 1) * T₀.sqrt ^ 2 := by rw [h4]
        _ ≤ (m + 1) ^ 4 * 4 ^ (k + 1) * T₀ := Nat.mul_le_mul_left _ hsqrt_sq
    exact Nat.lt_of_mul_lt_mul_right hchain
  exact ⟨h1, h2⟩

/-- For `m = 8` (A261308), the square upper bound `d ≤ M ^ 2` of `A261308.R1.H2.R1.H2.R1.H2`
    holds unconditionally at BOTH the 1st and 2nd non-unit jumps after any reset `z ≥ 98053784`
    (assuming the intervening candidates are composite, which is automatic on a bad epoch). -/
theorem a261308_H2_first_two_jumps (ha : Orbit 8 a) {z i d M : ℕ}
    (hz : 98053784 ≤ z) (h0 : a z = 0) (hi : z + 1 ≤ i)
    (hpos : ∀ j, z < j → j ≤ i → 0 < a j)
    (hcomp : ∀ j, z < j → j ≤ i → ¬ (clock 8 (j + a j)).Prime)
    (hjk : jumpCount 8 a z i ≤ 1)
    (hd : d ∣ a i) (hT : clock 8 (i + a i) = d * M) :
    d ≤ M ^ 2 := by
  let g := Nat.gcd (a i) (clock 8 i)
  have hpi : 0 < a i := hpos i (by omega) le_rfl
  have hd_clk : d ∣ clock 8 i := by
    have h1 : d ∣ clock 8 i + 8 * a i := by rw [← clock_add, hT]; exact dvd_mul_right d M
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd 8)).mpr h1
  have hdg : d ∣ g := Nat.dvd_gcd hd hd_clk
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    intro h0d; rw [h0d, zero_mul] at hT
    have := clock_ge (m := 8) (by decide) (i + a i); omega)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hpi
  obtain ⟨k, hk⟩ := hdg
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h0k; rw [h0k, mul_zero] at hk; omega)
  have hdrift := drift_le_exp (by decide : 1 ≤ 8) ha (by omega : 2 ≤ z) h0 i hi
    (fun j hj hj' => hpos j hj (by omega)) hcomp
  let T₀ := 9 * clock 8 z + 8
  change drift 8 a i ≤ (2 ^ (jumpCount 8 a z i + 1) - 1) * (9 * T₀.sqrt - 1) at hdrift
  have hT₀_ge : 7059872519 ≤ T₀ := by
    dsimp [T₀]; unfold clock; omega
  have hsqrt_ge : 84023 ≤ T₀.sqrt := Nat.le_sqrt.mpr (by omega)
  have hg_le_S : g ≤ drift 8 a i := gcd_le_drift (by decide) ha (by omega)
  have hpow : 2 ^ (jumpCount 8 a z i + 1) - 1 ≤ 3 := by
    have : 2 ^ (jumpCount 8 a z i + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hg_bound : g ≤ 27 * T₀.sqrt := by
    calc g ≤ drift 8 a i := hg_le_S
      _ ≤ (2 ^ (jumpCount 8 a z i + 1) - 1) * (9 * T₀.sqrt - 1) := hdrift
      _ ≤ 3 * (9 * T₀.sqrt) := Nat.mul_le_mul hpow (Nat.sub_le _ _)
      _ = 27 * T₀.sqrt := by ring
  have hdesc := epoch_descent ha (by omega : 2 ≤ z) h0 i hi
    (fun j hj hj' => hpos j hj (by omega))
  change clock 8 (i + a i) + 8 * (∑ j ∈ Finset.Ico (z + 1) i, (Nat.gcd (a j) (clock 8 j) - 1)) = T₀ at hdesc
  have hsum_le : (∑ j ∈ Finset.Ico (z + 1) i, (Nat.gcd (a j) (clock 8 j) - 1)) ≤ 9 * T₀.sqrt := by
    let s := (Finset.Ico (z + 1) i).filter (fun j => 1 < Nat.gcd (a j) (clock 8 j))
    have hfilt : (∑ j ∈ Finset.Ico (z + 1) i, (Nat.gcd (a j) (clock 8 j) - 1)) =
        ∑ j ∈ s, (Nat.gcd (a j) (clock 8 j) - 1) := by
      symm
      apply Finset.sum_filter_of_ne
      intro j _ hne
      omega
    rw [hfilt]
    have hcard : s.card ≤ 1 := hjk
    have heach : ∀ j ∈ s, Nat.gcd (a j) (clock 8 j) - 1 ≤ 9 * T₀.sqrt := by
      intro j hj
      obtain ⟨hI, hgt⟩ := Finset.mem_filter.mp hj
      obtain ⟨hzj, hji⟩ := Finset.mem_Ico.mp hI
      have hjc0 : jumpCount 8 a z j = 0 := by
        unfold jumpCount
        have hsub : (Finset.Ico (z + 1) j).filter (fun u => 1 < Nat.gcd (a u) (clock 8 u)) ⊂ s := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, hj, by simp⟩
          · intro u hu
            obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
            obtain ⟨hu3, hu4⟩ := Finset.mem_Ico.mp hu1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu3, by omega⟩, hu2⟩
        have := Finset.card_lt_card hsub
        omega
      have hj_drift := drift_le_exp (by decide : 1 ≤ 8) ha (by omega : 2 ≤ z) h0 j hzj
        (fun u hu hu' => hpos u hu (by omega)) (fun u hu hu' => hcomp u hu (by omega))
      change drift 8 a j ≤ (2 ^ (jumpCount 8 a z j + 1) - 1) * (9 * T₀.sqrt - 1) at hj_drift
      rw [hjc0] at hj_drift
      have hgj := gcd_le_drift (by decide : 1 ≤ 8) ha (n := j) (by omega)
      have hgj' : Nat.gcd (a j) (clock 8 j) ≤ 9 * T₀.sqrt := by
        calc Nat.gcd (a j) (clock 8 j) ≤ drift 8 a j := hgj
          _ ≤ (2 ^ (0 + 1) - 1) * (9 * T₀.sqrt - 1) := hj_drift
          _ = 9 * T₀.sqrt - 1 := by norm_num
          _ ≤ 9 * T₀.sqrt := Nat.sub_le _ _
      omega
    calc ∑ j ∈ s, (Nat.gcd (a j) (clock 8 j) - 1)
        ≤ ∑ _j ∈ s, (9 * T₀.sqrt) := Finset.sum_le_sum heach
      _ = s.card * (9 * T₀.sqrt) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ 1 * (9 * T₀.sqrt) := Nat.mul_le_mul_right _ hcard
      _ = 9 * T₀.sqrt := Nat.one_mul _
  have hTi_ge : T₀ ≤ clock 8 (i + a i) + 72 * T₀.sqrt := by omega
  have hsqrt_sq : T₀.sqrt ^ 2 ≤ T₀ := Nat.sqrt_le' T₀
  have h72 : 72 * T₀.sqrt * 1000 ≤ T₀ := by
    calc 72 * T₀.sqrt * 1000 = 72000 * T₀.sqrt := by ring
      _ ≤ T₀.sqrt * T₀.sqrt := Nat.mul_le_mul_right _ (by omega)
      _ = T₀.sqrt ^ 2 := by ring
      _ ≤ T₀ := hsqrt_sq
  have h999 : 999 * T₀ ≤ 1000 * clock 8 (i + a i) := by omega
  have hg3_le : g ^ 3 ≤ clock 8 (i + a i) ^ 2 := by
    have h1 : 1000000 * g ^ 3 ≤ 1000000 * (27 * T₀.sqrt) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg_bound 3)
    have h2 : 1000000 * (27 * T₀.sqrt) ^ 3 = 19683000000 * T₀.sqrt ^ 2 * T₀.sqrt := by ring
    have h3 : 19683000000 * T₀.sqrt ^ 2 * T₀.sqrt ≤ 998001 * T₀ ^ 2 := by
      have hT_big : 19683000000 * T₀.sqrt ≤ 998001 * T₀ := by
        calc 19683000000 * T₀.sqrt
            ≤ (998001 * 84023) * T₀.sqrt := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 998001 * (T₀.sqrt * T₀.sqrt) := by
              have := Nat.mul_le_mul_right T₀.sqrt hsqrt_ge
              nlinarith
          _ = 998001 * T₀.sqrt ^ 2 := by ring
          _ ≤ 998001 * T₀ := Nat.mul_le_mul_left _ hsqrt_sq
      calc 19683000000 * T₀.sqrt ^ 2 * T₀.sqrt
          = (19683000000 * T₀.sqrt) * T₀.sqrt ^ 2 := by ring
        _ ≤ (998001 * T₀) * T₀ := Nat.mul_le_mul hT_big hsqrt_sq
        _ = 998001 * T₀ ^ 2 := by ring
    have h4 : 998001 * T₀ ^ 2 ≤ 1000000 * clock 8 (i + a i) ^ 2 := by
      have := Nat.pow_le_pow_left h999 2
      calc 998001 * T₀ ^ 2 = (999 * T₀) ^ 2 := by ring
        _ ≤ (1000 * clock 8 (i + a i)) ^ 2 := this
        _ = 1000000 * clock 8 (i + a i) ^ 2 := by ring
    have h5 : 1000000 * g ^ 3 ≤ 1000000 * clock 8 (i + a i) ^ 2 := by omega
    exact Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 1000000)
  have hd_le_g : d ≤ g := by rw [hk]; exact Nat.le_mul_of_pos_right d hkpos
  have hd3_le : d ^ 3 ≤ (d * M) ^ 2 := by
    rw [← hT]
    exact le_trans (Nat.pow_le_pow_left hd_le_g 3) hg3_le
  have hmul : d ^ 2 * d ≤ d ^ 2 * M ^ 2 := by
    calc d ^ 2 * d = d ^ 3 := by ring
      _ ≤ (d * M) ^ 2 := hd3_le
      _ = d ^ 2 * M ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hdpos)

#print axioms a_lt_clock
#print axioms drift_step
#print axioms consecutive_jumps_coprime
#print axioms first_jump_bound
#print axioms first_jump_no_large_divisor
#print axioms m1_first_jump_prime
#print axioms m1_gcd_eq_drift
#print axioms drift_le_exp
#print axioms bad_zero_jump_bound
#print axioms a261308_H2_first_two_jumps

end F03
