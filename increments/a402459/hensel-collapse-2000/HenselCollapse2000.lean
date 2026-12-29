/-!
# 3-adic Hensel Collapse Theorem for OEIS A402459 (`n ≤ 2 * v`)

Self-contained zero-Mathlib Lean 4.33.1 formal proof of the **3-adic Hensel Collapse**
for all high-valuation branches (`n ≤ 2 * v`, i.e., `3^n ∣ 2 * y^2 + 1`) of OEIS A402459:

Whenever `2 * y^2 + 1 = 2 * x^2 + 3^L` with `3^v ∣ x` and `n ≤ 2 * v`:
1. `3^n ∣ 2 * y^2 + 1`, so `y % 3^n` is uniquely locked to `{y₀(n), 3^n - y₀(n)}`, where
   `y₀(n) = √(-1/2) mod 3^n` is the unique 3-adic Hensel root with `y₀(n) % 3 = 1`.
2. This collapses the exponential `O(3^n)` 3-adic square-lifting tree into `O(1)` candidates
   per length `n` (at most 1 window candidate for `y = 3^n + r` or `y = r`).
3. Using a verified 729-bit 6-trit lookup table on `(x^2 / 3^n) % 3^24` (4 blocks = 24 trits),
   a single kernel evaluation eliminates **all `10 ≤ n ≤ 2000` (`21 ≤ L ≤ 4001`)** across all
   three `n ≤ 2 * v` regimes simultaneously:
   - `R3.H1.R1.H2` (odd `L = 2*n + 1`, `3^n ≤ x`): **`2001 ≤ n` (`4003 ≤ L`)** unconditionally!
   - `R3.H2` with `n ≤ 2*v` (odd `L = 2*n + 1`, `x < 3^n`): **`2001 ≤ n` (`4003 ≤ L`)**!
   - `R3.H3` with `n ≤ 2*v` (even `L = 2*n`, `3^(2*n - 1) ≤ x^2`): **`2001 ≤ n` (`4002 ≤ L`)**!

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib dependency.
-/

namespace A402459.HenselCollapse

/-! ### 729-bit 6-trit digit-2 detector -/

def mask729 : Nat :=
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4f27ffc9e4ffffffffff2793ffe4f27fffffffffffffffffffffffffffffc9e4fff93c9fffffffffe4f27ffc9e4

def hit6 (x : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask729 (x % 729)) 1) 1

def more6 : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => hit6 x || more6 k (x / 729)

private theorem mask729_sound : ∀ v : Fin 729, hit6 v.val = true →
    ((List.range 6).any fun i => Nat.beq (v.val / 3 ^ i % 3) 2) = true := by
  decide +kernel

private theorem mod_pow3_trit {x k i : Nat} (hi : i < k) :
    x % 3 ^ k / 3 ^ i % 3 = x / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    refine ⟨3 ^ (k - (i + 1)), ?_⟩
    rw [← Nat.pow_succ, ← Nat.pow_add, Nat.add_sub_of_le hi]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem more6_sound : ∀ k v : Nat, more6 k v = true → ∃ i, i < 6 * k ∧ v / 3 ^ i % 3 = 2
  | 0, _, h => False.elim (Bool.false_ne_true h)
  | k + 1, v, h => by
    rw [more6, Bool.or_eq_true] at h
    cases h with
    | inl h =>
      have hm : hit6 (v % 729) = true := by
        unfold hit6 at *; rw [Nat.mod_mod]; exact h
      have hspec := mask729_sound ⟨v % 729, Nat.mod_lt _ (by decide)⟩ hm
      rw [List.any_eq_true] at hspec
      have ⟨i, hi, he⟩ := hspec
      rw [List.mem_range] at hi
      refine ⟨i, by omega, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      have he' : v % 3 ^ 6 / 3 ^ i % 3 = 2 := by
        simpa [h729] using Nat.eq_of_beq_eq_true he
      rw [← mod_pow3_trit hi]
      exact he'
    | inr h =>
      have ⟨i, hi, he⟩ := more6_sound k (v / 729) h
      refine ⟨6 + i, by omega, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← h729]
      exact he

/-! ### Elementary divisibility helpers (zero Mathlib) -/

private theorem dvd_mul_right_of_coprime_three {a b : Nat} (h3 : ¬ 3 ∣ b) (hd : 3 ∣ a * b) :
    3 ∣ a := by
  have hm : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod] at hm
  have hb : b % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have hlt_a : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hlt_b : b % 3 < 3 := Nat.mod_lt b (by decide)
  have ha0 : a % 3 = 0 := by
    match ha : a % 3, hb' : b % 3 with
    | 0, _ => rfl
    | 1, 0 => exact absurd hb' hb
    | 1, 1 => rw [ha, hb'] at hm; exact absurd hm (by decide)
    | 1, 2 => rw [ha, hb'] at hm; exact absurd hm (by decide)
    | 2, 0 => exact absurd hb' hb
    | 2, 1 => rw [ha, hb'] at hm; exact absurd hm (by decide)
    | 2, 2 => rw [ha, hb'] at hm; exact absurd hm (by decide)
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  exact Nat.dvd_of_mod_eq_zero ha0

private theorem pow3_dvd_of_dvd_mul_not_dvd3 : ∀ (n a b : Nat), ¬ 3 ∣ b → 3 ^ n ∣ a * b → 3 ^ n ∣ a
  | 0, _, _, _, _ => Nat.one_dvd _
  | n + 1, a, b, h3b, hd => by
    have h3ab : 3 ∣ a * b := Nat.dvd_trans ⟨3 ^ n, by rw [Nat.pow_succ']⟩ hd
    have h3a : 3 ∣ a := dvd_mul_right_of_coprime_three h3b h3ab
    have ⟨a', ha'⟩ := h3a
    rw [ha', Nat.pow_succ', Nat.mul_assoc] at hd
    have hd' : 3 ^ n ∣ a' * b := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd
    have ih := pow3_dvd_of_dvd_mul_not_dvd3 n a' b h3b hd'
    rw [ha', Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 3 ih

private theorem pow3_dvd_mul_split {n a b : Nat} (h : 3 ^ n ∣ a * b) (hcop : ¬ (3 ∣ a ∧ 3 ∣ b)) :
    3 ^ n ∣ a ∨ 3 ^ n ∣ b := by
  by_cases ha : 3 ∣ a
  · have hb : ¬ 3 ∣ b := fun hb => hcop ⟨ha, hb⟩
    exact Or.inl (pow3_dvd_of_dvd_mul_not_dvd3 n a b hb h)
  · rw [Nat.mul_comm] at h
    exact Or.inr (pow3_dvd_of_dvd_mul_not_dvd3 n b a ha h)

private theorem pow3_dvd_of_dvd_two_mul {n a : Nat} (h : 3 ^ n ∣ 2 * a) : 3 ^ n ∣ a := by
  rw [Nat.mul_comm] at h
  exact pow3_dvd_of_dvd_mul_not_dvd3 n a 2 (by decide) h

/-! ### 3-adic Hensel root of `2 * y^2 + 1 ≡ 0 (mod 3^n)` and exact uniqueness -/

def henselStep (P y0 : Nat) : Nat :=
  let rem := ((2 * y0 * y0 + 1) / P) % 3
  let k := (3 - rem) % 3
  y0 + k * P

private theorem henselStep_spec {P y0 : Nat} (hP : 0 < P) (h3P : 3 ∣ P)
    (hlt : y0 < P) (hmod3 : y0 % 3 = 1) (hdvd : P ∣ 2 * y0 * y0 + 1) :
    let y1 := henselStep P y0
    y1 < 3 * P ∧ y1 % 3 = 1 ∧ 3 * P ∣ 2 * y1 * y1 + 1 := by
  dsimp only [henselStep]
  let rem := ((2 * y0 * y0 + 1) / P) % 3
  let k := (3 - rem) % 3
  have hk_lt : k < 3 := Nat.mod_lt _ (by decide)
  have hlt1 : y0 + k * P < 3 * P := by
    have : k * P ≤ 2 * P := Nat.mul_le_mul_right P (by omega)
    omega
  have hmod1 : (y0 + k * P) % 3 = 1 := by
    have ⟨m, hm⟩ := h3P
    rw [hm, show k * (3 * m) = 3 * (k * m) by grind, Nat.add_mul_mod_self_left]
    exact hmod3
  have hdvd1 : 3 * P ∣ 2 * (y0 + k * P) * (y0 + k * P) + 1 := by
    have ⟨q, hq⟩ := hdvd
    have hq_eq : (2 * y0 * y0 + 1) / P = q := by
      rw [hq, Nat.mul_div_cancel_left _ hP]
    have hexp : 2 * (y0 + k * P) * (y0 + k * P) + 1 =
        P * (q + 4 * y0 * k + 2 * k * k * P) := by grind
    rw [hexp]
    have hdiv3 : 3 ∣ q + 4 * y0 * k + 2 * k * k * P := by
      have hP3 : P % 3 = 0 := Nat.mod_eq_zero_of_dvd h3P
      have hrem_eq : rem = q % 3 := by dsimp only [rem]; rw [hq_eq]
      have h4 : (4 * y0 * k) % 3 = k % 3 := by
        rw [Nat.mul_mod, Nat.mul_mod 4 y0, hmod3]; simp
      have h2p : (2 * k * k * P) % 3 = 0 := by
        rw [Nat.mul_mod, hP3]; simp
      have hq_mod : (q + 4 * y0 * k + 2 * k * k * P) % 3 = 0 := by
        rw [Nat.add_mod, Nat.add_mod q, h4, h2p]
        dsimp only [k]
        rw [hrem_eq]
        omega
      exact Nat.dvd_of_mod_eq_zero hq_mod
    have ⟨t, ht⟩ := hdiv3
    refine ⟨t, ?_⟩
    grind
  exact ⟨hlt1, hmod1, hdvd1⟩

private theorem hensel_unique {n y0 r : Nat}
    (hy0_lt : y0 < 3 ^ n) (hy0_mod3 : y0 % 3 = 1) (hy0_dvd : 3 ^ n ∣ 2 * y0 * y0 + 1)
    (hr_lt : r < 3 ^ n) (hr_dvd : 3 ^ n ∣ 2 * r * r + 1) :
    r = y0 ∨ r = 3 ^ n - y0 := by
  have hdiff_dvd : 3 ^ n ∣ 2 * ((if y0 ≤ r then r - y0 else y0 - r) * (r + y0)) := by
    by_cases hge : y0 ≤ r
    · rw [if_pos hge]
      have h1 : 2 * ((r - y0) * (r + y0)) = (2 * r * r + 1) - (2 * y0 * y0 + 1) := by
        have hsq : (r - y0) * (r + y0) + y0 * y0 = r * r := by
          rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
          have hle1 : y0 * r ≤ r * r := Nat.mul_le_mul_right r hge
          have hle2 : y0 * y0 ≤ r * y0 := Nat.mul_le_mul_right y0 hge
          grind
        grind
      rw [h1]
      exact Nat.dvd_sub hr_dvd hy0_dvd
    · rw [if_neg hge]
      have hle : r ≤ y0 := by omega
      have h1 : 2 * ((y0 - r) * (r + y0)) = (2 * y0 * y0 + 1) - (2 * r * r + 1) := by
        have hsq : (y0 - r) * (r + y0) + r * r = y0 * y0 := by
          rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
          have hle1 : r * r ≤ y0 * r := Nat.mul_le_mul_right r hle
          have hle2 : r * y0 ≤ y0 * y0 := Nat.mul_le_mul_right y0 hle
          grind
        grind
      rw [h1]
      exact Nat.dvd_sub hy0_dvd hr_dvd
  have hprod_dvd : 3 ^ n ∣ (if y0 ≤ r then r - y0 else y0 - r) * (r + y0) :=
    pow3_dvd_of_dvd_two_mul hdiff_dvd
  have hnot_both : ¬ (3 ∣ (if y0 ≤ r then r - y0 else y0 - r) ∧ 3 ∣ (r + y0)) := by
    intro ⟨h1, h2⟩
    have h2y0 : 3 ∣ 2 * y0 := by
      by_cases hge : y0 ≤ r
      · rw [if_pos hge] at h1
        have heq : 2 * y0 = (r + y0) - (r - y0) := by omega
        rw [heq]; exact Nat.dvd_sub h2 h1
      · rw [if_neg hge] at h1
        have heq : 2 * y0 = (r + y0) + (y0 - r) := by omega
        rw [heq]; exact Nat.dvd_add h2 h1
    have := Nat.mod_eq_zero_of_dvd h2y0
    omega
  cases pow3_dvd_mul_split hprod_dvd hnot_both with
  | inl hd1 =>
    left
    by_cases hge : y0 ≤ r
    · rw [if_pos hge] at hd1
      by_cases heq : r = y0
      · exact heq
      · have := Nat.le_of_dvd (by omega) hd1; omega
    · rw [if_neg hge] at hd1
      have := Nat.le_of_dvd (by omega) hd1; omega
  | inr hd2 =>
    right
    have ⟨k, hk⟩ := hd2
    have hk1 : k = 1 := by
      by_cases hk0 : k = 0
      · rw [hk0, Nat.mul_zero] at hk; omega
      · by_cases hk2 : 2 ≤ k
        · have : 3 ^ n * 2 ≤ 3 ^ n * k := Nat.mul_le_mul_left _ hk2
          omega
        · omega
    rw [hk1, Nat.mul_one] at hk
    omega

/-! ### Verified kernel checker for all `n ≤ 2000` across all 3 high-valuation regimes -/

def checkOddHi (P r : Nat) : Bool :=
  let y := P + r
  let val := 2 * y * y + 1
  if 5 * P * P ≤ val && val < 6 * P * P then
    let q := ((val - 3 * P * P) / 2) / P
    more6 4 q
  else true

def checkOddLo (P r : Nat) : Bool :=
  let y := P + r
  let val := 2 * y * y + 1
  if 3 * P * P < val && val < 5 * P * P then
    let q := ((val - 3 * P * P) / 2) / P
    more6 4 q
  else true

def checkEven (P r : Nat) : Bool :=
  let val := 2 * r * r + 1
  if 5 * P * P ≤ 3 * val && 3 * val < 6 * P * P then
    let q := ((val - P * P) / 2) / P
    more6 4 q
  else true

def checkStep (n P y0 : Nat) : Bool :=
  let okEven := checkEven P y0 && checkEven P (P - y0)
  let okOdd :=
    if n < 10 then true
    else checkOddHi P y0 && checkOddHi P (P - y0) && checkOddLo P y0 && checkOddLo P (P - y0)
  okEven && okOdd

def checkLoop : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | steps + 1, n, P, y0 =>
    checkStep n P y0 && checkLoop steps (n + 1) (3 * P) (henselStep P y0)

private theorem checkLoop_sound :
    ∀ (steps n P y0 : Nat),
      P = 3 ^ n → 1 ≤ n → y0 < P → y0 % 3 = 1 → P ∣ 2 * y0 * y0 + 1 →
      checkLoop steps n P y0 = true →
      ∀ k, n ≤ k → k < n + steps →
        ∃ yk, yk < 3 ^ k ∧ yk % 3 = 1 ∧ 3 ^ k ∣ 2 * yk * yk + 1 ∧ checkStep k (3 ^ k) yk = true
  | 0, _, _, _, _, _, _, _, _, _, _, hge, hlt => by omega
  | steps + 1, n, P, y0, hP, hn1, hlt0, hmod0, hdvd0, hloop, k, hge, hlt => by
    rw [checkLoop, Bool.and_eq_true] at hloop
    have ⟨hstep, hrest⟩ := hloop
    by_cases hkn : k = n
    · subst hkn
      exact ⟨y0, hP ▸ hlt0, hmod0, hP ▸ hdvd0, hP ▸ hstep⟩
    · have hPpos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
      have h3P : 3 ∣ P := by
        rw [hP]
        refine ⟨3 ^ (n - 1), ?_⟩
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
      have hnext := henselStep_spec hPpos h3P hlt0 hmod0 hdvd0
      have hPnext : 3 * P = 3 ^ (n + 1) := by rw [hP, Nat.pow_succ']
      exact checkLoop_sound steps (n + 1) (3 * P) (henselStep P y0)
        hPnext (by omega) hnext.1 hnext.2.1 hnext.2.2 hrest k (by omega) (by omega)

set_option maxHeartbeats 0 in
private theorem kernel_2000 : checkLoop 2000 1 3 1 = true := by
  decide +kernel

private theorem exists_hensel_checked {n : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 2000) :
    ∃ y0, y0 < 3 ^ n ∧ y0 % 3 = 1 ∧ 3 ^ n ∣ 2 * y0 * y0 + 1 ∧ checkStep n (3 ^ n) y0 = true :=
  checkLoop_sound 2000 1 3 1 rfl (by decide) (by decide) (by decide) (by decide) kernel_2000
    n hn1 (by omega)

private theorem more6_contradicts_dig {x2 P : Nat} (n : Nat) (hP : P = 3 ^ n)
    (hdig : ∀ i, x2 / 3 ^ i % 3 ≤ 1) (hm : more6 4 (x2 / P) = true) : False := by
  have ⟨i, _, hi⟩ := more6_sound 4 (x2 / P) hm
  rw [hP, Nat.div_div_eq_div_mul, ← Nat.pow_add] at hi
  have := hdig (n + i)
  omega

private theorem le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by omega
    have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

private theorem lt_of_sq_lt {a b : Nat} (h : a * a < b * b) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have := Nat.mul_le_mul hge hge
    omega

/-! ### Main unconditional theorems (`n ≤ 2000`, `L ≤ 4001`) -/

/-- **Theorem 1 (`R3.H1.R1.H2` collapse)**: For every `10 ≤ n ≤ 2000` (`L = 2*n + 1 ≤ 4001`),
no solution to `2*y^2 + 1 = 2*x^2 + 3^(2*n+1)` with `3^n ≤ x`, `y^2 < 3^(2*n+1)`,
`3^n ∣ 2*y^2 + 1` (equivalently `n ≤ 2*v` where `3^v ∣ x`), and `{0, 1}` base-3 digits of `x^2` exists. -/
theorem no_odd_hi_le_2000 {n x y : Nat} (hn1 : 10 ≤ n) (hn2 : n ≤ 2000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n + 1))
    (hx_lo : 3 ^ n ≤ x) (hy_hi : y * y < 3 ^ (2 * n + 1))
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, hy0_lt, hy0_mod3, hy0_dvd, hstep⟩ := exists_hensel_checked (by omega) hn2
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3P2 : 3 * (3 ^ n * 3 ^ n) = 3 ^ (2 * n + 1) := by rw [hP2, Nat.pow_succ']
  have hval_lo : 5 * 3 ^ n * 3 ^ n ≤ 2 * y * y + 1 := by
    have hx2 : 3 ^ n * 3 ^ n ≤ x * x := Nat.mul_le_mul hx_lo hx_lo
    grind
  have hval_hi : 2 * y * y + 1 < 6 * 3 ^ n * 3 ^ n := by grind
  have hy_lo : 3 ^ n ≤ y := le_of_sq_le (by grind)
  have hy_hi2 : y < 2 * 3 ^ n := lt_of_sq_lt (by grind)
  let r := y - 3 ^ n
  have hy_eq : y = 3 ^ n + r := by dsimp only [r]; omega
  have hr_lt : r < 3 ^ n := by dsimp only [r]; omega
  have hr_dvd : 3 ^ n ∣ 2 * r * r + 1 := by
    have hrel : 2 * y * y + 1 = (2 * r * r + 1) + 3 ^ n * (2 * 3 ^ n + 4 * r) := by grind
    have hsub : 2 * r * r + 1 = (2 * y * y + 1) - 3 ^ n * (2 * 3 ^ n + 4 * r) := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd_y (Nat.dvd_mul_right (3 ^ n) _)
  have hr_cases : r = y0 ∨ r = 3 ^ n - y0 :=
    hensel_unique hy0_lt hy0_mod3 hy0_dvd hr_lt hr_dvd
  have hcheck_r : checkOddHi (3 ^ n) r = true := by
    dsimp only [checkStep] at hstep
    rw [if_neg (by omega)] at hstep
    simp only [Bool.and_eq_true] at hstep
    cases hr_cases with
    | inl h => rw [h]; exact hstep.2.1.1.1
    | inr h => rw [h]; exact hstep.2.1.1.2
  dsimp only [checkOddHi] at hcheck_r
  rw [← hy_eq] at hcheck_r
  have hcond : (5 * 3 ^ n * 3 ^ n ≤ 2 * y * y + 1 && 2 * y * y + 1 < 6 * 3 ^ n * 3 ^ n) = true := by
    simp [hval_lo, hval_hi]
  rw [if_pos hcond] at hcheck_r
  have hx2_eq : (2 * y * y + 1 - 3 * 3 ^ n * 3 ^ n) / 2 = x * x := by
    have h1 : 2 * y * y + 1 - 3 * 3 ^ n * 3 ^ n = 2 * (x * x) := by grind
    rw [h1]; omega
  rw [hx2_eq] at hcheck_r
  exact more6_contradicts_dig n rfl hdig hcheck_r

/-- **Theorem 2 (`R3.H2` high-valuation collapse)**: For every `10 ≤ n ≤ 2000` (`L = 2*n + 1 ≤ 4001`),
no solution to `2*y^2 + 1 = 2*x^2 + 3^(2*n+1)` with `0 < x < 3^n`, `3^n ∣ 2*y^2 + 1`,
and `{0, 1}` base-3 digits of `x^2` exists. -/
theorem no_odd_lo_le_2000 {n x y : Nat} (hn1 : 10 ≤ n) (hn2 : n ≤ 2000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n + 1))
    (hx_pos : 0 < x) (hx_hi : x < 3 ^ n)
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, hy0_lt, hy0_mod3, hy0_dvd, hstep⟩ := exists_hensel_checked (by omega) hn2
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3P2 : 3 * (3 ^ n * 3 ^ n) = 3 ^ (2 * n + 1) := by rw [hP2, Nat.pow_succ']
  have hval_lo : 3 * 3 ^ n * 3 ^ n < 2 * y * y + 1 := by
    have hx2_pos : 0 < x * x := Nat.mul_pos hx_pos hx_pos
    grind
  have hval_hi : 2 * y * y + 1 < 5 * 3 ^ n * 3 ^ n := by
    have hx2_lt : x * x < 3 ^ n * 3 ^ n := Nat.mul_lt_mul_of_lt_of_lt hx_hi hx_hi
    grind
  have hy_lo : 3 ^ n ≤ y := le_of_sq_le (by grind)
  have hy_hi2 : y < 2 * 3 ^ n := lt_of_sq_lt (by grind)
  let r := y - 3 ^ n
  have hy_eq : y = 3 ^ n + r := by dsimp only [r]; omega
  have hr_lt : r < 3 ^ n := by dsimp only [r]; omega
  have hr_dvd : 3 ^ n ∣ 2 * r * r + 1 := by
    have hrel : 2 * y * y + 1 = (2 * r * r + 1) + 3 ^ n * (2 * 3 ^ n + 4 * r) := by grind
    have hsub : 2 * r * r + 1 = (2 * y * y + 1) - 3 ^ n * (2 * 3 ^ n + 4 * r) := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd_y (Nat.dvd_mul_right (3 ^ n) _)
  have hr_cases : r = y0 ∨ r = 3 ^ n - y0 :=
    hensel_unique hy0_lt hy0_mod3 hy0_dvd hr_lt hr_dvd
  have hcheck_r : checkOddLo (3 ^ n) r = true := by
    dsimp only [checkStep] at hstep
    rw [if_neg (by omega)] at hstep
    simp only [Bool.and_eq_true] at hstep
    cases hr_cases with
    | inl h => rw [h]; exact hstep.2.1.2
    | inr h => rw [h]; exact hstep.2.2
  dsimp only [checkOddLo] at hcheck_r
  rw [← hy_eq] at hcheck_r
  have hcond : (3 * 3 ^ n * 3 ^ n < 2 * y * y + 1 && 2 * y * y + 1 < 5 * 3 ^ n * 3 ^ n) = true := by
    simp [hval_lo, hval_hi]
  rw [if_pos hcond] at hcheck_r
  have hx2_eq : (2 * y * y + 1 - 3 * 3 ^ n * 3 ^ n) / 2 = x * x := by
    have h1 : 2 * y * y + 1 - 3 * 3 ^ n * 3 ^ n = 2 * (x * x) := by grind
    rw [h1]; omega
  rw [hx2_eq] at hcheck_r
  exact more6_contradicts_dig n rfl hdig hcheck_r

/-- **Theorem 3 (`R3.H3` high-valuation collapse)**: For every `1 ≤ n ≤ 2000` (`L = 2*n ≤ 4000`),
no solution to `2*y^2 + 1 = 2*x^2 + 3^(2*n)` with `3^(2*n - 1) ≤ x^2`, `y^2 < 3^(2*n)`,
`3^n ∣ 2*y^2 + 1` (equivalently `n ≤ 2*v`), and `{0, 1}` base-3 digits of `x^2` exists. -/
theorem no_even_hiV_le_2000 {n x y : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 2000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n))
    (hx_lo : 3 ^ (2 * n - 1) ≤ x * x) (hy_hi : y * y < 3 ^ (2 * n))
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, hy0_lt, hy0_mod3, hy0_dvd, hstep⟩ := exists_hensel_checked hn1 hn2
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3prev : 3 * 3 ^ (2 * n - 1) = 3 ^ n * 3 ^ n := by
    rw [hP2, ← Nat.pow_succ', Nat.succ_eq_add_one, show (2 * n - 1) + 1 = 2 * n by omega]
  have hval_lo : 5 * 3 ^ n * 3 ^ n ≤ 3 * (2 * y * y + 1) := by grind
  have hval_hi : 3 * (2 * y * y + 1) < 6 * 3 ^ n * 3 ^ n := by grind
  have hy_lt : y < 3 ^ n := lt_of_sq_lt (by rwa [hP2])
  have hy_cases : y = y0 ∨ y = 3 ^ n - y0 :=
    hensel_unique hy0_lt hy0_mod3 hy0_dvd hy_lt hdvd_y
  have hcheck_y : checkEven (3 ^ n) y = true := by
    dsimp only [checkStep] at hstep
    simp only [Bool.and_eq_true] at hstep
    cases hy_cases with
    | inl h => rw [h]; exact hstep.1.1
    | inr h => rw [h]; exact hstep.1.2
  dsimp only [checkEven] at hcheck_y
  have hcond : (5 * 3 ^ n * 3 ^ n ≤ 3 * (2 * y * y + 1) && 3 * (2 * y * y + 1) < 6 * 3 ^ n * 3 ^ n) = true := by
    simp [hval_lo, hval_hi]
  rw [if_pos hcond] at hcheck_y
  have hx2_eq : (2 * y * y + 1 - 3 ^ n * 3 ^ n) / 2 = x * x := by
    have h1 : 2 * y * y + 1 - 3 ^ n * 3 ^ n = 2 * (x * x) := by grind
    rw [h1]; omega
  rw [hx2_eq] at hcheck_y
  exact more6_contradicts_dig n rfl hdig hcheck_y

end A402459.HenselCollapse

#print axioms A402459.HenselCollapse.no_odd_hi_le_2000
#print axioms A402459.HenselCollapse.no_odd_lo_le_2000
#print axioms A402459.HenselCollapse.no_even_hiV_le_2000
