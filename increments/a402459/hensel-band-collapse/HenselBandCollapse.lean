/-!
# 3-adic Hensel Band Collapse Theorem for OEIS A402459 (`n ≤ 2*v + 3`)

Self-contained zero-Mathlib Lean 4.33.1 formal proof extending the Zero-Squaring `O(n)`
3-adic Hensel Collapse beyond the diagonal `n ≤ 2*v` into the shifted valuation strip
`2*v < n ≤ 2*v + d` (`d = 1, 2, 3`) across ALL parity and magnitude branches of OEIS A402459
(`2 * y^2 + 1 = 2 * x^2 + 3^L` with `3^v ∣ x` and ternary digits of `x^2` in `{0, 1}`):

- For any `15 ≤ v ≤ 5000` (`30 ≤ 2*v ≤ 10000`): **no solution with `2*v < n ≤ 2*v + 2`** (`L ≤ 20005`).
- For any `15 ≤ v ≤ 2000` (`30 ≤ 2*v ≤ 4000`): **no solution with `2*v < n ≤ 2*v + 3`** (`L ≤ 8007`).

Proof idea: Writing `m = 2 * v` and `x^2 = 3^m * u2`, the exact Hensel root `y₀(m)` with
`2 * y₀^2 + 1 = 3^m * q` forces `y = t * 3^m + y₀` or `y = s * 3^m - y₀`. Whenever
`30 ≤ m` and `m + 30 ≤ L` (automatic for `15 ≤ v` and `2*v < n ≤ L / 2`), reducing the
quotient equation modulo `3^30` collapses `2 * u2 mod 3^30` to `q ± 4 * y₀ * t mod 3^30`,
completely independent of `L`! Since `u2` has ternary digits in `{0, 1}`, doubling is
carry-free so `2 * u2` can NEVER have ternary digit `1`. A single 729-bit 6-trit lookup
(`5` blocks = `30` trits) eliminates every `(t, ±)` with `1 ≤ t ≤ 2 * 3^d`.

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib dependency.
-/

namespace A402459.HenselBandCollapse

/-! ### 729-bit 6-trit digit-1 detector (`30` trits via 5 blocks) -/

def P30 : Nat := 205891132094649

def mask729_1 : Nat :=
  0xbaffaebffffffaebfebaffffffffffffffffffffaebfebaffffffebaffaebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaebfebaffffffebaffaebfffffffffffffffffffebaffaebffffffaebfeba

def hit6_1 (x : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask729_1 (x % 729)) 1) 1

def more6_1 : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => hit6_1 x || more6_1 k (x / 729)

private theorem mask729_1_sound : ∀ v : Fin 729, hit6_1 v.val = true →
    ((List.range 6).any fun i => Nat.beq (v.val / 3 ^ i % 3) 1) = true := by
  decide +kernel

private theorem mod_pow3_trit {x k i : Nat} (hi : i < k) :
    x % 3 ^ k / 3 ^ i % 3 = x / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    refine ⟨3 ^ (k - (i + 1)), ?_⟩
    rw [← Nat.pow_succ, ← Nat.pow_add, Nat.add_sub_of_le hi]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem more6_1_sound : ∀ k v : Nat, more6_1 k v = true → ∃ i, i < 6 * k ∧ v / 3 ^ i % 3 = 1
  | 0, _, h => False.elim (Bool.false_ne_true h)
  | k + 1, v, h => by
    rw [more6_1, Bool.or_eq_true] at h
    cases h with
    | inl h =>
      have hm : hit6_1 (v % 729) = true := by
        unfold hit6_1 at *; rw [Nat.mod_mod]; exact h
      have hspec := mask729_1_sound ⟨v % 729, Nat.mod_lt _ (by decide)⟩ hm
      rw [List.any_eq_true] at hspec
      have ⟨i, hi, he⟩ := hspec
      rw [List.mem_range] at hi
      refine ⟨i, by omega, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      have he' : v % 3 ^ 6 / 3 ^ i % 3 = 1 := by
        simpa [h729] using Nat.eq_of_beq_eq_true he
      rw [← mod_pow3_trit hi]
      exact he'
    | inr h =>
      have ⟨i, hi, he⟩ := more6_1_sound k (v / 729) h
      refine ⟨6 + i, by omega, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← h729]
      exact he

/-- Carry-free doubling in base 3: if all ternary digits of `a` are `≤ 1`, then `2 * a` has no digit `1`. -/
private theorem double_div_pow3 {a : Nat} (hdig : ∀ j, a / 3 ^ j % 3 ≤ 1) :
    ∀ i, (2 * a) / 3 ^ i = 2 * (a / 3 ^ i)
  | 0 => by simp
  | i + 1 => by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, double_div_pow3 hdig i]
    have hq := hdig i
    rw [← Nat.div_div_eq_div_mul]
    omega

private theorem double_trit_ne_one {a : Nat} (hdig : ∀ j, a / 3 ^ j % 3 ≤ 1) (i : Nat) :
    (2 * a) / 3 ^ i % 3 ≠ 1 := by
  rw [double_div_pow3 hdig i]
  have := hdig i
  omega

private theorem more6_1_contradicts_double {a w : Nat}
    (hdig : ∀ j, a / 3 ^ j % 3 ≤ 1)
    (hmod : (2 * a) % P30 = w % P30)
    (hm : more6_1 5 (w % P30) = true) : False := by
  have ⟨i, hi, h1⟩ := more6_1_sound 5 (w % P30) hm
  have hP30 : P30 = 3 ^ 30 := by decide
  rw [← hmod, hP30, mod_pow3_trit hi] at h1
  exact double_trit_ne_one hdig i h1

/-! ### Elementary 3-adic divisibility & Hensel uniqueness (zero Mathlib) -/

private theorem dvd_mul_right_of_coprime_three {a b : Nat} (h3 : ¬ 3 ∣ b) (hd : 3 ∣ a * b) :
    3 ∣ a := by
  have hm : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod] at hm
  have hb : b % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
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

/-! ### Zero-squaring `O(n)` Hensel state machine & Band Checker -/

def nextState (P y0 q : Nat) : Nat × Nat :=
  match q % 3 with
  | 0 => (y0, q / 3)
  | 1 => (y0 + 2 * P, (q + 8 * y0 + 8 * P) / 3)
  | _ => (y0 + P, (q + 4 * y0 + 2 * P) / 3)

private theorem nextState_spec {P y0 q : Nat} (h3P : 3 ∣ P)
    (hlt : y0 < P) (hmod3 : y0 % 3 = 1) (heq : 2 * y0 * y0 + 1 = P * q) :
    let st := nextState P y0 q
    st.1 < 3 * P ∧ st.1 % 3 = 1 ∧ 2 * st.1 * st.1 + 1 = (3 * P) * st.2 := by
  have ⟨m, hm⟩ := h3P
  unfold nextState
  match hqm : q % 3 with
  | 0 =>
    simp only
    refine ⟨by omega, hmod3, ?_⟩
    have hq3 : 3 * (q / 3) = q := by omega
    grind
  | 1 =>
    simp only
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm, show 2 * (3 * m) = 3 * (2 * m) by grind, Nat.add_mul_mod_self_left]
      exact hmod3
    · have hdiv3 : 3 * ((q + 8 * y0 + 8 * P) / 3) = q + 8 * y0 + 8 * P := by omega
      grind
  | 2 =>
    simp only
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm, Nat.add_mul_mod_self_left]
      exact hmod3
    · have hdiv3 : 3 * ((q + 4 * y0 + 2 * P) / 3) = q + 4 * y0 + 2 * P := by omega
      grind
  | _ + 3 => omega

def checkLoop (step negStep : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, vp, vm =>
    let vp' := (vp + step) % P30
    let vm' := (vm + negStep) % P30
    more6_1 5 vp' && more6_1 5 vm' && checkLoop step negStep rem vp' vm'

private theorem checkLoop_sound (q0 step negStep : Nat) :
    ∀ (rem k : Nat),
      checkLoop step negStep rem ((q0 + k * step) % P30) ((q0 + k * negStep) % P30) = true →
      ∀ j, 1 ≤ j → j ≤ rem →
        more6_1 5 ((q0 + (k + j) * step) % P30) = true ∧
        more6_1 5 ((q0 + (k + j) * negStep) % P30) = true
  | 0, _, _, _, hj1, hj2 => by omega
  | rem + 1, k, hok, j, hj1, hj2 => by
    unfold checkLoop at hok
    simp only [Bool.and_eq_true] at hok
    have hp_eq : ((q0 + k * step) % P30 + step) % P30 = (q0 + (k + 1) * step) % P30 := by
      rw [Nat.mod_add_mod, show q0 + k * step + step = q0 + (k + 1) * step by grind]
    have hm_eq : ((q0 + k * negStep) % P30 + negStep) % P30 = (q0 + (k + 1) * negStep) % P30 := by
      rw [Nat.mod_add_mod, show q0 + k * negStep + negStep = q0 + (k + 1) * negStep by grind]
    rw [hp_eq, hm_eq] at hok
    by_cases hj : j = 1
    · subst hj; exact hok.1
    · have hrec := checkLoop_sound q0 step negStep rem (k + 1) hok.2 (j - 1) (by omega) (by omega)
      rwa [show k + 1 + (j - 1) = k + j by omega] at hrec

def bandLimit (m : Nat) : Nat :=
  if m < 30 || m % 2 != 0 then 0
  else if m ≤ 4000 then 54
  else 18

def checkBandStep (m y0 q : Nat) : Bool :=
  let lim := bandLimit m
  if lim == 0 then true
  else
    let q0 := q % P30
    let step := (4 * y0) % P30
    let negStep := (P30 - step) % P30
    checkLoop step negStep lim q0 q0

def runBandBlock : Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, m, P, y0, q => (true, m, P, y0, q)
  | steps + 1, m, P, y0, q =>
    if checkBandStep m y0 q then
      let (y1, q1) := nextState P y0 q
      runBandBlock steps (m + 1) (3 * P) y1 q1
    else (false, m, P, y0, q)

def runBandBlocks : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | b + 1, blockSize, m, P, y0, q =>
    let (ok, m', P', y0', q') := runBandBlock blockSize m P y0 q
    ok && runBandBlocks b blockSize m' P' y0' q'

private theorem runBandBlock_sound :
    ∀ (steps m P y0 q : Nat),
      P = 3 ^ m → 1 ≤ m → y0 < P → y0 % 3 = 1 → 2 * y0 * y0 + 1 = P * q →
      (runBandBlock steps m P y0 q).1 = true →
      (let r := runBandBlock steps m P y0 q
       r.2.1 = m + steps ∧ r.2.2.1 = 3 ^ (m + steps) ∧
       r.2.2.2.1 < r.2.2.1 ∧ r.2.2.2.1 % 3 = 1 ∧
       2 * r.2.2.2.1 * r.2.2.2.1 + 1 = r.2.2.1 * r.2.2.2.2) ∧
      (∀ k, m ≤ k → k < m + steps →
        ∃ yk qk, yk < 3 ^ k ∧ yk % 3 = 1 ∧ 2 * yk * yk + 1 = 3 ^ k * qk ∧
          checkBandStep k yk qk = true)
  | 0, m, P, y0, q, hP, _, hlt0, hmod0, heq0, _ => by
    refine ⟨⟨by simp [runBandBlock], by simpa [runBandBlock] using hP, by simpa [runBandBlock] using hlt0,
      by simpa [runBandBlock] using hmod0, by simpa [runBandBlock] using heq0⟩, ?_⟩
    intro k hge hlt; omega
  | steps + 1, m, P, y0, q, hP, hm1, hlt0, hmod0, heq0, hok => by
    unfold runBandBlock at hok ⊢
    cases hcs : checkBandStep m y0 q with
    | false => rw [hcs] at hok; simp at hok
    | true =>
      simp only [hcs, ↓reduceIte] at hok ⊢
      have h3P : 3 ∣ P := by
        rw [hP]
        refine ⟨3 ^ (m - 1), ?_⟩
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
      have hnext := nextState_spec h3P hlt0 hmod0 heq0
      have hPnext : 3 * P = 3 ^ (m + 1) := by rw [hP, Nat.pow_succ']
      have hih := runBandBlock_sound steps (m + 1) (3 * P) (nextState P y0 q).1 (nextState P y0 q).2
        hPnext (by omega) hnext.1 hnext.2.1 hnext.2.2 hok
      refine ⟨?_, ?_⟩
      · have h1 := hih.1
        refine ⟨by omega, ?_, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
        rw [show m + (steps + 1) = m + 1 + steps by omega]; exact h1.2.1
      · intro k hge hlt
        by_cases hkm : k = m
        · subst hkm
          exact ⟨y0, q, hP ▸ hlt0, hmod0, hP ▸ heq0, hcs⟩
        · exact hih.2 k (by omega) (by omega)

private theorem runBandBlocks_sound :
    ∀ (b blockSize m P y0 q : Nat),
      P = 3 ^ m → 1 ≤ m → y0 < P → y0 % 3 = 1 → 2 * y0 * y0 + 1 = P * q →
      runBandBlocks b blockSize m P y0 q = true →
      ∀ k, m ≤ k → k < m + b * blockSize →
        ∃ yk qk, yk < 3 ^ k ∧ yk % 3 = 1 ∧ 2 * yk * yk + 1 = 3 ^ k * qk ∧
          checkBandStep k yk qk = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hge, hlt => by omega
  | b + 1, blockSize, m, P, y0, q, hP, hm1, hlt0, hmod0, heq0, hrun, k, hge, hlt => by
    unfold runBandBlocks at hrun
    rw [Bool.and_eq_true] at hrun
    have ⟨hok1, hok2⟩ := hrun
    have hblk := runBandBlock_sound blockSize m P y0 q hP hm1 hlt0 hmod0 heq0 hok1
    by_cases hlt1 : k < m + blockSize
    · exact hblk.2 k hge hlt1
    · have hs := hblk.1
      have hge' : (runBandBlock blockSize m P y0 q).2.1 ≤ k := by omega
      have hlt' : k < (runBandBlock blockSize m P y0 q).2.1 + b * blockSize := by
        rw [Nat.succ_mul] at hlt
        omega
      exact runBandBlocks_sound b blockSize
        (runBandBlock blockSize m P y0 q).2.1
        (runBandBlock blockSize m P y0 q).2.2.1
        (runBandBlock blockSize m P y0 q).2.2.2.1
        (runBandBlock blockSize m P y0 q).2.2.2.2
        (hs.1.symm ▸ hs.2.1) (by omega) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hok2 k hge' hlt'

set_option maxHeartbeats 0 in
private theorem kernel_band_10000 : runBandBlocks 20 500 1 3 1 1 = true := by
  decide +kernel

private theorem exists_band_checked {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 10000) :
    ∃ y0 q, y0 < 3 ^ m ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ m * q ∧
      checkBandStep m y0 q = true :=
  runBandBlocks_sound 20 500 1 3 1 1 rfl (by decide) (by decide) (by decide) (by decide)
    kernel_band_10000 m hm1 (by omega)

private theorem pow3_dvd_pow3 {a b : Nat} (h : a ≤ b) : 3 ^ a ∣ 3 ^ b := by
  refine ⟨3 ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem add_mod_eq_of_dvd {a b d : Nat} (hd : d ∣ b) : (a + b) % d = a % d := by
  have ⟨k, hk⟩ := hd
  rw [hk, Nat.add_mul_mod_self_left]

/-- Master Hensel band elimination lemma: for any `30 ≤ m ≤ 10000`, `m` even, `m + 30 ≤ L`,
if `3 ^ m ∣ x * x`, `3 ^ m ≤ y`, and `y < (bandLimit m) * 3 ^ m`, then no solution exists. -/
theorem no_band_solution {L m x y : Nat}
    (hm_lo : 30 ≤ m) (hm_hi : m ≤ 10000) (hm_even : m % 2 = 0)
    (hLm : m + 30 ≤ L)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ L)
    (hx_dvd : 3 ^ m ∣ x * x)
    (hy_lo : 3 ^ m ≤ y)
    (hy_hi : y < bandLimit m * 3 ^ m)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, q, hy0_lt, hy0_mod3, hy0_eq, hstep⟩ := exists_band_checked (by omega) hm_hi
  have hPpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hP30 : P30 = 3 ^ 30 := by decide
  have hP30_pos : 0 < P30 := by decide
  have hP30_dvd_m : P30 ∣ 3 ^ m := by rw [hP30]; exact pow3_dvd_pow3 hm_lo
  have hP30_dvd_Lm : P30 ∣ 3 ^ (L - m) := by rw [hP30]; exact pow3_dvd_pow3 (by omega)
  have hlim_pos : 0 < bandLimit m := by
    unfold bandLimit
    rw [show (m < 30 || m % 2 != 0) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  unfold checkBandStep at hstep
  dsimp only at hstep
  rw [show (bandLimit m == 0) = false by simp only [beq_eq_false_iff_ne]; omega] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  have hloop := checkLoop_sound (q % P30) ((4 * y0) % P30) ((P30 - (4 * y0) % P30) % P30)
    (bandLimit m) 0 (by simpa [Nat.mod_mod] using hstep)
  -- Quotient u2 = (x * x) / 3 ^ m inherits digit-0/1 property
  let u2 := (x * x) / 3 ^ m
  have hu2_eq : 3 ^ m * u2 = x * x := Nat.mul_div_cancel' hx_dvd
  have hu2_dig : ∀ j, u2 / 3 ^ j % 3 ≤ 1 := by
    intro j
    have h1 : u2 / 3 ^ j = (x * x) / 3 ^ (m + j) := by
      dsimp only [u2]; rw [Nat.div_div_eq_div_mul, Nat.pow_add]
    rw [h1]; exact hdig (m + j)
  -- 3 ^ m divides 2 * y * y + 1
  have hdvd_y : 3 ^ m ∣ 2 * y * y + 1 := by
    rw [heq]
    have h1 : 3 ^ m ∣ 2 * x * x := by
      rw [Nat.mul_assoc]; exact Nat.dvd_trans hx_dvd (Nat.dvd_mul_left _ 2)
    have h2 : 3 ^ m ∣ 3 ^ L := pow3_dvd_pow3 (by omega)
    exact Nat.dvd_add h1 h2
  -- Write y = t * 3 ^ m + r with r < 3 ^ m
  let t := y / 3 ^ m
  let r := y % 3 ^ m
  have hy_decomp : y = t * 3 ^ m + r := by
    dsimp only [t, r]; have h := Nat.div_add_mod y (3 ^ m); rw [Nat.mul_comm] at h; omega
  have hr_lt : r < 3 ^ m := Nat.mod_lt y hPpos
  have hr_dvd : 3 ^ m ∣ 2 * r * r + 1 := by
    have hrel : 2 * y * y + 1 = (2 * r * r + 1) + 3 ^ m * (2 * t * t * 3 ^ m + 4 * t * r) := by grind
    have hsub : 2 * r * r + 1 = (2 * y * y + 1) - 3 ^ m * (2 * t * t * 3 ^ m + 4 * t * r) := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd_y (Nat.dvd_mul_right (3 ^ m) _)
  have hy0_dvd : 3 ^ m ∣ 2 * y0 * y0 + 1 := ⟨q, hy0_eq⟩
  have hL_split : 3 ^ L = 3 ^ m * 3 ^ (L - m) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have ht_ge1 : 1 ≤ t := by
    dsimp only [t]
    exact (Nat.le_div_iff_mul_le hPpos).mpr (by simpa using hy_lo)
  have ht_lt : t < bandLimit m := by
    dsimp only [t]
    exact (Nat.div_lt_iff_lt_mul hPpos).mpr hy_hi
  cases hensel_unique hy0_lt hy0_mod3 hy0_dvd hr_lt hr_dvd with
  | inl hr_y0 =>
    -- Case 1: y = t * 3^m + y0, 1 <= t < bandLimit m
    have hy_val : y = t * 3 ^ m + y0 := by rw [hy_decomp, hr_y0]
    have hmul_eq : 3 ^ m * (2 * u2 + 3 ^ (L - m)) = 3 ^ m * (q + 4 * y0 * t + 2 * t * t * 3 ^ m) := by
      grind
    have hq_eq : 2 * u2 + 3 ^ (L - m) = q + 4 * y0 * t + 2 * t * t * 3 ^ m :=
      Nat.eq_of_mul_eq_mul_left hPpos hmul_eq
    have hmod_eq : (2 * u2) % P30 = (q % P30 + t * ((4 * y0) % P30)) % P30 := by
      have h1 : (2 * u2 + 3 ^ (L - m)) % P30 = (2 * u2) % P30 := add_mod_eq_of_dvd hP30_dvd_Lm
      have h2 : (q + 4 * y0 * t + 2 * t * t * 3 ^ m) % P30 = (q + 4 * y0 * t) % P30 :=
        add_mod_eq_of_dvd (Nat.dvd_trans hP30_dvd_m (Nat.dvd_mul_left _ _))
      rw [← h1, hq_eq, h2, Nat.mul_comm (4 * y0) t]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hchk := (hloop t ht_ge1 (by omega)).1
    simp only [Nat.zero_add] at hchk
    exact more6_1_contradicts_double hu2_dig hmod_eq hchk
  | inr hr_comp =>
    -- Case 2: y + y0 = s * 3^m where s = t + 1, 1 <= s <= bandLimit m
    let s := t + 1
    have hs_ge1 : 1 ≤ s := by omega
    have hs_le : s ≤ bandLimit m := by omega
    have hy_add : y + y0 = s * 3 ^ m := by
      have : r + y0 = 3 ^ m := by omega
      grind
    have hmul_eq : 3 ^ m * (2 * u2 + 3 ^ (L - m) + 4 * y0 * s) =
        3 ^ m * (q + 2 * s * s * 3 ^ m) := by
      have hy_sq : (y + y0) * (y + y0) = (s * 3 ^ m) * (s * 3 ^ m) := by rw [hy_add]
      grind
    have hq_eq : 2 * u2 + 3 ^ (L - m) + 4 * y0 * s = q + 2 * s * s * 3 ^ m :=
      Nat.eq_of_mul_eq_mul_left hPpos hmul_eq
    let step := (4 * y0) % P30
    let negStep := (P30 - step) % P30
    have hstep_cancel : (step + negStep) % P30 = 0 := by
      have hlt_s : step < P30 := Nat.mod_lt _ hP30_pos
      dsimp only [negStep]
      by_cases h0 : step = 0
      · rw [h0]; decide
      · rw [Nat.mod_eq_of_lt (by omega : P30 - step < P30), Nat.add_sub_of_le (by omega)]
        exact Nat.mod_self P30
    have hmod_step : (2 * u2 + s * step) % P30 = q % P30 := by
      have h1 : (2 * u2 + 3 ^ (L - m) + 4 * y0 * s) % P30 = (2 * u2 + s * step) % P30 := by
        rw [show 2 * u2 + 3 ^ (L - m) + 4 * y0 * s = (2 * u2 + 4 * y0 * s) + 3 ^ (L - m) by omega,
            add_mod_eq_of_dvd hP30_dvd_Lm, Nat.mul_comm (4 * y0) s]
        dsimp only [step]
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have h2 : (q + 2 * s * s * 3 ^ m) % P30 = q % P30 :=
        add_mod_eq_of_dvd (Nat.dvd_trans hP30_dvd_m (Nat.dvd_mul_left _ _))
      rw [← h1, hq_eq, h2]
    have hmod_eq : (2 * u2) % P30 = (q % P30 + s * negStep) % P30 := by
      have hzero : (s * (step + negStep)) % P30 = 0 := by
        rw [Nat.mul_mod, hstep_cancel, Nat.mul_zero, Nat.zero_mod]
      have hadd : (2 * u2 + s * (step + negStep)) % P30 = (2 * u2) % P30 := by
        rw [Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
      rw [← hadd, show 2 * u2 + s * (step + negStep) = (2 * u2 + s * step) + s * negStep by grind,
          Nat.add_mod, hmod_step, ← Nat.add_mod, Nat.mod_add_mod]
    have hchk := (hloop s hs_ge1 hs_le).2
    simp only [Nat.zero_add] at hchk
    exact more6_1_contradicts_double hu2_dig hmod_eq hchk

private theorem lt_of_sq_lt {a b : Nat} (h : a * a < b * b) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have := Nat.mul_le_mul hge hge
    omega

/-! ### Direct Corollaries for `d = 1, 2` (`v ≤ 5000`, `L ≤ 20005`) and `d = 3` (`v ≤ 2000`, `L ≤ 8007`) -/

/-- **Band `d ≤ 2` Elimination (`15 ≤ v ≤ 5000`, `2*v < n ≤ 2*v + 2`, `L ∈ {2*n, 2*n+1}`)**:
Eliminates ALL solutions with `2*v < n ≤ 2*v + 2` up to `v = 5000` (`L ≤ 20005`). -/
theorem no_band_d2_le_5000 {L n v x y : Nat}
    (hv_lo : 15 ≤ v) (hv_hi : v ≤ 5000)
    (hL_lo : 2 * n ≤ L) (hL_hi : L ≤ 2 * n + 1)
    (hn_lo : 2 * v < n) (hn_hi : n ≤ 2 * v + 2)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ L)
    (hx_dvd : 3 ^ v ∣ x)
    (hy_hi : y * y < 3 ^ L)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have hx2_dvd : 3 ^ (2 * v) ∣ x * x := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_dvd_mul hx_dvd hx_dvd
  have hy_lo : 3 ^ (2 * v) ≤ y := by
    match Nat.lt_or_ge y (3 ^ (2 * v)) with
    | Or.inr h => exact h
    | Or.inl h1 =>
      have h2 : y * y < 3 ^ (2 * v) * 3 ^ (2 * v) := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      have h3 : 3 ^ (2 * v) * 3 ^ (2 * v) = 3 ^ (4 * v) := by
        rw [← Nat.pow_add, show 2 * v + 2 * v = 4 * v by omega]
      have h4 : 3 ^ (4 * v + 2) ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 3 ^ (4 * v + 2) = 9 * 3 ^ (4 * v) := by
        rw [Nat.pow_add, Nat.mul_comm]
      have h6 : 2 * y * y = 2 * (y * y) := Nat.mul_assoc 2 y y
      omega
  have hlim : 18 ≤ bandLimit (2 * v) := by
    unfold bandLimit
    rw [show (2 * v < 30 || (2 * v) % 2 != 0) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  have hy_bound : y < bandLimit (2 * v) * 3 ^ (2 * v) := by
    have h1 : y < 2 * 3 ^ n := by
      apply lt_of_sq_lt
      have h2 : 3 ^ L ≤ 3 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) hL_hi
      have h3 : 3 ^ (2 * n + 1) = 3 * (3 ^ n * 3 ^ n) := by
        rw [Nat.pow_succ', ← Nat.pow_add, Nat.two_mul]
      have h4 : (2 * 3 ^ n) * (2 * 3 ^ n) = 4 * (3 ^ n * 3 ^ n) := by grind
      omega
    have h2 : 3 ^ n ≤ 9 * 3 ^ (2 * v) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hn_hi
      rw [Nat.pow_add, Nat.mul_comm] at this
      simpa using this
    have h3 : 18 * 3 ^ (2 * v) ≤ bandLimit (2 * v) * 3 ^ (2 * v) :=
      Nat.mul_le_mul_right _ hlim
    omega
  exact no_band_solution (by omega) (by omega) (by omega) (by omega) heq hx2_dvd hy_lo hy_bound hdig

/-- **Band `d ≤ 3` Elimination (`15 ≤ v ≤ 2000`, `2*v < n ≤ 2*v + 3`, `L ∈ {2*n, 2*n+1}`)**:
Eliminates ALL solutions with `2*v < n ≤ 2*v + 3` up to `v = 2000` (`L ≤ 8007`). -/
theorem no_band_d3_le_2000 {L n v x y : Nat}
    (hv_lo : 15 ≤ v) (hv_hi : v ≤ 2000)
    (hL_lo : 2 * n ≤ L) (hL_hi : L ≤ 2 * n + 1)
    (hn_lo : 2 * v < n) (hn_hi : n ≤ 2 * v + 3)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ L)
    (hx_dvd : 3 ^ v ∣ x)
    (hy_hi : y * y < 3 ^ L)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have hx2_dvd : 3 ^ (2 * v) ∣ x * x := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_dvd_mul hx_dvd hx_dvd
  have hy_lo : 3 ^ (2 * v) ≤ y := by
    match Nat.lt_or_ge y (3 ^ (2 * v)) with
    | Or.inr h => exact h
    | Or.inl h1 =>
      have h2 : y * y < 3 ^ (2 * v) * 3 ^ (2 * v) := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      have h3 : 3 ^ (2 * v) * 3 ^ (2 * v) = 3 ^ (4 * v) := by
        rw [← Nat.pow_add, show 2 * v + 2 * v = 4 * v by omega]
      have h4 : 3 ^ (4 * v + 2) ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 3 ^ (4 * v + 2) = 9 * 3 ^ (4 * v) := by
        rw [Nat.pow_add, Nat.mul_comm]
      have h6 : 2 * y * y = 2 * (y * y) := Nat.mul_assoc 2 y y
      omega
  have hlim : bandLimit (2 * v) = 54 := by
    unfold bandLimit
    rw [show (2 * v < 30 || (2 * v) % 2 != 0) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_pos (by omega)]
  have hy_bound : y < bandLimit (2 * v) * 3 ^ (2 * v) := by
    rw [hlim]
    have h1 : y < 2 * 3 ^ n := by
      apply lt_of_sq_lt
      have h2 : 3 ^ L ≤ 3 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) hL_hi
      have h3 : 3 ^ (2 * n + 1) = 3 * (3 ^ n * 3 ^ n) := by
        rw [Nat.pow_succ', ← Nat.pow_add, Nat.two_mul]
      have h4 : (2 * 3 ^ n) * (2 * 3 ^ n) = 4 * (3 ^ n * 3 ^ n) := by grind
      omega
    have h2 : 3 ^ n ≤ 27 * 3 ^ (2 * v) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hn_hi
      rw [Nat.pow_add, Nat.mul_comm] at this
      simpa using this
    omega
  exact no_band_solution (by omega) (by omega) (by omega) (by omega) heq hx2_dvd hy_lo hy_bound hdig

end A402459.HenselBandCollapse

#print axioms A402459.HenselBandCollapse.no_band_solution
#print axioms A402459.HenselBandCollapse.no_band_d2_le_5000
#print axioms A402459.HenselBandCollapse.no_band_d3_le_2000
