/-!
# Zero-Squaring `O(n)` 3-adic Hensel Collapse Theorem for OEIS A402459 (`n ≤ 10000`, `L ≤ 20001`)

Self-contained zero-Mathlib Lean 4.33.1 formal proof eliminating **all `n ≤ 10000` (`L ≤ 20001`)**
across all three high-valuation (`n ≤ 2 * v`, i.e., `3^n ∣ 2 * y^2 + 1`) branches of OEIS A402459:

By maintaining the exact Hensel quotient invariant `2 * y₀^2 + 1 = 3^n * q` with `y₀ < 3^n` and
`y₀ % 3 = 1`, each lift `n → n + 1` and all six window/digit checks (`y = 3^n + y₀`, `y = 2*3^n - y₀`,
`y = y₀`, `y = 3^n - y₀`) perform **zero big-integer multiplications** (only linear shifts/additions
and division by `3`), enabling a single kernel proof over `10000` consecutive exponents:
- `A402459.HenselCollapse10000.no_odd_hi_le_10000` (`R3.H1.R1.H2` collapse: `10 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20003 ≤ L`**).
- `A402459.HenselCollapse10000.no_odd_lo_le_10000` (`R3.H2` with `n ≤ 2*v`: `10 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20003 ≤ L`**).
- `A402459.HenselCollapse10000.no_even_hiV_le_10000` (`R3.H3` with `n ≤ 2*v`: `1 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20002 ≤ L`**).

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib dependency.
-/

namespace A402459.HenselCollapse10000

/-! ### 729-bit 6-trit digit-2 detector (`24` trits via 4 blocks) -/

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

/-! ### Elementary 3-adic divisibility & Hensel uniqueness (zero Mathlib) -/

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

/-! ### Zero-squaring `O(n)` Hensel state machine (`2 * y0 * y0 + 1 = P * q`) -/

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
  have hP3 : P % 3 = 0 := by omega
  have hq3_lt : q % 3 < 3 := Nat.mod_lt q (by decide)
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

/-- Zero-squaring check of all 6 windows (`y = P + y0`, `2*P - y0`, `y0`, `P - y0`) at `(n, P, y0, q)`. -/
def checkStep (n P y0 q : Nat) : Bool :=
  let okEven1 := if 5 * P ≤ 3 * q && 3 * q < 6 * P then more6 4 ((q - P) / 2) else true
  let se := 2 * P + q - 4 * y0
  let okEven2 := if 5 * P ≤ 3 * se && 3 * se < 6 * P then more6 4 ((se - P) / 2) else true
  let okOdd :=
    if n < 10 then true
    else
      let s1 := q + 4 * y0
      let ok1 := if P < s1 && s1 < 4 * P then more6 4 ((s1 - P) / 2) else true
      let s2 := 8 * P + q - 8 * y0
      let ok2 := if 3 * P < s2 && s2 < 6 * P then more6 4 ((s2 - 3 * P) / 2) else true
      ok1 && ok2
  okEven1 && okEven2 && okOdd

def runBlock : Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, n, P, y0, q => (true, n, P, y0, q)
  | steps + 1, n, P, y0, q =>
    if checkStep n P y0 q then
      let (y1, q1) := nextState P y0 q
      runBlock steps (n + 1) (3 * P) y1 q1
    else (false, n, P, y0, q)

def runBlocks : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | b + 1, blockSize, n, P, y0, q =>
    let (ok, n', P', y0', q') := runBlock blockSize n P y0 q
    ok && runBlocks b blockSize n' P' y0' q'

private theorem runBlock_sound :
    ∀ (steps n P y0 q : Nat),
      P = 3 ^ n → 1 ≤ n → y0 < P → y0 % 3 = 1 → 2 * y0 * y0 + 1 = P * q →
      (runBlock steps n P y0 q).1 = true →
      (let r := runBlock steps n P y0 q
       r.2.1 = n + steps ∧ r.2.2.1 = 3 ^ (n + steps) ∧
       r.2.2.2.1 < r.2.2.1 ∧ r.2.2.2.1 % 3 = 1 ∧
       2 * r.2.2.2.1 * r.2.2.2.1 + 1 = r.2.2.1 * r.2.2.2.2) ∧
      (∀ k, n ≤ k → k < n + steps →
        ∃ yk qk, yk < 3 ^ k ∧ yk % 3 = 1 ∧ 2 * yk * yk + 1 = 3 ^ k * qk ∧
          checkStep k (3 ^ k) yk qk = true)
  | 0, n, P, y0, q, hP, _, hlt0, hmod0, heq0, _ => by
    refine ⟨⟨by simp [runBlock], by simpa [runBlock] using hP, by simpa [runBlock] using hlt0,
      by simpa [runBlock] using hmod0, by simpa [runBlock] using heq0⟩, ?_⟩
    intro k hge hlt; omega
  | steps + 1, n, P, y0, q, hP, hn1, hlt0, hmod0, heq0, hok => by
    unfold runBlock at hok ⊢
    cases hcs : checkStep n P y0 q with
    | false => rw [hcs] at hok; simp at hok
    | true =>
      simp only [hcs, ↓reduceIte] at hok ⊢
      have h3P : 3 ∣ P := by
        rw [hP]
        refine ⟨3 ^ (n - 1), ?_⟩
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
      have hnext := nextState_spec h3P hlt0 hmod0 heq0
      have hPnext : 3 * P = 3 ^ (n + 1) := by rw [hP, Nat.pow_succ']
      have hih := runBlock_sound steps (n + 1) (3 * P) (nextState P y0 q).1 (nextState P y0 q).2
        hPnext (by omega) hnext.1 hnext.2.1 hnext.2.2 hok
      refine ⟨?_, ?_⟩
      · have h1 := hih.1
        refine ⟨by omega, ?_, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
        rw [show n + (steps + 1) = n + 1 + steps by omega]; exact h1.2.1
      · intro k hge hlt
        by_cases hkn : k = n
        · subst hkn
          exact ⟨y0, q, hP ▸ hlt0, hmod0, hP ▸ heq0, hP ▸ hcs⟩
        · exact hih.2 k (by omega) (by omega)

private theorem runBlocks_sound :
    ∀ (b blockSize n P y0 q : Nat),
      P = 3 ^ n → 1 ≤ n → y0 < P → y0 % 3 = 1 → 2 * y0 * y0 + 1 = P * q →
      runBlocks b blockSize n P y0 q = true →
      ∀ k, n ≤ k → k < n + b * blockSize →
        ∃ yk qk, yk < 3 ^ k ∧ yk % 3 = 1 ∧ 2 * yk * yk + 1 = 3 ^ k * qk ∧
          checkStep k (3 ^ k) yk qk = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hge, hlt => by omega
  | b + 1, blockSize, n, P, y0, q, hP, hn1, hlt0, hmod0, heq0, hrun, k, hge, hlt => by
    unfold runBlocks at hrun
    rw [Bool.and_eq_true] at hrun
    have ⟨hok1, hok2⟩ := hrun
    have hblk := runBlock_sound blockSize n P y0 q hP hn1 hlt0 hmod0 heq0 hok1
    by_cases hlt1 : k < n + blockSize
    · exact hblk.2 k hge hlt1
    · have hs := hblk.1
      have hge' : (runBlock blockSize n P y0 q).2.1 ≤ k := by omega
      have hlt' : k < (runBlock blockSize n P y0 q).2.1 + b * blockSize := by
        rw [Nat.succ_mul] at hlt
        omega
      exact runBlocks_sound b blockSize
        (runBlock blockSize n P y0 q).2.1
        (runBlock blockSize n P y0 q).2.2.1
        (runBlock blockSize n P y0 q).2.2.2.1
        (runBlock blockSize n P y0 q).2.2.2.2
        (hs.1.symm ▸ hs.2.1) (by omega) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hok2 k hge' hlt'

set_option maxHeartbeats 0 in
private theorem kernel_10000 : runBlocks 20 500 1 3 1 1 = true := by
  decide +kernel

private theorem exists_hensel_checked {n : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 10000) :
    ∃ y0 q, y0 < 3 ^ n ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ n * q ∧
      checkStep n (3 ^ n) y0 q = true :=
  runBlocks_sound 20 500 1 3 1 1 rfl (by decide) (by decide) (by decide) (by decide) kernel_10000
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

private theorem odd_collapse_core {n x y : Nat} (hn1 : 10 ≤ n) (hn2 : n ≤ 10000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n + 1))
    (hval_lo : 3 * (3 ^ n * 3 ^ n) < 2 * y * y + 1)
    (hval_hi : 2 * y * y + 1 < 6 * (3 ^ n * 3 ^ n))
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, q, hy0_lt, hy0_mod3, hy0_eq, hstep⟩ := exists_hensel_checked (by omega) hn2
  have hPpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3P2 : 3 * (3 ^ n * 3 ^ n) = 3 ^ (2 * n + 1) := by rw [hP2, Nat.pow_succ']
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
  have hy0_dvd : 3 ^ n ∣ 2 * y0 * y0 + 1 := ⟨q, hy0_eq⟩
  have hr_cases : r = y0 ∨ r = 3 ^ n - y0 :=
    hensel_unique hy0_lt hy0_mod3 hy0_dvd hr_lt hr_dvd
  dsimp only [checkStep] at hstep
  simp only [Bool.and_eq_true] at hstep
  have hok_odd := hstep.2
  rw [if_neg (by omega), Bool.and_eq_true] at hok_odd
  cases hr_cases with
  | inl hr_y0 =>
    have hok1 := hok_odd.1
    have hval_id : 2 * y * y + 1 = 3 ^ n * (q + 4 * y0 + 2 * 3 ^ n) := by grind
    have hs1_lo : 3 ^ n < q + 4 * y0 := by
      have : 3 ^ n * (3 * 3 ^ n) < 3 ^ n * (q + 4 * y0 + 2 * 3 ^ n) := by grind
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hs1_hi : q + 4 * y0 < 4 * 3 ^ n := by
      have : 3 ^ n * (q + 4 * y0 + 2 * 3 ^ n) < 3 ^ n * (6 * 3 ^ n) := by grind
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    simp only [hs1_lo, hs1_hi, decide_true, and_self, ↓reduceIte] at hok1
    have hq_eq : (q + 4 * y0 - 3 ^ n) / 2 = (x * x) / 3 ^ n := by
      have h2x : 2 * (x * x) = 3 ^ n * (q + 4 * y0 - 3 ^ n) := by
        have hadd : 2 * (x * x) + 3 ^ n * 3 ^ n = 3 ^ n * (q + 4 * y0) := by
          have h1 : 3 ^ n * (q + 4 * y0 + 2 * 3 ^ n) = 3 ^ n * (q + 4 * y0) + 2 * (3 ^ n * 3 ^ n) := by
            rw [Nat.mul_add, Nat.mul_left_comm]
          have h2 : 2 * (x * x) + 3 * (3 ^ n * 3 ^ n) = 3 ^ n * (q + 4 * y0 + 2 * 3 ^ n) := by
            rw [← Nat.mul_assoc 2, h3P2, ← heq, hval_id]
          omega
        rw [Nat.mul_sub_left_distrib]; omega
      have hmul : 3 ^ n * (2 * ((x * x) / 3 ^ n)) = 3 ^ n * (q + 4 * y0 - 3 ^ n) := by
        have hdvd_x2 : 3 ^ n ∣ x * x := by
          have : 3 ^ n ∣ 2 * (x * x) := ⟨q + 4 * y0 - 3 ^ n, h2x⟩
          exact pow3_dvd_of_dvd_two_mul this
        have hdiv : 3 ^ n * ((x * x) / 3 ^ n) = x * x := Nat.mul_div_cancel' hdvd_x2
        grind
      have h2eq : 2 * ((x * x) / 3 ^ n) = q + 4 * y0 - 3 ^ n :=
        Nat.eq_of_mul_eq_mul_left hPpos hmul
      omega
    rw [hq_eq] at hok1
    exact more6_contradicts_dig n rfl hdig hok1
  | inr hr_comp =>
    have hok2 := hok_odd.2
    have h8y_le : 8 * y0 ≤ 8 * 3 ^ n + q := by omega
    have hval_id : 2 * y * y + 1 = 3 ^ n * (8 * 3 ^ n + q - 8 * y0) := by
      have hy_add : y + y0 = 2 * 3 ^ n := by omega
      have hsum : 2 * y * y + 1 + 3 ^ n * (8 * y0) = 3 ^ n * (8 * 3 ^ n + q) := by grind
      rw [Nat.mul_sub_left_distrib]
      omega
    have hs2_lo : 3 * 3 ^ n < 8 * 3 ^ n + q - 8 * y0 := by
      have : 3 ^ n * (3 * 3 ^ n) < 3 ^ n * (8 * 3 ^ n + q - 8 * y0) := by grind
      exact Nat.lt_of_mul_lt_mul_left this
    have hs2_hi : 8 * 3 ^ n + q - 8 * y0 < 6 * 3 ^ n := by
      have : 3 ^ n * (8 * 3 ^ n + q - 8 * y0) < 3 ^ n * (6 * 3 ^ n) := by grind
      exact Nat.lt_of_mul_lt_mul_left this
    simp only [hs2_lo, hs2_hi, decide_true, and_self, ↓reduceIte] at hok2
    have hq_eq : (8 * 3 ^ n + q - 8 * y0 - 3 * 3 ^ n) / 2 = (x * x) / 3 ^ n := by
      have h2x : 2 * (x * x) = 3 ^ n * (8 * 3 ^ n + q - 8 * y0 - 3 * 3 ^ n) := by
        rw [Nat.mul_sub_left_distrib]; grind
      have hdvd_x2 : 3 ^ n ∣ x * x :=
        pow3_dvd_of_dvd_two_mul ⟨8 * 3 ^ n + q - 8 * y0 - 3 * 3 ^ n, h2x⟩
      have hdiv : 3 ^ n * ((x * x) / 3 ^ n) = x * x := Nat.mul_div_cancel' hdvd_x2
      have hmul : 3 ^ n * (2 * ((x * x) / 3 ^ n)) = 3 ^ n * (8 * 3 ^ n + q - 8 * y0 - 3 * 3 ^ n) := by grind
      have h2eq : 2 * ((x * x) / 3 ^ n) = 8 * 3 ^ n + q - 8 * y0 - 3 * 3 ^ n :=
        Nat.eq_of_mul_eq_mul_left hPpos hmul
      omega
    rw [hq_eq] at hok2
    exact more6_contradicts_dig n rfl hdig hok2

/-! ### Main unconditional theorems (`n ≤ 10000`, `L ≤ 20001`) -/

/-- **Theorem 1 (`R3.H1.R1.H2` collapse up to `n = 10000`, `L = 20001`)**. -/
theorem no_odd_hi_le_10000 {n x y : Nat} (hn1 : 10 ≤ n) (hn2 : n ≤ 10000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n + 1))
    (hx_lo : 3 ^ n ≤ x) (hy_hi : y * y < 3 ^ (2 * n + 1))
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3P2 : 3 * (3 ^ n * 3 ^ n) = 3 ^ (2 * n + 1) := by rw [hP2, Nat.pow_succ']
  have hx2 : 3 ^ n * 3 ^ n ≤ x * x := Nat.mul_le_mul hx_lo hx_lo
  have hPpos : 0 < 3 ^ n * 3 ^ n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact odd_collapse_core hn1 hn2 heq (by grind) (by grind) hdvd_y hdig

/-- **Theorem 2 (`R3.H2` high-valuation collapse up to `n = 10000`, `L = 20001`)**. -/
theorem no_odd_lo_le_10000 {n x y : Nat} (hn1 : 10 ≤ n) (hn2 : n ≤ 10000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n + 1))
    (hx_pos : 0 < x) (hx_hi : x < 3 ^ n)
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3P2 : 3 * (3 ^ n * 3 ^ n) = 3 ^ (2 * n + 1) := by rw [hP2, Nat.pow_succ']
  have hx2_pos : 0 < x * x := Nat.mul_pos hx_pos hx_pos
  have hx2_lt : x * x < 3 ^ n * 3 ^ n := Nat.mul_lt_mul_of_lt_of_lt hx_hi hx_hi
  exact odd_collapse_core hn1 hn2 heq (by grind) (by grind) hdvd_y hdig

/-- **Theorem 3 (`R3.H3` high-valuation collapse up to `n = 10000`, `L = 20000`)**. -/
theorem no_even_hiV_le_10000 {n x y : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 10000)
    (heq : 2 * y * y + 1 = 2 * x * x + 3 ^ (2 * n))
    (hx_lo : 3 ^ (2 * n - 1) ≤ x * x) (hy_hi : y * y < 3 ^ (2 * n))
    (hdvd_y : 3 ^ n ∣ 2 * y * y + 1)
    (hdig : ∀ i : Nat, (x * x) / 3 ^ i % 3 ≤ 1) : False := by
  have ⟨y0, q, hy0_lt, hy0_mod3, hy0_eq, hstep⟩ := exists_hensel_checked hn1 hn2
  have hPpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hP2 : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  have h3prev : 3 * 3 ^ (2 * n - 1) = 3 ^ n * 3 ^ n := by
    rw [hP2, ← Nat.pow_succ', Nat.succ_eq_add_one, show (2 * n - 1) + 1 = 2 * n by omega]
  have hval_lo : 5 * (3 ^ n * 3 ^ n) ≤ 3 * (2 * y * y + 1) := by grind
  have hval_hi : 3 * (2 * y * y + 1) < 6 * (3 ^ n * 3 ^ n) := by grind
  have hy_lt : y < 3 ^ n := lt_of_sq_lt (by rwa [hP2])
  have hy0_dvd : 3 ^ n ∣ 2 * y0 * y0 + 1 := ⟨q, hy0_eq⟩
  have hy_cases : y = y0 ∨ y = 3 ^ n - y0 :=
    hensel_unique hy0_lt hy0_mod3 hy0_dvd hy_lt hdvd_y
  dsimp only [checkStep] at hstep
  simp only [Bool.and_eq_true] at hstep
  cases hy_cases with
  | inl hy_y0 =>
    have hok := hstep.1.1
    have hq_lo : 5 * 3 ^ n ≤ 3 * q := by
      have : 3 ^ n * (5 * 3 ^ n) ≤ 3 ^ n * (3 * q) := by grind
      exact Nat.le_of_mul_le_mul_left this hPpos
    have hq_hi : 3 * q < 6 * 3 ^ n := by
      have : 3 ^ n * (3 * q) < 3 ^ n * (6 * 3 ^ n) := by grind
      exact Nat.lt_of_mul_lt_mul_left this
    simp only [hq_lo, hq_hi, decide_true, and_self, ↓reduceIte] at hok
    have hq_eq : (q - 3 ^ n) / 2 = (x * x) / 3 ^ n := by
      have h2x : 2 * (x * x) = 3 ^ n * (q - 3 ^ n) := by
        rw [Nat.mul_sub_left_distrib]; grind
      have hdvd_x2 : 3 ^ n ∣ x * x := pow3_dvd_of_dvd_two_mul ⟨q - 3 ^ n, h2x⟩
      have hdiv : 3 ^ n * ((x * x) / 3 ^ n) = x * x := Nat.mul_div_cancel' hdvd_x2
      have hmul : 3 ^ n * (2 * ((x * x) / 3 ^ n)) = 3 ^ n * (q - 3 ^ n) := by grind
      have h2eq : 2 * ((x * x) / 3 ^ n) = q - 3 ^ n := Nat.eq_of_mul_eq_mul_left hPpos hmul
      omega
    rw [hq_eq] at hok
    exact more6_contradicts_dig n rfl hdig hok
  | inr hy_comp =>
    have hok := hstep.1.2
    have hval_id : 2 * y * y + 1 = 3 ^ n * (2 * 3 ^ n + q - 4 * y0) := by
      have hy_add : y + y0 = 3 ^ n := by omega
      have hsum : 2 * y * y + 1 + 3 ^ n * (4 * y0) = 3 ^ n * (2 * 3 ^ n + q) := by grind
      rw [Nat.mul_sub_left_distrib]
      omega
    have hse_lo : 5 * 3 ^ n ≤ 3 * (2 * 3 ^ n + q - 4 * y0) := by
      have : 3 ^ n * (5 * 3 ^ n) ≤ 3 ^ n * (3 * (2 * 3 ^ n + q - 4 * y0)) := by grind
      exact Nat.le_of_mul_le_mul_left this hPpos
    have hse_hi : 3 * (2 * 3 ^ n + q - 4 * y0) < 6 * 3 ^ n := by
      have : 3 ^ n * (3 * (2 * 3 ^ n + q - 4 * y0)) < 3 ^ n * (6 * 3 ^ n) := by grind
      exact Nat.lt_of_mul_lt_mul_left this
    simp only [hse_lo, hse_hi, decide_true, and_self, ↓reduceIte] at hok
    have hq_eq : (2 * 3 ^ n + q - 4 * y0 - 3 ^ n) / 2 = (x * x) / 3 ^ n := by
      have h2x : 2 * (x * x) = 3 ^ n * (2 * 3 ^ n + q - 4 * y0 - 3 ^ n) := by
        rw [Nat.mul_sub_left_distrib]; grind
      have hdvd_x2 : 3 ^ n ∣ x * x :=
        pow3_dvd_of_dvd_two_mul ⟨2 * 3 ^ n + q - 4 * y0 - 3 ^ n, h2x⟩
      have hdiv : 3 ^ n * ((x * x) / 3 ^ n) = x * x := Nat.mul_div_cancel' hdvd_x2
      have hmul : 3 ^ n * (2 * ((x * x) / 3 ^ n)) = 3 ^ n * (2 * 3 ^ n + q - 4 * y0 - 3 ^ n) := by grind
      have h2eq : 2 * ((x * x) / 3 ^ n) = 2 * 3 ^ n + q - 4 * y0 - 3 ^ n :=
        Nat.eq_of_mul_eq_mul_left hPpos hmul
      omega
    rw [hq_eq] at hok
    exact more6_contradicts_dig n rfl hdig hok

end A402459.HenselCollapse10000

#print axioms A402459.HenselCollapse10000.no_odd_hi_le_10000
#print axioms A402459.HenselCollapse10000.no_odd_lo_le_10000
#print axioms A402459.HenselCollapse10000.no_even_hiV_le_10000
