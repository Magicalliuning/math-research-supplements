import OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R1_H2_R1

/-!
A402459. Independent proof of the valuation bounds for the parity step.
Liuning Peng (@Magicalliuning), with OpenAI Codex. Adapted from the author's
Hensel, Padé and sparse-checkpoint arguments. The kernel checks every
block, every proposed seed and every checkpoint.
https://github.com/Magicalliuning/math-research-supplements/tree/c06828443aa07e91f98b22041566368e0d5fa2bf/increments/a402459/parity-suffixes
-/
namespace Seed3

def lift : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let q := 3^(2^j)
    let z := lift j
    (z + z*(2*z^2+1)*((q+1)/2))%(q*q)

end Seed3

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


-- The lift seeds are only witnesses. Each exact quotient, sign and range
-- is checked in the kernel independently before the block is used.
private def stateY (n : Nat) := Seed3.lift 14 % 3^n
private def stateQ (n : Nat) := (2*stateY n*stateY n+1)/3^n

set_option maxHeartbeats 0 in
private theorem chunk1 :
    ∀ k : Nat, 1 ≤ k → k < 501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 1 (3^1) (stateY 1) (stateQ 1) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk501 :
    ∀ k : Nat, 501 ≤ k → k < 1001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 501 (3^501) (stateY 501) (stateQ 501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1001 :
    ∀ k : Nat, 1001 ≤ k → k < 1501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 1001 (3^1001) (stateY 1001) (stateQ 1001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1501 :
    ∀ k : Nat, 1501 ≤ k → k < 2001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 1501 (3^1501) (stateY 1501) (stateQ 1501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2001 :
    ∀ k : Nat, 2001 ≤ k → k < 2501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 2001 (3^2001) (stateY 2001) (stateQ 2001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2501 :
    ∀ k : Nat, 2501 ≤ k → k < 3001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 2501 (3^2501) (stateY 2501) (stateQ 2501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3001 :
    ∀ k : Nat, 3001 ≤ k → k < 3501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 3001 (3^3001) (stateY 3001) (stateQ 3001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3501 :
    ∀ k : Nat, 3501 ≤ k → k < 4001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 3501 (3^3501) (stateY 3501) (stateQ 3501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4001 :
    ∀ k : Nat, 4001 ≤ k → k < 4501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 4001 (3^4001) (stateY 4001) (stateQ 4001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4501 :
    ∀ k : Nat, 4501 ≤ k → k < 5001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 4501 (3^4501) (stateY 4501) (stateQ 4501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5001 :
    ∀ k : Nat, 5001 ≤ k → k < 5501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 5001 (3^5001) (stateY 5001) (stateQ 5001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5501 :
    ∀ k : Nat, 5501 ≤ k → k < 6001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 5501 (3^5501) (stateY 5501) (stateQ 5501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6001 :
    ∀ k : Nat, 6001 ≤ k → k < 6501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 6001 (3^6001) (stateY 6001) (stateQ 6001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6501 :
    ∀ k : Nat, 6501 ≤ k → k < 7001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 6501 (3^6501) (stateY 6501) (stateQ 6501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7001 :
    ∀ k : Nat, 7001 ≤ k → k < 7501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 7001 (3^7001) (stateY 7001) (stateQ 7001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7501 :
    ∀ k : Nat, 7501 ≤ k → k < 8001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 7501 (3^7501) (stateY 7501) (stateQ 7501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8001 :
    ∀ k : Nat, 8001 ≤ k → k < 8501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 8001 (3^8001) (stateY 8001) (stateQ 8001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8501 :
    ∀ k : Nat, 8501 ≤ k → k < 9001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 8501 (3^8501) (stateY 8501) (stateQ 8501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9001 :
    ∀ k : Nat, 9001 ≤ k → k < 9501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 9001 (3^9001) (stateY 9001) (stateQ 9001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9501 :
    ∀ k : Nat, 9501 ≤ k → k < 10001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  exact runBlocks_sound 1 500 9501 (3^9501) (stateY 9501) (stateQ 9501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem exists_hensel_checked {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 10000) :
    ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkStep k (3^k) y0 q=true := by
  by_cases h1 : k < 501
  · exact chunk1 k (by omega) h1
  by_cases h501 : k < 1001
  · exact chunk501 k (by omega) h501
  by_cases h1001 : k < 1501
  · exact chunk1001 k (by omega) h1001
  by_cases h1501 : k < 2001
  · exact chunk1501 k (by omega) h1501
  by_cases h2001 : k < 2501
  · exact chunk2001 k (by omega) h2001
  by_cases h2501 : k < 3001
  · exact chunk2501 k (by omega) h2501
  by_cases h3001 : k < 3501
  · exact chunk3001 k (by omega) h3001
  by_cases h3501 : k < 4001
  · exact chunk3501 k (by omega) h3501
  by_cases h4001 : k < 4501
  · exact chunk4001 k (by omega) h4001
  by_cases h4501 : k < 5001
  · exact chunk4501 k (by omega) h4501
  by_cases h5001 : k < 5501
  · exact chunk5001 k (by omega) h5001
  by_cases h5501 : k < 6001
  · exact chunk5501 k (by omega) h5501
  by_cases h6001 : k < 6501
  · exact chunk6001 k (by omega) h6001
  by_cases h6501 : k < 7001
  · exact chunk6501 k (by omega) h6501
  by_cases h7001 : k < 7501
  · exact chunk7001 k (by omega) h7001
  by_cases h7501 : k < 8001
  · exact chunk7501 k (by omega) h7501
  by_cases h8001 : k < 8501
  · exact chunk8001 k (by omega) h8001
  by_cases h8501 : k < 9001
  · exact chunk8501 k (by omega) h8501
  by_cases h9001 : k < 9501
  · exact chunk9001 k (by omega) h9001
  exact chunk9501 k (by omega) (by omega)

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


-- The lift seeds are only witnesses. Each exact quotient, sign and range
-- is checked in the kernel independently before the block is used.
private def stateY (n : Nat) := Seed3.lift 14 % 3^n
private def stateQ (n : Nat) := (2*stateY n*stateY n+1)/3^n

set_option maxHeartbeats 0 in
private theorem chunk1 :
    ∀ k : Nat, 1 ≤ k → k < 251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 1 (3^1) (stateY 1) (stateQ 1) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk251 :
    ∀ k : Nat, 251 ≤ k → k < 501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 251 (3^251) (stateY 251) (stateQ 251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk501 :
    ∀ k : Nat, 501 ≤ k → k < 751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 501 (3^501) (stateY 501) (stateQ 501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk751 :
    ∀ k : Nat, 751 ≤ k → k < 1001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 751 (3^751) (stateY 751) (stateQ 751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1001 :
    ∀ k : Nat, 1001 ≤ k → k < 1251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 1001 (3^1001) (stateY 1001) (stateQ 1001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1251 :
    ∀ k : Nat, 1251 ≤ k → k < 1501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 1251 (3^1251) (stateY 1251) (stateQ 1251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1501 :
    ∀ k : Nat, 1501 ≤ k → k < 1751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 1501 (3^1501) (stateY 1501) (stateQ 1501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk1751 :
    ∀ k : Nat, 1751 ≤ k → k < 2001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 1751 (3^1751) (stateY 1751) (stateQ 1751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2001 :
    ∀ k : Nat, 2001 ≤ k → k < 2251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 2001 (3^2001) (stateY 2001) (stateQ 2001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2251 :
    ∀ k : Nat, 2251 ≤ k → k < 2501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 2251 (3^2251) (stateY 2251) (stateQ 2251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2501 :
    ∀ k : Nat, 2501 ≤ k → k < 2751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 2501 (3^2501) (stateY 2501) (stateQ 2501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk2751 :
    ∀ k : Nat, 2751 ≤ k → k < 3001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 2751 (3^2751) (stateY 2751) (stateQ 2751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3001 :
    ∀ k : Nat, 3001 ≤ k → k < 3251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 3001 (3^3001) (stateY 3001) (stateQ 3001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3251 :
    ∀ k : Nat, 3251 ≤ k → k < 3501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 3251 (3^3251) (stateY 3251) (stateQ 3251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3501 :
    ∀ k : Nat, 3501 ≤ k → k < 3751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 3501 (3^3501) (stateY 3501) (stateQ 3501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk3751 :
    ∀ k : Nat, 3751 ≤ k → k < 4001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 3751 (3^3751) (stateY 3751) (stateQ 3751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4001 :
    ∀ k : Nat, 4001 ≤ k → k < 4251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 4001 (3^4001) (stateY 4001) (stateQ 4001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4251 :
    ∀ k : Nat, 4251 ≤ k → k < 4501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 4251 (3^4251) (stateY 4251) (stateQ 4251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4501 :
    ∀ k : Nat, 4501 ≤ k → k < 4751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 4501 (3^4501) (stateY 4501) (stateQ 4501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk4751 :
    ∀ k : Nat, 4751 ≤ k → k < 5001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 4751 (3^4751) (stateY 4751) (stateQ 4751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5001 :
    ∀ k : Nat, 5001 ≤ k → k < 5251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 5001 (3^5001) (stateY 5001) (stateQ 5001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5251 :
    ∀ k : Nat, 5251 ≤ k → k < 5501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 5251 (3^5251) (stateY 5251) (stateQ 5251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5501 :
    ∀ k : Nat, 5501 ≤ k → k < 5751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 5501 (3^5501) (stateY 5501) (stateQ 5501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk5751 :
    ∀ k : Nat, 5751 ≤ k → k < 6001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 5751 (3^5751) (stateY 5751) (stateQ 5751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6001 :
    ∀ k : Nat, 6001 ≤ k → k < 6251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 6001 (3^6001) (stateY 6001) (stateQ 6001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6251 :
    ∀ k : Nat, 6251 ≤ k → k < 6501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 6251 (3^6251) (stateY 6251) (stateQ 6251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6501 :
    ∀ k : Nat, 6501 ≤ k → k < 6751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 6501 (3^6501) (stateY 6501) (stateQ 6501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk6751 :
    ∀ k : Nat, 6751 ≤ k → k < 7001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 6751 (3^6751) (stateY 6751) (stateQ 6751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7001 :
    ∀ k : Nat, 7001 ≤ k → k < 7251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 7001 (3^7001) (stateY 7001) (stateQ 7001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7251 :
    ∀ k : Nat, 7251 ≤ k → k < 7501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 7251 (3^7251) (stateY 7251) (stateQ 7251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7501 :
    ∀ k : Nat, 7501 ≤ k → k < 7751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 7501 (3^7501) (stateY 7501) (stateQ 7501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk7751 :
    ∀ k : Nat, 7751 ≤ k → k < 8001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 7751 (3^7751) (stateY 7751) (stateQ 7751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8001 :
    ∀ k : Nat, 8001 ≤ k → k < 8251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 8001 (3^8001) (stateY 8001) (stateQ 8001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8251 :
    ∀ k : Nat, 8251 ≤ k → k < 8501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 8251 (3^8251) (stateY 8251) (stateQ 8251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8501 :
    ∀ k : Nat, 8501 ≤ k → k < 8751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 8501 (3^8501) (stateY 8501) (stateQ 8501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk8751 :
    ∀ k : Nat, 8751 ≤ k → k < 9001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 8751 (3^8751) (stateY 8751) (stateQ 8751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9001 :
    ∀ k : Nat, 9001 ≤ k → k < 9251 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 9001 (3^9001) (stateY 9001) (stateQ 9001) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9251 :
    ∀ k : Nat, 9251 ≤ k → k < 9501 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 9251 (3^9251) (stateY 9251) (stateQ 9251) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9501 :
    ∀ k : Nat, 9501 ≤ k → k < 9751 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 9501 (3^9501) (stateY 9501) (stateQ 9501) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem chunk9751 :
    ∀ k : Nat, 9751 ≤ k → k < 10001 →
      ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  exact runBandBlocks_sound 1 250 9751 (3^9751) (stateY 9751) (stateQ 9751) rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem exists_band_checked {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 10000) :
    ∃ y0 q, y0 < 3^k ∧ y0%3=1 ∧ 2*y0*y0+1=3^k*q ∧
      checkBandStep k  y0 q=true := by
  by_cases h1 : k < 251
  · exact chunk1 k (by omega) h1
  by_cases h251 : k < 501
  · exact chunk251 k (by omega) h251
  by_cases h501 : k < 751
  · exact chunk501 k (by omega) h501
  by_cases h751 : k < 1001
  · exact chunk751 k (by omega) h751
  by_cases h1001 : k < 1251
  · exact chunk1001 k (by omega) h1001
  by_cases h1251 : k < 1501
  · exact chunk1251 k (by omega) h1251
  by_cases h1501 : k < 1751
  · exact chunk1501 k (by omega) h1501
  by_cases h1751 : k < 2001
  · exact chunk1751 k (by omega) h1751
  by_cases h2001 : k < 2251
  · exact chunk2001 k (by omega) h2001
  by_cases h2251 : k < 2501
  · exact chunk2251 k (by omega) h2251
  by_cases h2501 : k < 2751
  · exact chunk2501 k (by omega) h2501
  by_cases h2751 : k < 3001
  · exact chunk2751 k (by omega) h2751
  by_cases h3001 : k < 3251
  · exact chunk3001 k (by omega) h3001
  by_cases h3251 : k < 3501
  · exact chunk3251 k (by omega) h3251
  by_cases h3501 : k < 3751
  · exact chunk3501 k (by omega) h3501
  by_cases h3751 : k < 4001
  · exact chunk3751 k (by omega) h3751
  by_cases h4001 : k < 4251
  · exact chunk4001 k (by omega) h4001
  by_cases h4251 : k < 4501
  · exact chunk4251 k (by omega) h4251
  by_cases h4501 : k < 4751
  · exact chunk4501 k (by omega) h4501
  by_cases h4751 : k < 5001
  · exact chunk4751 k (by omega) h4751
  by_cases h5001 : k < 5251
  · exact chunk5001 k (by omega) h5001
  by_cases h5251 : k < 5501
  · exact chunk5251 k (by omega) h5251
  by_cases h5501 : k < 5751
  · exact chunk5501 k (by omega) h5501
  by_cases h5751 : k < 6001
  · exact chunk5751 k (by omega) h5751
  by_cases h6001 : k < 6251
  · exact chunk6001 k (by omega) h6001
  by_cases h6251 : k < 6501
  · exact chunk6251 k (by omega) h6251
  by_cases h6501 : k < 6751
  · exact chunk6501 k (by omega) h6501
  by_cases h6751 : k < 7001
  · exact chunk6751 k (by omega) h6751
  by_cases h7001 : k < 7251
  · exact chunk7001 k (by omega) h7001
  by_cases h7251 : k < 7501
  · exact chunk7251 k (by omega) h7251
  by_cases h7501 : k < 7751
  · exact chunk7501 k (by omega) h7501
  by_cases h7751 : k < 8001
  · exact chunk7751 k (by omega) h7751
  by_cases h8001 : k < 8251
  · exact chunk8001 k (by omega) h8001
  by_cases h8251 : k < 8501
  · exact chunk8251 k (by omega) h8251
  by_cases h8501 : k < 8751
  · exact chunk8501 k (by omega) h8501
  by_cases h8751 : k < 9001
  · exact chunk8751 k (by omega) h8751
  by_cases h9001 : k < 9251
  · exact chunk9001 k (by omega) h9001
  by_cases h9251 : k < 9501
  · exact chunk9251 k (by omega) h9251
  by_cases h9501 : k < 9751
  · exact chunk9501 k (by omega) h9501
  exact chunk9751 k (by omega) (by omega)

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

/- Padé approximation, extracted from the earlier A402459 development by Liuning Peng. -/
namespace TailWindow
private theorem qs_unit {z : ℤ} (hn : ¬3 ∣ z) : IsCoprime 3 z := by
  have hh : z%3=1 ∨ z%3=2 := by omega
  rcases hh with ht|ht
  · exact ⟨-(z/3),1,by linarith only [show z=3*(z/3)+1 by omega]⟩
  exact ⟨z/3+1,-1,by linarith only [show z=3*(z/3)+2 by omega]⟩

open Finset

theorem jb_vand (a b : ℚ) (k : ℕ) :
    ∑ i ∈ range (k+1), Ring.choose a i * Ring.choose b (k-i) = Ring.choose (a+b) k := by
  rw [Ring.add_choose_eq k (Commute.all a b)]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose a i * Ring.choose b j) k).symm

theorem jb_cross (x : ℚ) (i k : ℕ) :
    Ring.choose x i * Ring.choose (x-i) k =
    Ring.choose x k * Ring.choose (x-k) i := by
  have hi := Ring.choose_smul_choose x (Nat.le_add_right i k)
  have hk := Ring.choose_smul_choose x (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_left] at hi
  rw [Nat.add_sub_cancel] at hk
  rw [← hi,← hk,show (i+k).choose i=(i+k).choose k by
    simpa using (Nat.choose_symm (Nat.le_add_left k i))]

theorem jb_extract (a b : ℚ) (n k : ℕ) (hk : k≤n) :
    ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose b (n-l) * l.choose k =
      Ring.choose a k * Ring.choose (a-k+b) (n-k) := by
  let f (l : ℕ) := Ring.choose a l * Ring.choose b (n-l) * l.choose k
  have hz : ∑ l ∈ range k, f l=0 := by
    refine sum_eq_zero (fun l hl => ?_)
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hl)]
  change (∑ l ∈ range (n+1), f l) = _
  rw [show n+1=k+(n-k+1) by omega,sum_range_add,hz,zero_add,← jb_vand,mul_sum]
  apply sum_congr rfl
  intro i _
  have he := Ring.choose_smul_choose a (Nat.le_add_right k i)
  rw [nsmul_eq_mul,Nat.add_sub_cancel_left] at he
  unfold f
  rw [show n-(k+i)=n-k-i by omega, mul_right_comm, mul_comm (Ring.choose a (k+i)), he, mul_assoc]

/-- Coefficient identity over the rationals, with no power series limit. -/
theorem jb_pade (m n k : ℕ) (hk : k≤ m+n) :
    ∑ i ∈ range (k+1), Ring.choose ((n:ℚ)-1/2) i * ((m+n-i).choose n:ℚ) *
      Ring.choose (1/2:ℚ) (k-i) =
      Ring.choose ((m:ℚ)+1/2) k * ((m+n-k).choose m:ℚ) := by
  let a := (m:ℚ)+1/2
  let b := (n:ℚ)-1/2
  have he : ∀ i ∈ range (k+1),
      ((m+n-i).choose n:ℚ) =
      ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose (b-i) (n-l) := by
    intro i hi
    have h := mem_range.mp hi
    rw [jb_vand,← Ring.choose_natCast,Nat.cast_sub (by omega),Nat.cast_add]
    congr 1
    unfold a b
    ring
  calc
    _ = ∑ i ∈ range (k+1), ∑ l ∈ range (n+1),
        Ring.choose a l * Ring.choose b (n-l) *
        (Ring.choose (b-↑(n-l)) i * Ring.choose (1/2:ℚ) (k-i)) := by
      apply sum_congr rfl
      intro i hi
      rw [he i hi,mul_sum,sum_mul]
      refine sum_congr rfl (fun l _ => ?_)
      change Ring.choose b i * (_ * _) * _ = _
      rw [← mul_assoc, mul_right_comm (Ring.choose b i),jb_cross b i (n-l)]
      ring
    _ = ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose b (n-l) * l.choose k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      have h := mem_range.mp hl
      rw [← mul_sum,jb_vand,show b-↑(n-l)+(1/2:ℚ)=l by
        unfold b
        rw [Nat.cast_sub (by omega)]
        ring,Ring.choose_natCast]
    _ = _ := by
      by_cases h : k≤n
      · rw [jb_extract a b n k h,show a-k+b=↑(m+n-k) by
          unfold a b
          rw [Nat.cast_sub hk,Nat.cast_add]
          ring,Ring.choose_natCast]
        have he' := Nat.choose_symm (show m≤ m+n-k by omega)
        rw [show m+n-k-m=n-k by omega] at he'
        rw [he']
      rw [Nat.choose_eq_zero_of_lt (show m+n-k< m by omega)]
      simp only [Nat.cast_zero,mul_zero]
      refine sum_eq_zero (fun l hl => ?_)
      have := mem_range.mp hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l<k),Nat.cast_zero,mul_zero]

theorem jb_rec (x : ℚ) (i : ℕ) :
    (i+1:ℚ)*Ring.choose x (i+1)=Ring.choose x i * (x-i) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ i)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      show i.succ-i=1 by omega, Ring.choose_one_right] at h
  exact h

/-- Signed integral coefficients for (1+4X)^(n-1/2). -/
def JBZ : ℕ → ℕ → ℤ
  | 0, i => (-1)^i * (i.centralBinom:ℤ)
  | _+1, 0 => 1
  | n+1, i+1 => 4*JBZ n i+JBZ n (i+1)

theorem jb_zero (i : ℕ) : (JBZ 0 i:ℚ)=4^i * Ring.choose (-1/2:ℚ) i := by
  induction i with
  | zero => norm_num [JBZ,Nat.centralBinom,Ring.choose_zero_right]
  | succ i ih =>
    have h : (i+1:ℚ)*↑(i+1).centralBinom = 2*(2*i+1)*(i.centralBinom:ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ i
    rw [JBZ] at ih ⊢
    push_cast at ih ⊢
    apply mul_left_cancel₀ (by positivity : (i+1:ℚ)≠0)
    rw [pow_succ,pow_succ]
    linear_combination -((-1:ℚ)^i)*h - 2*(2*(i:ℚ)+1)*ih - 4*4^i*(jb_rec (-1/2:ℚ) i)

theorem jb_cast (n i : ℕ) : (JBZ n i:ℚ)=4^i * Ring.choose ((n:ℚ)-1/2) i := by
  induction n generalizing i with
  | zero => simpa only [Nat.cast_zero,zero_sub,neg_div] using jb_zero i
  | succ n ih =>
    cases i with
    | zero => simp [JBZ]
    | succ i =>
      rw [JBZ]
      push_cast
      rw [ih,ih,show (n:ℚ)+1-1/2=n-1/2+1 by ring,Ring.choose_succ_succ,pow_succ]
      ring

theorem jb_ne (n i : ℕ) : JBZ n i≠0 := by
  have h : Ring.choose ((n:ℚ)-1/2) i≠0 := by
    induction i with
    | zero => rw [Ring.choose_zero_right];norm_num
    | succ i ih =>
      intro he
      have ht := jb_rec ((n:ℚ)-1/2) i
      rw [he,mul_zero] at ht
      have hu := (mul_eq_zero.mp ht.symm).resolve_left ih
      have hv : (2:ℚ)*n=2*i+1 := by linarith
      have hw : 2*n=2*i+1 := by exact_mod_cast hv
      omega
  intro he
  have hh := jb_cast n i
  rw [he,Int.cast_zero] at hh
  exact (mul_ne_zero (by positivity) h) hh.symm

theorem jb_conv (a b k : ℕ) :
    (↑(∑ i ∈ range (k+1), JBZ a i * JBZ b (k-i)) : ℚ) =
      4^k * Ring.choose ((a:ℚ)-1/2+(b-1/2)) k := by
  rw [← jb_vand,mul_sum,Int.cast_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hh := mem_range.mp hi
  rw [Int.cast_mul,jb_cast,jb_cast,mul_mul_mul_comm,← pow_add,
    show i+(k-i)=k by omega]

theorem jb_inverse (k : ℕ) :
    ∑ i ∈ range (k+1), JBZ 1 i * JBZ 0 (k-i) = if k=0 then 1 else 0 := by
  have h := jb_conv 1 0 k
  rw [show ((1:ℕ):ℚ)-1/2+(((0:ℕ):ℚ)-1/2)=0 by norm_num] at h
  by_cases hk : k=0
  · subst k
    decide
  rw [if_neg hk]
  rw [Ring.choose_zero_pos ℚ (by omega : 0<k),mul_zero] at h
  exact_mod_cast h

theorem jb_square (k : ℕ) :
    ∑ i ∈ range (k+1), JBZ 1 i * JBZ 1 (k-i) =
      if k=0 then 1 else if k=1 then 4 else 0 := by
  have h := jb_conv 1 1 k
  rw [show ((1:ℕ):ℚ)-1/2+(((1:ℕ):ℚ)-1/2)=↑(1:ℕ) by norm_num,
    Ring.choose_natCast] at h
  split_ifs with h0 h1
  · subst k;decide
  · subst k;decide
  rw [Nat.choose_eq_zero_of_lt (by omega : 1<k),Nat.cast_zero,mul_zero] at h
  exact_mod_cast h

theorem jb_series (m n k : ℕ) (hk : k≤ m+n) :
    ∑ i ∈ range (k+1), JBZ n i * ((m+n-i).choose n:ℤ) * JBZ 1 (k-i) =
      JBZ (m+1) k * ((m+n-k).choose m:ℤ) := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_sum,Int.cast_mul,jb_cast,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
    show (m:ℚ)+1-1/2=m+1/2 by ring,mul_assoc,← jb_pade m n k hk,mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hh := mem_range.mp hi
  rw [Int.cast_mul,Int.cast_mul,jb_cast,jb_cast,Int.cast_natCast,Nat.cast_one,
    show (1:ℚ)-1/2=1/2 by norm_num]
  have hm : (4:ℚ)^i*4^(k-i)=4^k := by rw [← pow_add,show i+(k-i)=k by omega]
  rw [← hm]
  ring

open Polynomial

noncomputable def JBSeries (d a : ℕ) : ℤ[X] := ∑ i ∈ range (d+1), monomial i (JBZ a i)

noncomputable def JBPoly (m l b a : ℕ) : ℤ[X] :=
  ∑ i ∈ range (l+1), monomial i (4^(m-i)*JBZ a i*((l+b-i).choose b:ℤ))

noncomputable def JBP (m n : ℕ) := JBPoly m m n n
noncomputable def JBQ (m n : ℕ) := JBPoly m n m (m+1)

theorem jb_part {k d : ℕ} (a : ℕ) (hk : k≤d) : (JBSeries d a).coeff k=JBZ a k := by
  unfold JBSeries
  rw [finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_range,if_pos (show k<d+1 by omega)]

theorem jb_coeff (m l b a k : ℕ) : (JBPoly m l b a).coeff k=
    if k≤l then 4^(m-k)*JBZ a k*((l+b-k).choose b:ℤ) else 0 := by
  unfold JBPoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_range,Nat.lt_succ_iff]

theorem jb_degree (m l b a : ℕ) : (JBPoly m l b a).natDegree=l := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [jb_coeff,if_neg (by omega)]
  rw [jb_coeff,if_pos le_rfl,Nat.add_sub_cancel_left,Nat.choose_self,Nat.cast_one,mul_one]
  exact mul_ne_zero (by positivity) (jb_ne a l)

theorem jb_scale {m l b a k : ℕ} (hl : l≤ m) (hk : k≤l+b) :
    ((JBPoly m l b a).comp (C 4*X)).coeff k =
      4^m*JBZ a k*((l+b-k).choose b:ℤ) := by
  rw [comp_C_mul_X_coeff,jb_coeff]
  split_ifs with h
  · rw [mul_right_comm,mul_right_comm (4 ^ (m-k)),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [Nat.choose_eq_zero_of_lt (by omega : l+b-k<b),Nat.cast_zero,zero_mul,mul_zero]

theorem jb_product (p q : ℤ[X]) (k : ℕ) :
    (p*q).coeff k=∑ i ∈ range (k+1), p.coeff i*q.coeff (k-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*q.coeff j) k

theorem jb_series_inv (d : ℕ) :
    X^(d+1) ∣ JBSeries d 1 * JBSeries d 0-1 := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,sub_eq_zero,jb_product,coeff_one,← jb_inverse]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [jb_part _ (by omega),jb_part _ (by omega)]

theorem jb_series_sq (d : ℕ) :
    X^(d+1) ∣ JBSeries d 1 * JBSeries d 1-(1+C 4*X) := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,sub_eq_zero,jb_product,coeff_add,coeff_one,coeff_C_mul,coeff_X]
  convert (jb_square k) using 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [jb_part _ (by omega),jb_part _ (by omega)]
  split_ifs <;> omega

theorem jb_pade_dvd {m n d : ℕ} (hn : n≤ m) (hd : d≤ m+n) :
    X^(d+1) ∣ (JBP m n).comp (C 4*X)*JBSeries d 1-(JBQ m n).comp (C 4*X) := by
  rw [X_pow_dvd_iff]
  intro k hk
  unfold JBP JBQ
  rw [coeff_sub,sub_eq_zero,jb_product,jb_scale hn (by omega : k≤n+m),add_comm n m,
    mul_assoc,← jb_series m n k (by omega),mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [jb_scale le_rfl (by omega),jb_part _ (by omega)]
  ring

theorem jb_det_dvd {m n : ℕ} (hn : n≤ m) :
    X^(m+n+1) ∣ JBP (m+1) n*JBQ m n-JBP m n*JBQ (m+1) n := by
  have ha := jb_pade_dvd hn (le_refl (m+n))
  have hb := jb_pade_dvd (show n≤ m+1 by omega) (show m+n≤ m+1+n by omega)
  have hh := dvd_sub (dvd_mul_of_dvd_right hb ((JBP m n).comp (C 4*X)))
    (dvd_mul_of_dvd_right ha ((JBP (m+1) n).comp (C 4*X)))
  have hd : X^(m+n+1) ∣ (JBP (m+1) n*JBQ m n-JBP m n*JBQ (m+1) n).comp (C 4*X) := by
    rw [sub_comp,mul_comp,mul_comp]
    convert hh using 1
    ring
  rw [X_pow_dvd_iff] at hd ⊢
  intro k hk
  have he := hd k hk
  rw [comp_C_mul_X_coeff] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)

theorem jb_single {D : ℤ[X]} {k : ℕ} (hd : X^k ∣ D) (hu : D.natDegree≤k) :
    D=monomial k (D.coeff k) := by
  rw [X_pow_dvd_iff] at hd
  ext i
  rw [coeff_monomial]
  split_ifs with he
  · rw [he]
  rcases lt_or_gt_of_ne he with h|h
  · exact coeff_eq_zero_of_natDegree_lt (hu.trans_lt h)
  exact hd i h

theorem jb_det {m n : ℕ} (hn : n≤ m) {x : ℤ} (hx : x≠0) :
    (JBP m n).eval x * (JBQ (m+1) n).eval x ≠
      (JBP (m+1) n).eval x * (JBQ m n).eval x := by
  let a := JBP (m+1) n*JBQ m n
  let b := JBP m n*JBQ (m+1) n
  have hdeg (k : ℕ) : (JBP k n).natDegree=k := jb_degree _ _ _ _
  have hq (k : ℕ) : (JBQ k n).natDegree=n := jb_degree _ _ _ _
  have hp (k : ℕ) (hk : 0<k) : JBP k n≠0 := by
    intro h
    have := hdeg k
    rw [h,natDegree_zero] at this
    omega
  have hb0 : JBQ m n≠0 := by
    intro h
    have hh : (JBQ m n).coeff n=0 := by rw [h,coeff_zero]
    unfold JBQ at hh
    rw [jb_coeff,if_pos le_rfl,Nat.add_sub_cancel_left,Nat.choose_self,
      Nat.cast_one,mul_one] at hh
    exact (mul_ne_zero (by positivity) (jb_ne (m+1) n)) hh
  have ha : a.natDegree=m+n+1 := by
    unfold a
    rw [natDegree_mul (hp _ (by omega)) hb0,hdeg,hq]
    omega
  have hb : b.natDegree≤ m+n := by
    unfold b
    exact natDegree_mul_le.trans (by rw [hdeg,hq])
  have hu : (a-b).natDegree≤ m+n+1 := by
    apply (natDegree_sub_le a b).trans
    rw [ha]
    omega
  have hc : (a-b).coeff (m+n+1)≠0 := by
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),sub_zero,← ha]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,natDegree_zero] at ha;omega)
  have he : a-b=monomial (m+n+1) ((a-b).coeff (m+n+1)) := jb_single (jb_det_dvd hn) hu
  intro hh
  have hz : (a-b).eval x=0 := by
    unfold a b
    rw [eval_sub,eval_mul,eval_mul,hh,sub_self]
  rw [he,eval_monomial] at hz
  exact mul_ne_zero hc (pow_ne_zero _ hx) hz

theorem jb_map {M u v : ℤ} (p : ℤ[X]) (h : u≡v [ZMOD M]) :
    p.eval u≡p.eval v [ZMOD M] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add]; exact hp.add hq
  | monomial k a => rw [eval_monomial,eval_monomial]; exact (h.pow k).mul_left a

theorem jb_eval {M u : ℤ} {d : ℕ} (hd : M ∣ u^(d+1)) {p q : ℤ[X]}
    (hp : X^(d+1) ∣ p-q) : p.eval u≡q.eval u [ZMOD M] := by
  have h := Polynomial.eval_dvd (x:=u) hp
  rw [eval_pow,eval_X,eval_sub] at h
  exact (Int.modEq_iff_dvd.mpr (hd.trans h)).symm

/-- The scaled evaluation point stays divisible by 3^5. -/
theorem jb_point (v : ℕ) :
    ∃ u : ℤ, 4*u ≡ -243 [ZMOD 3^(2*v)] ∧ 3^(2*v) ∣ u^(2*v/5+1) := by
  have h4 : (3:ℤ)^(2*v)≡1 [ZMOD 4] := by
    rw [pow_mul]
    simpa using (show (3:ℤ)^2≡1 [ZMOD 4] by decide).pow v
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp h4.symm
  refine ⟨3^5*w,?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-243,?_⟩
    linear_combination 243*hw
  rw [mul_pow,← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _

theorem jb_common {M u : ℤ} {d : ℕ} (hu : 4*u≡ -243 [ZMOD M]) (hd : M ∣ u^(d+1)) :
    let f := (JBSeries d 0).eval u
    M ∣ 242*f^2+1 ∧ ∀ m n : ℕ, n≤ m → d≤ m+n →
      M ∣ (JBP m n).eval (-243)-(JBQ m n).eval (-243)*f := by
  let s := (JBSeries d 1).eval u
  let f := (JBSeries d 0).eval u
  have hi : s*f≡1 [ZMOD M] := by
    have := jb_eval hd (jb_series_inv d)
    rw [eval_mul,eval_one] at this
    exact this
  have hs : s*s≡ -242 [ZMOD M] := by
    have h := jb_eval hd (jb_series_sq d)
    rw [eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X] at h
    exact h.trans ((show (1:ℤ)≡1 [ZMOD M] from .refl _).add hu)
  constructor
  · have h := (hs.mul_right (f^2)).symm
    rw [show s*s*f^2=(s*f)^2 by ring] at h
    have he := Int.modEq_iff_dvd.mp (h.trans (hi.pow 2))
    convert he using 1
    dsimp only [f]
    ring
  intro m n hn hmn
  have hp := jb_eval hd (jb_pade_dvd hn hmn)
  rw [eval_mul,eval_comp,eval_comp,eval_mul,eval_C,eval_X] at hp
  have ha : (JBP m n).eval (-243)*s≡(JBQ m n).eval (-243) [ZMOD M] :=
    ((jb_map _ hu.symm).mul_right s).trans (hp.trans (jb_map _ hu))
  have hh := ha.mul_right f
  rw [mul_assoc] at hh
  have ha' := hh.symm.trans (hi.mul_left _)
  rw [mul_one] at ha'
  exact Int.modEq_iff_dvd.mp ha'

theorem jh_head {i n : ℕ} (hi : i≤n) :
    |Ring.choose ((n:ℚ)-1/2) i| ≤ (n.choose i:ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (i+1:ℚ)≤n := by exact_mod_cast hi
    have h1 : 0<(i+1:ℚ) := by positivity
    have h2 : 0≤(n:ℚ)-1/2-i := by linarith
    apply le_of_mul_le_mul_left _ h1
    rw [← abs_of_pos h1,← abs_mul,jb_rec,abs_mul,abs_of_nonneg h2,abs_of_pos h1]
    have ht : (n.choose (i+1):ℚ)*(i+1)=n.choose i*((n:ℚ)-i) := by
      have he := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq n i)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
      push_cast at he
      exact he
    rw [mul_comm (i+1:ℚ),ht]
    exact mul_le_mul (ih (by omega)) (by linarith) h2 (by positivity)

theorem jh_central (k : ℕ) : |Ring.choose (-1/2:ℚ) k| ≤ 1 := by
  have hz := congrArg abs (jb_zero k)
  rw [JBZ,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : 0≤(k.centralBinom:ℚ)),
    abs_mul,abs_of_pos (by positivity : (0:ℚ)<4^k)] at hz
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<4^k)
  rw [← hz,mul_one]
  exact_mod_cast Nat.centralBinom_le_four_pow k

theorem jh_tail {i n : ℕ} (hi : n≤ i) :
    (i.choose n:ℚ)*|Ring.choose ((n:ℚ)-1/2) i| ≤ 1 := by
  have he := Ring.choose_smul_choose ((n:ℚ)-1/2) hi
  rw [nsmul_eq_mul,show (n:ℚ)-1/2-n= -1/2 by ring] at he
  have ht := jh_head (le_refl n)
  rw [Nat.choose_self,Nat.cast_one] at ht
  rw [← abs_of_nonneg (by positivity : 0≤(i.choose n:ℚ)),← abs_mul,he,abs_mul]
  exact mul_le_one₀ ht (abs_nonneg _) (jh_central _)

theorem jh_term {x y : ℚ} (hx : 0≤x) (hy : 0≤y) {n i : ℕ} (hi : i≤n) :
    x^i * y^(n-i) * n.choose i ≤ (x+y)^n := by
  rw [add_pow]
  exact single_le_sum (f:=fun k => x^k*y^(n-k)*(n.choose k:ℚ))
    (fun k _ => by positivity) (mem_range.mpr (by omega))

theorem jh_binom_small {i n : ℕ} (hi : n≤ i) (hi2 : i≤2*n) :
    (2:ℚ)^(i-n)≤ i.choose n := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have he : (i.choose n:ℚ)*(i+1)=( (i+1).choose n:ℚ)*(i+1-n) := by
      have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq i n)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
      push_cast at hh
      exact hh
    rw [show i+1-n=i-n+1 by omega,pow_succ]
    have h1 : (i:ℚ)+1≤2*n := by exact_mod_cast hi2
    have h2 : (n:ℚ)≤ i := by exact_mod_cast hi
    have h3 : 0<(i:ℚ)+1-n := by linarith
    apply le_of_mul_le_mul_right _ h3
    rw [← he,mul_assoc]
    exact mul_le_mul (ih (by omega)) (by linarith) (by positivity) (by positivity)

theorem jh_binom_large {m i n : ℕ} (hi : 2*n≤ i) (hm : i≤ m) :
    (m.choose n:ℚ)≤2^(m-i)*i.choose n := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq m n)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
    push_cast at hh
    have ht : (2:ℚ)*n≤ m := by exact_mod_cast (hi.trans hm)
    have hp : 0<(m:ℚ)+1-n := by linarith
    rw [show m+1-i=m-i+1 by omega,pow_succ,mul_right_comm _ 2]
    apply le_of_mul_le_mul_right _ hp
    rw [← hh,mul_assoc _ 2]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

def JHS (b L : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range (L+1), ((b+k).choose b:ℚ)*x^k

theorem jh_succ (b L : ℕ) (x : ℚ) :
    JHS (b+1) (L+1) x=JHS b (L+1) x+x*JHS (b+1) L x := by
  unfold JHS
  rw [sum_range_succ',sum_range_succ' (fun k => ((b+k).choose b:ℚ)*x^k),mul_sum]
  simp only [add_zero,Nat.choose_self,Nat.cast_one,pow_zero,mul_one]
  rw [add_right_comm _ 1,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Nat.add_assoc (b+1) k 1,Nat.choose_succ_succ',Nat.cast_add,
      show b+1+k=b+(k+1) by omega,pow_succ]
  ring

theorem jh_series (b L : ℕ) {x : ℚ} (hx : 0≤x) (hu : x<1) :
    JHS b L x ≤ (1/(1-x))^(b+1) := by
  have hr : (0:ℚ)<1-x := by linarith
  have hq : 1≤(1:ℚ)/(1-x) := (one_le_div hr).mpr (by linarith)
  have hrec (b : ℕ) :
      (1/(1-x))^b+x*(1/(1-x))^(b+1)=(1/(1-x))^(b+1) := by
    rw [pow_succ]
    field_simp
    ring
  induction b generalizing L with
  | zero =>
    induction L with
    | zero => simpa [JHS] using hq
    | succ L ih =>
      have he : JHS 0 (L+1) x=1+x*JHS 0 L x := by
        unfold JHS
        rw [sum_range_succ',mul_sum]
        simp only [Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,
          pow_succ',add_comm]
      rw [he]
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hx)).trans
      exact le_of_eq (by simpa using hrec 0)
  | succ b ih =>
    induction L with
    | zero =>
      have hl := one_le_pow₀ hq (n:=b+1+1)
      simpa [JHS] using hl
    | succ L ihL =>
      rw [jh_succ]
      exact (add_le_add (ih (L+1)) (mul_le_mul_of_nonneg_left ihL hx)).trans_eq (hrec (b+1))

theorem jh_eval (m l b a : ℕ) (hl : l≤ m) {R S d : ℚ} (hr : 0≤R)
    (hs : 0≤S) (hd : 0≤d) (hd' : d<243)
    (hc : ∀ i≤l, R*|Ring.choose ((a:ℚ)-1/2) i|≤S*d^(l-i)) :
    R*|(((JBPoly m l b a).eval (-243):ℤ):ℚ)| ≤
      4^m*243^l*S*(1/(1-d/243))^(b+1) := by
  unfold JBPoly
  rw [eval_finsetSum,Int.cast_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans
  have ht := jh_series b l (x:=d/243) (by positivity) (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold JHS
  rw [← sum_range_reflect _ (l+1),mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have hkl : k≤l := Nat.le_of_lt_succ (mem_range.mp hk)
  let i := l-k
  have hi : i≤l := by unfold i;omega
  rw [Nat.add_sub_cancel,eval_monomial]
  change R * |(((4^(m-i)*JBZ a i*((l+b-i).choose b:ℤ)) * (-243)^i:ℤ):ℚ)| ≤ _
  rw [show l+b-i=b+k by unfold i;omega]
  push_cast
  rw [jb_cast,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_pos (show (0:ℚ)<4^(m-i) by positivity),abs_of_pos (show (0:ℚ)<4^i by positivity),
    abs_of_nonneg (show (0:ℚ)≤(b+k).choose b by positivity),abs_pow,abs_neg,
    abs_of_pos (by norm_num : (0:ℚ)<243)]
  let K := ((b+k).choose b:ℚ)
  calc
    _ = (R*|Ring.choose ((a:ℚ)-1/2) i|) * (4^m*K*243^i) := by
      rw [show (4:ℚ)^m=4^(m-i)*4^i by rw [← pow_add,Nat.sub_add_cancel (hi.trans hl)]]
      unfold K
      ring
    _ ≤ (S*d^(l-i))*(4^m*K*243^i) :=
      mul_le_mul_of_nonneg_right (hc i hi) (by unfold K;positivity)
    _ = _ := by
      rw [show l-i=k by unfold i;omega,div_pow,show (243:ℚ)^l=243^i*243^k by
        rw [← pow_add,show i+k=l by unfold i;omega]]
      unfold K
      field_simp

/-- A central coefficient estimate shared by the two factors in the tail. -/
theorem ixa_central (f : ℕ → ℚ) (h0 : f 0=1)
    (hs : ∀ i : ℕ, ((i:ℚ)+1)^2 * f (i+1)^2 = (i+1/2:ℚ)^2 * f i^2)
    (n : ℕ) : (3*(n:ℚ)+1) * f n^2 ≤ 1 := by
  induction n with
  | zero => norm_num [h0]
  | succ i ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show (0:ℚ)< (i+1:ℚ)^2 by positivity)
    rw [mul_left_comm,hs, mul_one]
    calc
      _ ≤ ((i:ℚ)+1)^2 * ((3*(i:ℚ)+1) * f i^2) := by
        nlinarith only [show (0:ℚ)≤ (i:ℚ)*f i^2 by positivity]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ih

theorem ixa_tail {i n : ℕ} (hi : 2*n≤ i) :
    3*(n:ℚ)*i.choose n*|Ring.choose ((n:ℚ)-1/2) i| ≤ 1 := by
  have hh := ixa_central (fun j => Ring.choose ((j:ℚ)-1/2) j) (by simp) (by
    intro j
    have e := jb_rec ((j:ℚ)-1/2) j
    have h : ((j:ℚ)+1) * Ring.choose (((j+1:ℕ):ℚ)-1/2) (j+1) =
        ((j:ℚ)+1/2) * Ring.choose ((j:ℚ)-1/2) j := by
      rw [Nat.cast_add,Nat.cast_one,show (j:ℚ)+1-1/2=j-1/2+1 by ring,
        Ring.choose_succ_succ]
      linear_combination e
    rw [← mul_pow,← mul_pow,h]) n
  have ht := ixa_central (fun j => Ring.choose (-1/2:ℚ) j) (by simp) (by
    intro j
    rw [← mul_pow,jb_rec,mul_pow,show (-1/2-(j:ℚ))^2=((j:ℚ)+1/2)^2 by ring,mul_comm]) (i-n)
  have he := Ring.choose_smul_choose ((n:ℚ)-1/2) (show n≤ i by omega)
  rw [nsmul_eq_mul,show (n:ℚ)-1/2-n= -1/2 by ring] at he
  rw [mul_assoc,← abs_of_nonneg (by positivity : 0≤ (i.choose n:ℚ)),← abs_mul,he,abs_mul]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
  rw [mul_pow,mul_pow (|Ring.choose ((n:ℚ)-1/2) n|),sq_abs,sq_abs,pow_two (3*(n:ℚ)),mul_mul_mul_comm,one_pow]
  refine mul_le_one₀ ?_ (by positivity) ?_
  · apply le_trans _ hh
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  apply le_trans _ ht
  have h : (n:ℚ)≤ ((i-n:ℕ):ℚ) := by exact_mod_cast (show n≤ i-n by omega)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem ixa_small {m n : ℕ} (hn : 6≤ n) (hm : 5*n≤ m) :
    3*(n:ℚ)*m.choose n*(9/2)^n ≤ 3^m := by
  have hd : 3*(n:ℚ)≤ (27/16:ℚ)^n := by
    clear hm
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      rw [pow_succ]
      have ht : (6:ℚ)≤ n := by exact_mod_cast hn
      linarith
  have hk := jh_term (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)≤1)
    (show n≤ m by omega)
  rw [one_pow,one_pow,one_mul,one_mul,show (1:ℚ)+1=2 by norm_num] at hk
  calc
    _ ≤ (27/16:ℚ)^n*2^m*(9/2)^n := by gcongr
    _ = (3/2:ℚ)^(5*n)*2^m := by
      rw [mul_right_comm,← mul_pow,show (27/16:ℚ)*(9/2)=(3/2)^5 by norm_num,pow_mul]
    _ ≤ (3/2:ℚ)^m*2^m := by gcongr; norm_num
    _ = _ := by rw [← mul_pow,show (3/2:ℚ)*2=3 by norm_num]

theorem ixa_p_coeff {m n i : ℕ} (hn : 6≤ n) (hm : 5*n≤ m) (hi : i≤ m) :
    3*(n:ℚ)*m.choose n*|Ring.choose ((n:ℚ)-1/2) i| ≤ 3^(m-i) := by
  by_cases hh : 2*n≤ i
  · have he := ixa_tail hh
    have hk := jh_binom_large hh hi
    calc
      _ ≤ 3*(n:ℚ)*(3^(m-i)*i.choose n)*|Ring.choose ((n:ℚ)-1/2) i| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hk.trans
        gcongr
        norm_num
      _ = 3^(m-i)*(3*(n:ℚ)*i.choose n*|Ring.choose ((n:ℚ)-1/2) i|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<3^i by positivity)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi]
  apply le_trans _ (ixa_small hn hm)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hs : i≤ n
  · have he := jh_term (by norm_num : (0:ℚ)≤3) (by norm_num : (0:ℚ)≤1) hs
    rw [one_pow,mul_one,show (3:ℚ)+1=4 by norm_num,mul_comm] at he
    apply ((mul_le_mul_of_nonneg_right (jh_head hs) (by positivity)).trans he).trans
    gcongr
    norm_num
  have ht := jh_tail (show n≤ i by omega)
  have h2 := jh_binom_small (show n≤ i by omega) (show i≤2*n by omega)
  calc
    _ = (2^(i-n)*|Ring.choose ((n:ℚ)-1/2) i|)*(3^n*(3/2)^(i-n)) := by
      rw [div_pow,show (3:ℚ)^i=3^n*3^(i-n) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      field_simp
    _ ≤ 1*(3^n*(3/2:ℚ)^n) := by
      refine mul_le_mul ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans ht)
        ?_ (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by rw [one_mul,← mul_pow];norm_num

def IXWeight (m i : ℕ) : ℚ := 4^i*19^(m-i)*m.choose i

def IXW (m n : ℕ) : ℚ := (23/19:ℚ)^m*(19/4:ℚ)^n

theorem ixa_step {m i : ℕ} (hi : i< m) :
    IXWeight m (i+1)*(19*(i+1:ℚ))=IXWeight m i*(4*(m-i:ℚ)) := by
  have he := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq m i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
  push_cast at he
  unfold IXWeight
  rw [show m-i=m-(i+1)+1 by omega,pow_succ,pow_succ]
  linear_combination 4*4^i*19^(m-(i+1)+1)*he

theorem ixa_increase {m n i : ℕ} (h : 23*n≤4*m+4) (hi : i≤ n) :
    IXWeight m i≤ IXWeight m n := by
  induction n,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply (ih (by omega)).trans
    have he := ixa_step (show n< m by omega)
    have hz : (23:ℚ)*(n+1)≤4*m+4 := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<19*(n+1:ℚ))
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold IXWeight;positivity)

theorem ixa_decrease {m n i : ℕ} (h : 4*m≤23*n+19) (hi : n≤ i) (him : i≤ m) :
    IXWeight m i≤ IXWeight m n := by
  induction i,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    have he := ixa_step (show i< m by omega)
    have hz : (4:ℚ)*m≤23*i+19 := by exact_mod_cast (show 4*m≤23*i+19 by omega)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<19*(i+1:ℚ))
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold IXWeight;positivity)

theorem ixa_neighbors {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    IXWeight m (n-1)≤2*IXWeight m n ∧
    3/4*IXWeight m n ≤ IXWeight m (n-1) ∧
    3/4*IXWeight m n ≤ IXWeight m (n+1) := by
  have hm : (23:ℚ)*n≤4*m+13 := by exact_mod_cast h
  have hm' : (4:ℚ)*m≤23*n+17 := by exact_mod_cast hd
  have hn' : (50:ℚ)≤ n := by exact_mod_cast hn
  have he := ixa_step (show n-1< m by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤ n),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at he
  have hp : 0≤ IXWeight m n := by unfold IXWeight;positivity
  have ht : 0< (4:ℚ)*(m-(n-1:ℚ)) := by linarith
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ht
    rw [← he,mul_comm (2:ℚ) (IXWeight _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  · apply le_of_mul_le_mul_right _ ht
    rw [← he,mul_comm (3/4:ℚ) (IXWeight _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<19*((n:ℚ)+1) by positivity)
  rw [ixa_step (by omega : n< m),mul_comm (3/4:ℚ) (IXWeight _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

theorem ixa_mode {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    5/2*(m.choose n:ℚ) ≤ IXW m n ∧ IXW m n ≤ 2*(m+1:ℚ)*m.choose n := by
  obtain ⟨h0,h1,h2⟩ := ixa_neighbors hn h hd
  have ht : ∀ i ∈ range (m+1), IXWeight m i≤2*IXWeight m n := by
    intro i hi
    have hp : 0≤ IXWeight m n := by unfold IXWeight;positivity
    have hh := mem_range.mp hi
    by_cases hil : n≤ i
    · exact (ixa_decrease (by omega : 4*m≤23*n+19) hil (by omega)).trans (by linarith)
    exact (ixa_increase (by omega : 23*(n-1)≤4*m+4) (by omega : i≤ n-1)).trans h0
  have eq : ∑ i ∈ range (m+1), IXWeight m i = (23:ℚ)^m := by
    unfold IXWeight
    rw [← add_pow];norm_num
  have hl : 5/2*IXWeight m n ≤ (23:ℚ)^m := by
    let S : Finset ℕ := {n-1,n,n+1}
    have hs : S ⊆ range (m+1) := by
      intro i hi
      simp only [S,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    rw [← eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=IXWeight m) hs
      (fun i _ _ => by unfold IXWeight;positivity))
    have hne : n-1 ∉ ({n,n+1}:Finset ℕ) := by simp;omega
    have hne' : n ∉ ({n+1}:Finset ℕ) := by simp
    unfold S
    rw [sum_insert hne,sum_insert hne',sum_singleton]
    linarith
  have hu : (23:ℚ)^m≤2*((m:ℚ)+1)*IXWeight m n := by
    have hs := Finset.sum_le_sum ht
    rw [eq,sum_const,card_range,nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  have he : IXW m n * (4^n*19^(m-n)) = 23^m := by
    unfold IXW
    rw [div_pow,div_pow]
    field_simp
    rw [← pow_add,show n+(m-n)=m by omega]
  have hp : (0:ℚ)<4^n*19^(m-n) := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [he,mul_assoc,mul_comm (m.choose n:ℚ)]
    exact hl
  apply le_of_mul_le_mul_right _ hp
  rw [he,mul_assoc,mul_comm (m.choose n:ℚ)]
  exact hu

theorem ixa_q_coeff {m n i : ℕ} (h : 11*n≤2*m) (hi : i≤ n) :
    |Ring.choose ((m:ℚ)+1/2) i| ≤ 11/9*(m.choose n:ℚ) := by
  have ht := jh_head (show i≤ m+1 by omega)
  rw [Nat.cast_add,Nat.cast_one,show (m:ℚ)+1-1/2=m+1/2 by ring] at ht
  apply ht.trans
  have hm : (m+1).choose i≤ (m+1).choose n := by
    induction n,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ n hi ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq m n)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
  push_cast at hh
  apply (Nat.cast_le.mpr hm).trans
  have hl : (11:ℚ)*n≤2*m := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℚ)< m+1-n by linarith)
  rw [← hh,mul_comm (11/9:ℚ) (m.choose n:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def IXA : ℚ := 972*19/23
def IXB : ℚ := 243*4/(240*19)
def IXC : ℚ := 4*243*23/(242*19)
def IXD : ℚ := 243*19/4

theorem ixa_p {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    11*|(((JBP m n).eval (-243):ℤ):ℚ)| ≤ 45*(IXA^m*IXB^n) := by
  have hk : 0< (m.choose n:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n≤ m)
  have hw : 0< IXW m n := by unfold IXW;positivity
  have hn' : 0< (n:ℚ) := by exact_mod_cast (show 0< n by omega)
  have hm : (m:ℚ)+1≤6*n := by exact_mod_cast (show m+1≤6*n by omega)
  have hc := jh_eval m m n n le_rfl (by positivity : 0≤3*(n:ℚ)*m.choose n)
    (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)≤3) (by norm_num)
    (fun i hi => by simpa using ixa_p_coeff (by omega : 6≤ n) (by omega) hi)
  have ha := (ixa_mode hn h hd).2
  let p : ℚ := |(((JBP m n).eval (-243):ℤ):ℚ)|
  have hp : 0≤ p := abs_nonneg _
  change 11*p ≤ _
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ (2*(6*n:ℚ)*m.choose n)*(11*p) :=
      mul_le_mul_of_nonneg_right (ha.trans (by gcongr)) (by positivity)
    _ = 44*(3*(n:ℚ)*m.choose n*p) := by ring
    _ ≤ 44*(4^m*243^m*1*(1/(1-3/243))^(n+1)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = IXW m n*(44*243/240*(IXA^m*IXB^n)) := by
      unfold IXW
      rw [pow_succ,show (1/(1-3/243):ℚ)=243/240 by norm_num,
        show IXA=(4*243)/(23/19:ℚ) by unfold IXA;norm_num,
        show IXB=(243/240)/(19/4) by unfold IXB;norm_num,
        div_pow (4*243:ℚ),div_pow (243/240:ℚ),mul_pow]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold IXA IXB;positivity)

theorem ixa_q {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    2*|(((JBQ m n).eval (-243):ℤ):ℚ)| < IXC^m*IXD^n := by
  have hc := jh_eval m n m (m+1) (by omega) (by norm_num : (0:ℚ)≤1)
    (by positivity : (0:ℚ)≤11/9*(m.choose n:ℚ)) (by norm_num : (0:ℚ)≤1) (by norm_num)
    (fun i hi => by
      rw [one_mul,one_pow,mul_one,Nat.cast_add,Nat.cast_one,
        show (m:ℚ)+1-1/2=m+1/2 by ring]
      exact ixa_q_coeff (by omega) hi)
  rw [one_mul] at hc
  have ha := (ixa_mode hn h hd).1
  have hk : 11/9*(m.choose n:ℚ)≤22/45*IXW m n := by linarith
  calc
    _ ≤ 2*(4^m*243^n*(11/9*(m.choose n:ℚ))*(1/(1-1/243))^(m+1)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 2*(4^m*243^n*(22/45*IXW m n)*(1/(1-1/243))^(m+1)) := by gcongr
    _ = (44/45*243/242:ℚ)*(IXC^m*IXD^n) := by
      unfold IXW
      rw [pow_succ,show (1/(1-1/243):ℚ)=243/242 by norm_num,
        show IXC=4*(23/19)*(243/242) by unfold IXC;norm_num,
        show IXD=243*(19/4) by unfold IXD;norm_num,mul_pow,mul_pow,mul_pow]
      ring
    _ < _ := mul_lt_of_lt_one_left (by unfold IXC IXD;positivity) (by norm_num)

theorem ixa_split {A B : ℚ} (hb : 0< B) (ha : B≤ A)
    {a b m n T e : ℕ} (ht : m+n=T) (he : b*m≤ a*n+e) :
    (A^m*B^n)^(a+b) ≤ (A^a*B^b)^T*(A/B)^e := by
  have hp : 0< A := hb.trans_le ha
  have hr : 1≤ A/B := (one_le_div hb).mpr ha
  subst T
  apply le_of_mul_le_mul_right _ (show (0:ℚ)< (A/B)^(a*n) by positivity)
  rw [mul_assoc,← pow_add,add_comm e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr he) (by positivity))
  apply le_of_eq
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (by positivity) (by positivity),mul_pow,mul_pow,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ = A^(m*(a+b)+a*n)*B^(n*(a+b)+b*m) := by rw [pow_add,pow_add];ring
    _ = A^(a*(m+n)+b*m)*B^(b*(m+n)+a*n) := by congr 2 <;> ring
    _ = _ := by rw [pow_add,pow_add];ring

theorem ixa_p_base {m n T : ℕ} (ht : m+n≤ T) (he : 4*T≤27*n+17) :
    (IXA^m*IXB^n)^270 < 3^(1344*T+1275) := by
  have hA : 1≤ IXA := by norm_num [IXA]
  have hB : 0< IXB := by norm_num [IXB]
  have hP : 0< IXA := by linarith
  have h0 := ixa_split (a:=23) (b:=4) (A:=IXA) hB (by norm_num [IXA,IXB])
    (show (T-n)+n=T by omega) (by omega : 4*(T-n)≤23*n+17)
  have h1 : (IXA^m*IXB^n)^27 ≤ (IXA^23*IXB^4)^T*(IXA/IXB)^17 := by
    apply le_trans _ h0
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) (by positivity)) 27
  rw [show 270=27*10 by decide,pow_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h1 10)
  have h2 : (IXA^23*IXB^4)^5≤3^672 := by
    rw [show 672=168*4 by decide,pow_mul 3]
    norm_num [IXA,IXB]
  have h3 : (IXA/IXB)^2<3^15 := by norm_num [IXA,IXB]
  calc
    _ = ((IXA^23*IXB^4)^5)^(2*T)*((IXA/IXB)^2)^85 := by
      rw [mul_pow,← pow_mul,← pow_mul (IXA/IXB),← pow_mul,← pow_mul,
        show T*10=5*(2*T) by omega]
    _ < ((3:ℚ)^672)^(2*T)*(3^15)^85 := by
      apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      · exact pow_le_pow_left₀ (by positivity) h2 _
      · exact pow_lt_pow_left₀ h3 (by positivity) (by decide)
      · positivity
      · positivity
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,show 672*(2*T)+15*85=1344*T+1275 by omega]

theorem ixa_q_base {m n T : ℕ} (ht : m+n≤ T) (he : 27*n≤4*T+9) :
    (IXC^m*IXD^n)^135 ≤ 3^(294*T+225) := by
  have hC : 1≤ IXC := by norm_num [IXC]
  have hD : 0< IXD := by norm_num [IXD]
  have hP : 0< IXC := by linarith
  have h0 := ixa_split (a:=4) (b:=23) (A:=IXD) hP (by norm_num [IXC,IXD])
    (show n+(T-n)=T by omega) (by omega : 23*n≤4*(T-n)+9)
  have h1 : (IXC^m*IXD^n)^27 ≤ (IXD^4*IXC^23)^T*(IXD/IXC)^9 := by
    rw [mul_comm (IXC^m)]
    apply le_trans _ h0
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by omega)) (by positivity)) 27
  rw [show 135=27*5 by decide,pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) h1 5)
  have h2 : (IXD^4*IXC^23)^5≤3^294 := by
    rw [show 294=147*2 by decide,pow_mul 3]
    norm_num [IXC,IXD]
  have h3 : IXD/IXC≤3^5 := by norm_num [IXC,IXD]
  calc
    _ = ((IXD^4*IXC^23)^5)^T*(IXD/IXC)^45 := by
      rw [mul_pow,← pow_mul,← pow_mul (IXD/IXC),← pow_mul,mul_comm T 5]
    _ ≤ ((3:ℚ)^294)^T*(3^5)^45 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _) (pow_le_pow_left₀ (by positivity) h3 _)
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]

/-- Clearing the two heights only requires integral exponents. -/
theorem ixa_p_height {m n T : ℕ} (ht : m+n≤ T) (he : 4*T≤27*n+17) (hT : 397≤ T)
    {p c : ℚ} (hp : 11*|p|≤45*(IXA^m*IXB^n)) (hc : |c|^45≤3^(T-397)) :
    2*(11*|p|)*|c|<3^(5*T) := by
  have h1 : 90^270≤ (3:ℚ)^1107 := by
    rw [show 270=10*27 by decide, show 1107=41*27 by decide,pow_mul,pow_mul 3]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : 2*(11*|p|)*|c|≤90*(IXA^m*IXB^n)*|c| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [hp]
  apply lt_of_le_of_lt h2
  by_contra! hn
  have ha := pow_le_pow_left₀ (by positivity) hn 270
  rw [mul_pow,mul_pow,← pow_mul 3,show |c|^270=(|c|^45)^6 by rw [← pow_mul]] at ha
  have hb := pow_le_pow_left₀ (by positivity) hc 6
  have hd : 0< IXA^m*IXB^n := by unfold IXA IXB;positivity
  have hz := ixa_p_base ht he
  have hf : 90^270*(IXA^m*IXB^n)^270*(|c|^45)^6< (3:ℚ)^(5*T*270) := by
    calc
      _ ≤ 90^270*(IXA^m*IXB^n)^270*((3^(T-397))^6) := by
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ < 3^1107*3^(1344*T+1275)*((3^(T-397))^6) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hz (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_mul 3,← pow_add,← pow_add,
          show 1107+(1344*T+1275)+(T-397)*6=5*T*270 by omega]
  exact (not_le.mpr hf) ha

theorem ixa_q_height {m n T : ℕ} (ht : m+n≤ T) (he : 27*n≤4*T+9) (hT : 397≤ T)
    {b z : ℚ} (hb : 2*|b|< IXC^m*IXD^n) (hz : |z|^45≤3^(127*T-75)) :
    2*|b| * |z|<3^(5*T) := by
  have hu := (pow_lt_pow_left₀ hb (by positivity) (by decide : 135≠0)).trans_le
    (ixa_q_base ht he)
  have hv := pow_le_pow_left₀ (by positivity) hz 3
  rw [← pow_mul,← pow_mul 3] at hv
  by_contra! hn
  have ha := pow_le_pow_left₀ (by positivity) hn 135
  rw [mul_pow,← pow_mul 3] at ha
  have hf : (2*|b|)^135*|z|^(45*3)< (3:ℚ)^(5*T*135) := by
    calc
      _ ≤ (2*|b|)^135*3^((127*T-75)*3) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ < 3^(294*T+225)*3^((127*T-75)*3) := mul_lt_mul_of_pos_right hu (by positivity)
      _ = _ := by rw [← pow_add,show 294*T+225+(127*T-75)*3=5*T*135 by omega]
  exact (not_le.mpr hf) ha

theorem ixa_point {T : ℕ} (hT : 1≤ T) :
    ∃ u : ℤ, 4*u ≡ -243 [ZMOD 3^(5*T)] ∧ 3^(5*T) ∣ u^(T-1+1) := by
  obtain ⟨a,b,h⟩ := (show IsCoprime ((3:ℤ)^(5*T)) 4 from
    (qs_unit (z:=4) (by decide)).pow_left)
  refine ⟨3^5*(-b),?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-243*a,?_⟩
    linear_combination 243*h
  rw [Nat.sub_add_cancel hT,mul_pow,← pow_mul]
  exact dvd_mul_right _ _

theorem ixa_sign {v : ℕ} {y c f : ℤ} (hv : 0<v) (hc : ¬3 ∣ c)
    (hy : (3:ℤ)^(v) ∣ 2*y^2+c^2) (hf : (3:ℤ)^(v) ∣ 242*f^2+1) :
    ∃ z : ℤ, |z|=|y| ∧ (3:ℤ)^(v) ∣ z-11*c*f := by
  have hd := dvd_sub hy (dvd_mul_of_dvd_left hf (c^2))
  rw [show 2*y^2+c^2-(242*f^2+1)*c^2=2*((y+11*c*f)*(y-11*c*f)) by ring] at hd
  have hp := ((qs_unit (z:=2) (by decide)).pow_left).dvd_of_dvd_mul_left hd
  by_cases h : 3 ∣ y+11*c*f
  · have hu : ¬3 ∣ y-11*c*f := by
      intro ht
      have hh : 3 ∣ y := by omega
      have h0 : (3:ℤ) ∣ 2*y^2+c^2 := dvd_trans (dvd_pow_self 3 (by omega : v≠0)) hy
      have h1 := dvd_mul_of_dvd_right (dvd_pow hh (by decide : 2≠0)) 2
      have h2 : 3 ∣ c*c := by rw [← sq]; omega
      exact hc ((qs_unit hc).dvd_of_dvd_mul_left h2)
    refine ⟨-y,abs_neg y,?_⟩
    rw [show -y-11*c*f= -(y+11*c*f) by ring,dvd_neg]
    exact ((qs_unit hu).pow_left).dvd_of_dvd_mul_right hp
  exact ⟨y,rfl,((qs_unit h).pow_left).dvd_of_dvd_mul_left hp⟩

theorem ixa_zero {T m n : ℕ} {f p b z c : ℤ} (hT : 397≤ T) (ht : m+n≤ T)
    (he : 4*T≤27*n+17) (he' : 27*n≤4*T+9) (hd : (3:ℤ)^(5*T) ∣ p-b*f)
    (hp : 11*|(p:ℚ)|≤45*(IXA^m*IXB^n)) (hb : 2*|(b:ℚ)|< IXC^m*IXD^n)
    (hz : (3:ℤ)^(5*T) ∣ z-11*c*f) (hs : |z|^45≤3^(127*T-75)) (hc : |c|^45≤3^(T-397)) :
    b*z=11*c*p := by
  have ha : |(z:ℚ)|^45≤3^(127*T-75) := by exact_mod_cast hs
  have hu : |(c:ℚ)|^45≤3^(T-397) := by exact_mod_cast hc
  have hl := ixa_p_height ht he hT hp hu
  have hq := ixa_q_height ht he' hT hb ha
  have hL : (2:ℤ)*(11*|p|)*|c|<3^(5*T) := by exact_mod_cast hl
  have hQ : (2:ℤ)*|b| * |z|<3^(5*T) := by exact_mod_cast hq
  have he : (3:ℤ)^(5*T) ∣ b*z-11*c*p := by
    rw [show b*z-11*c*p=b*(z-11*c*f)-11*c*(p-b*f) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hd _)
  have hlt : |b*z-11*c*p|< (3:ℤ)^(5*T) := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<11 by decide)]
    linarith only [hQ,hL]
  by_contra hn
  have hab : (3:ℤ)^(5*T) ∣ |b*z-11*c*p| := by
    rcases abs_choice (b*z-11*c*p) with h|h
    · rw [h];exact he
    rw [h,dvd_neg];exact he
  exact (not_le.mpr hlt) (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) hab)

/-- Power bound with a variable second summand, including odd precision. -/
theorem ixa_norm {T : ℕ} (hT : 397≤ T) {y c : ℤ} (hc : ¬3 ∣ c)
    (hcs : |c|^45≤3^(T-397)) (hy : (3:ℤ)^(5*T) ∣ 2*y^2+c^2) :
    3^(127*T-75)< |y|^45 := by
  obtain ⟨u,hu,hd⟩ := ixa_point (show 1≤ T by omega)
  obtain ⟨hf,hh⟩ := jb_common hu hd
  let n := (4*T+9)/27
  let m := T-n-1
  obtain ⟨z,hz,hv⟩ := ixa_sign (by omega : 0<5*T) hc hy hf
  rw [← hz]
  by_contra! hs
  have hr (i : ℕ) (hi : i≤1) :
      (JBQ (m+i) n).eval (-243)*z=11*c*(JBP (m+i) n).eval (-243) := by
    have ht : m+i+n≤ T := by unfold m n;omega
    have he : 4*T≤27*n+17 := by unfold n;omega
    have he' : 27*n≤4*T+9 := by unfold n;omega
    have hn : 50≤ n := by unfold n;omega
    have h1 : 23*n≤4*(m+i)+13 := by unfold m;omega
    have h2 : 4*(m+i)≤23*n+17 := by unfold m;omega
    have h3 : n≤ m+i := by omega
    have h4 : T-1≤ m+i+n := by unfold m;omega
    exact ixa_zero hT ht he he' (hh _ _ h3 h4) (ixa_p hn h1 h2) (ixa_q hn h1 h2) hv hs hcs
  have ha := hr 0 (by decide)
  have hb := hr 1 (by decide)
  rw [Nat.add_zero] at ha
  apply jb_det (by unfold m n;omega : n≤ m) (by decide : (-243:ℤ)≠0)
  have huc : c≠0 := by intro h;apply hc;rw [h];exact dvd_zero _
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (11:ℤ)≠0) huc)
  rw [← mul_assoc,← mul_assoc,← ha,← hb]
  ring

end TailWindow

namespace TailWindow

/-- Keep the floor before converting the height to a length. -/
theorem precision {L v y : ℕ}
    (hy : y^2 < 3^L) (hv : 3^(2*v) ∣ 2*y^2+1) (ht : 397 ≤ 2*v/5) :
    254*(2*v/5)<45*L+150 := by
  let t := 2*v/5
  have hh : 3^(5*t) ∣ 2*y^2+1 := (pow_dvd_pow 3 (show 5*t≤2*v by dsimp [t];omega)).trans hv
  have hc : |(1:ℤ)|^45 ≤ 3^(t-397) := by
    rw [abs_one,one_pow]
    exact one_le_pow₀ (by decide)
  have hh' : (3:ℤ)^(5*t) ∣ 2*(y:ℤ)^2+1^2 := by
    rw [one_pow]
    exact_mod_cast hh
  have he := ixa_norm ht (by decide : ¬(3:ℤ)∣1) hc hh'
  rw [abs_of_nonneg (Int.natCast_nonneg y)] at he
  have he' : (3:ℕ)^(127*t-75) < y^45 := by exact_mod_cast he
  have h1 := Nat.pow_lt_pow_left he' (by decide : 2≠0)
  have h2 := Nat.pow_lt_pow_left hy (by decide : 45≠0)
  rw [←pow_mul 3,←pow_mul y,mul_comm 45 2,pow_mul y] at h1
  rw [←pow_mul 3] at h2
  have h3 : (127*t-75)*2<L*45 := by
    by_contra! h
    exact (h1.trans h2).not_ge (Nat.pow_le_pow_right (by decide) h)
  unfold t at h3
  omega

/-- A termwise guard. There is no length cap in this implication. -/
theorem arithmetic {m v n L : ℕ}
    (hn : 10001≤n) (hL : L≤2*n+1) (hm : n=v+m)
    (hp : 397≤2*v/5 → 254*(2*v/5)<45*L+150) :
    1139 ≤ m ∧ 29*v≤225*m+995 := by
  by_cases hv : 397≤2*v/5
  · have he := hp hv
    have hb : 29*v≤225*m+995 := by omega
    refine ⟨?_,hb⟩
    by_contra! hf
    have hh : n=10001 := by omega
    have : 3545≤2*v/5 := by omega
    omega
  · omega

/-- A rectangular covering in (m,v) can always be cut to a finite
interval of width linear in m. -/
theorem frontier {L n v m y : ℕ}
    (hn : 10001≤n) (hL : L≤2*n+1) (hm : n=v+m)
    (hy : y^2<3^L) (hd : 3^(2*v)∣2*y^2+1) :
    1139 ≤ m ∧ 29*v≤225*m+995 ∧
    (397≤2*v/5 → 254*(2*v/5)<45*L+150) := by
  have hp := precision hy hd
  have hh := arithmetic hn hL hm hp
  exact ⟨hh.1,hh.2,hp⟩

end TailWindow

namespace TailWindow
open A402459.HenselCollapse10000

/-- This includes both canonical branches, and also allows x below the
canonical odd range provided x is positive. -/
structure Candidate (n m v L x y : ℕ) : Prop where
  base : 10 ≤ n
  split : n = v+m
  high : n ≤ 2*v
  length : L=2*n ∨ L=2*n+1
  allowed : 0<x
  evenTop : L=2*n → 3^(2*n-1)≤x^2
  source : ∀ i, x^2/3^i%3≤1
  target : y^2<3^L
  shift : 2*y^2+1=2*x^2+3^L
  factor : 3^v∣x

variable {n m v L x y : ℕ}

theorem Candidate.divides (h : Candidate n m v L x y) :
    3^(2*v)∣2*y^2+1 := by
  have hl := h.length
  have hm := h.split
  rw [h.shift]
  have ht : 3^(2*v)∣x^2 := by
    rw [mul_comm 2 v,pow_mul]
    exact pow_dvd_pow_of_dvd h.factor _
  exact dvd_add (dvd_mul_of_dvd_right ht _) (pow_dvd_pow _ (by omega))

theorem Candidate.beyond (h : Candidate n m v L x y) : 10001≤n := by
  have hn := h.base
  by_contra! hh
  have he := h.shift
  have hd := (pow_dvd_pow 3 h.high).trans h.divides
  have hi := h.target
  have hc := h.source
  have ht := h.evenTop
  rw [sq x,sq y,←mul_assoc,←mul_assoc] at he
  rw [sq y,←mul_assoc] at hd
  rw [sq y] at hi
  simp only [sq] at hc ht
  rcases h.length with hl|hl
  · rw [hl] at he hi
    exact no_even_hiV_le_10000 (by omega) (by omega) he (ht hl) hi hd hc
  · rw [hl] at he hi
    rcases le_or_gt (3^n) x with hx|hx
    · exact no_odd_hi_le_10000 hn (by omega) he hx hi hd hc
    · exact no_odd_lo_le_10000 hn (by omega) he h.allowed hx hd hc

/-- The exact Padé floor is retained. The coarser affine bound alone
would allow m = 1138 at n = 10001. -/
theorem Candidate.bounds (h : Candidate n m v L x y) :
    10001≤n ∧ 5001≤v ∧ 1139 ≤ m ∧ m≤v ∧
    29*v≤225*m+995 ∧ 254*(2*v/5)<45*L+150 := by
  have hn := h.beyond
  have hv := h.high
  have hs := h.split
  have hl := h.length
  obtain ⟨h1,h2,h3⟩ := frontier hn (by omega) hs h.target h.divides
  exact ⟨hn,by omega,h1,by omega,h2,h3 (by omega)⟩

/-- If a cutoff on offsets is requested, the search interval is linear.
The lower endpoint of the length is independent of the offset cutoff. -/
theorem Candidate.finite (h : Candidate n m v L x y) {M : ℕ} (hm : m≤M) :
    v≤(225*M+995)/29 ∧ 20002≤L ∧ L≤2*((254*M+995)/29)+1 := by
  obtain ⟨hn,_,_,_,hu,_⟩ := h.bounds
  have := h.split
  have := h.length
  omega

end TailWindow

namespace TailWindow

/-- Any v with 3^v dividing the original root can be used for the bound.
Only the reconstruction statement needs the exact valuation. -/
theorem canonical {n L x y v : ℕ} (hn : 10≤n) (hl : L=2*n ∨ L=2*n+1)
    (hi : n≤2*v) (hx : 3^(L-1)≤x^2) (hy : y^2<3^L)
    (he : 2*y^2+1=2*x^2+3^L) (hd : 3^v∣x)
    (hw : ∀ i, x^2/3^i%3≤1) :
    Candidate n (n-v) v L x y := by
  have hpx : 0<x := by
    have h1 : 0<(3:ℕ)^(L-1) := by positivity
    by_contra! ht
    rw [show x=0 by omega] at hx
    omega
  have hv : v≤n := by
    by_contra! hh
    have h0 : L≤v*2 := by omega
    have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
    rw [pow_mul] at h1
    have h2 := Nat.pow_le_pow_left (Nat.le_of_dvd hpx hd) 2
    omega
  exact ⟨hn,by omega,hi,hl,hpx,by intro h; rwa [←h],hw,hy,he,hd⟩

end TailWindow

namespace OddPacking

/-- Only the odd length size window and a common 3-adic precision. -/
structure Band (n k y : ℕ) : Prop where
  base : 3 ≤ n
  precision : n ≤ k
  low : 5*(3^n)^2 ≤ 2*y^2+1
  high : y^2 < 3*(3^n)^2
  root : 3^k ∣ 2*y^2+1

theorem Band.bounds {n k y : ℕ} (h : Band n k y) :
    79*3^n<50*y ∧ 50*y<87*3^n := by
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h.base
  have hh := h.low
  have ht := h.high
  constructor
  · by_contra! he
    have := Nat.pow_le_pow_left he 2
    nlinarith
  · by_contra! he
    have := Nat.pow_le_pow_left he 2
    nlinarith

theorem root_sign {k y z : ℕ} (hk : 0<k)
    (hy0 : 3^k∣2*y^2+1) (hz0 : 3^k∣2*z^2+1) (hl : z≤y) :
    3^k∣y-z ∨ 3^k∣y+z := by
  have hc := dvd_pow_self 3 (hk.ne' : k≠0)
  have hy : ¬3∣y := by
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    have := hc.trans hy0
    omega
  have hd := Nat.dvd_sub hy0 hz0
  have ht : 2*y^2+1-(2*z^2+1)=2*((y-z)*(y+z)) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [ht] at hd
  have he := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left hd
  by_cases hh : 3∣y+z
  · have ht : ¬3∣y-z := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left he)
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr hh).pow_left _).dvd_of_dvd_mul_right he)

structure Window (n e v x y : ℕ) : Prop where
  base : 3≤n
  bit : e≤1
  eq : 2*y^2+1=2*x^2+3^(2*n+e)
  top : 3^(2*n+e-1)≤x^2
  size : y^2<3^(2*n+e)
  val : 3^(2*v)∣2*y^2+1

variable {n e v x y k b f w a z : ℕ}

theorem Window.odd (h : Window n 1 v x y) (hs : n≤k) (hk : k≤2*v) :
    Band n k y := by
  have h1 := h.eq
  have h2 := h.top
  have h3 := h.size
  rw [pow_succ' 3 (2*n),mul_comm 2 n,pow_mul 3 n 2] at h1 h3
  rw [Nat.add_sub_cancel,mul_comm 2 n,pow_mul 3 n 2] at h2
  exact ⟨h.base,hs,by omega,h3,(pow_dvd_pow _ hk).trans h.val⟩

theorem Window.height (h : Window n e v x y) : 0<y ∧ y<2*3^n ∧ (e=0 → y<3^n) := by
  have h1 := h.eq
  have h2 := h.top
  have h3 := h.size
  have he := h.bit
  have hh : 0<(3:ℕ)^(2*n+e-1) := by positivity
  have hy : 0<y := by by_contra! hn;rw [show y=0 by omega] at h1;omega
  refine ⟨hy,?_,?_⟩
  · have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2*n+e≤2*n+1 by omega)
    rw [pow_succ' 3 (2*n),mul_comm 2 n,pow_mul 3 n 2] at ht
    rw [mul_comm 2 n] at h3
    by_contra! hr
    have := Nat.pow_le_pow_left hr 2
    nlinarith
  · intro he
    rw [he,add_zero,mul_comm 2 n,pow_mul] at h3
    by_contra! hr
    have := Nat.pow_le_pow_left hr 2
    omega

end OddPacking

namespace Checkpoint
open OddPacking

/-- Relative to the scale 3^n, both window sizes lie in these two open intervals. -/
def Size (P y : ℕ) : Prop :=
  (9*P<10*y ∧ y<P) ∨ (79*P<50*y ∧ 50*y<87*P)

variable {n e v x y a b k r : ℕ}

theorem valid (h : Window n e v x y) (hv : n≤2*v) : Size (3^n) y := by
  have h0 := h.base
  rcases (show e=0 ∨ e=1 by have := h.bit;omega) with h1|h1
  · have ht := h.height.2.2 h1
    have hh := h.top
    have he := h.eq
    have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
    have h3 : (3:ℕ)^(2*n+e-1)*3=(3^n)^2 := by
      rw [←pow_succ,show 2*n+e-1+1=n*2 by omega,pow_mul]
    rw [h1,add_zero,mul_comm 2 n,pow_mul] at he
    refine .inl ⟨?_,ht⟩
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith
  · subst e
    exact .inr (h.odd le_rfl hv).bounds

theorem two_roots (hk : 0<k) (hy : y<3^k) (hr : r<3^k)
    (hd : 3^k∣2*y^2+1) (he : 3^k∣2*r^2+1) :
    y=r ∨ y=3^k-r := by
  have aux {s t : ℕ} (hs : s<3^k) (ht : t<3^k) (hl : t ≤ s)
      (h1 : 3^k∣2*s^2+1) (h2 : 3^k∣2*t^2+1) : s=t ∨ s+t=3^k := by
    rcases root_sign hk h1 h2 hl with h|⟨j,hj⟩
    · have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · rcases (show j=0 ∨ j=1 ∨ 2≤j by omega) with h|h|h
      · rw [h,mul_zero] at hj;omega
      · rw [h,mul_one] at hj;omega
      · have := Nat.mul_le_mul_left (3^k) h
        omega
  rcases le_total r y with hl|hl
  · have := aux hy hr hl hd he
    omega
  · have := aux hr hy hl he hd
    omega

/-- A residue at k can cover a whole interval. The short first
intervals can also be ruled out using the two more precise size bands. -/
def Miss (a b _k r : ℕ) : Prop :=
  2*3^b≤r ∨ (a=b ∧ ¬Size (3^a) r)

instance (a b k r : ℕ) : Decidable (Miss a b k r) := by unfold Miss Size;infer_instance

def Guard (a b k r : ℕ) : Prop :=
  b<k ∧ k+10000≤2*a ∧ r<3^k ∧ (2*r^2+1)%3^k=0 ∧
  Miss a b k r ∧ Miss a b k (3^k-r)

instance (a b k r : ℕ) : Decidable (Guard a b k r) := by unfold Guard;infer_instance

theorem reject (hc : Guard a b k r) (hw : Window n e v x y)
    (hm : n-v≤5000) (ha : a≤n) (hb : n≤b) : False := by
  obtain ⟨hk,hl,hr,hd,h1,h2⟩ := hc
  have hs := valid hw (by omega)
  have hy : y<2*3^b :=
    hw.height.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
  have he : y<3^k := by
    have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
    rw [pow_succ] at ht
    omega
  have hh := two_roots (by omega : 0<k) he hr
    ((pow_dvd_pow _ (by omega : k≤2*v)).trans hw.val) (Nat.dvd_of_mod_eq_zero hd)
  have bad : Miss a b k y := hh.elim (fun h => h.symm ▸ h1) (fun h => h.symm ▸ h2)
  rcases bad with h|⟨h,h'⟩
  · omega
  · rw [show a=n by omega] at h'
    exact h' hs

/-- The generator is used only to find the residue. Each certificate
checks the defining congruence directly, independently of this algorithm. -/
def seed : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let q := 3^(2^j)
    let z := seed j
    (z + z*(2*z^2+1)*((q+1)/2))%(q*q)

def pick (k : ℕ) := seed 17 % 3^k


theorem stamp10001 : Guard 10001 10001 10002 (pick 10002) := by
  decide +kernel

theorem stamp10002 : Guard 10002 10002 10004 (pick 10004) := by
  decide +kernel

theorem stamp10003 : Guard 10003 10004 10006 (pick 10006) := by
  decide +kernel

theorem stamp10005 : Guard 10005 10005 10010 (pick 10010) := by
  decide +kernel

theorem stamp10006 : Guard 10006 10010 10012 (pick 10012) := by
  decide +kernel

theorem stamp10011 : Guard 10011 10014 10022 (pick 10022) := by
  decide +kernel

theorem stamp10015 : Guard 10015 10022 10030 (pick 10030) := by
  decide +kernel

theorem stamp10023 : Guard 10023 10038 10046 (pick 10046) := by
  decide +kernel

theorem stamp10039 : Guard 10039 10070 10078 (pick 10078) := by
  decide +kernel

theorem stamp10071 : Guard 10071 10134 10142 (pick 10142) := by
  decide +kernel

theorem stamp10135 : Guard 10135 10262 10270 (pick 10270) := by
  decide +kernel

theorem stamp10263 : Guard 10263 10518 10526 (pick 10526) := by
  decide +kernel

theorem stamp10519 : Guard 10519 11030 11038 (pick 11038) := by
  decide +kernel

theorem stamp11031 : Guard 11031 12054 12062 (pick 12062) := by
  decide +kernel

theorem stamp12055 : Guard 12055 14102 14110 (pick 14110) := by
  decide +kernel

theorem stamp14103 : Guard 14103 18198 18206 (pick 18206) := by
  decide +kernel

theorem stamp18199 : Guard 18199 26390 26398 (pick 26398) := by
  decide +kernel

theorem stamp26391 : Guard 26391 42774 42782 (pick 42782) := by
  decide +kernel

theorem stamp42775 : Guard 42775 43827 75550 (pick 75550) := by
  decide +kernel

theorem exclude (h : Window n e v x y) (hm : n-v≤5000)
    (hl : 10001≤n) (hu : n≤43827) : False := by
  by_cases h10001 : n≤10001
  · exact reject stamp10001 h hm (by omega) h10001
  by_cases h10002 : n≤10002
  · exact reject stamp10002 h hm (by omega) h10002
  by_cases h10004 : n≤10004
  · exact reject stamp10003 h hm (by omega) h10004
  by_cases h10005 : n≤10005
  · exact reject stamp10005 h hm (by omega) h10005
  by_cases h10010 : n≤10010
  · exact reject stamp10006 h hm (by omega) h10010
  by_cases h10014 : n≤10014
  · exact reject stamp10011 h hm (by omega) h10014
  by_cases h10022 : n≤10022
  · exact reject stamp10015 h hm (by omega) h10022
  by_cases h10038 : n≤10038
  · exact reject stamp10023 h hm (by omega) h10038
  by_cases h10070 : n≤10070
  · exact reject stamp10039 h hm (by omega) h10070
  by_cases h10134 : n≤10134
  · exact reject stamp10071 h hm (by omega) h10134
  by_cases h10262 : n≤10262
  · exact reject stamp10135 h hm (by omega) h10262
  by_cases h10518 : n≤10518
  · exact reject stamp10263 h hm (by omega) h10518
  by_cases h11030 : n≤11030
  · exact reject stamp10519 h hm (by omega) h11030
  by_cases h12054 : n≤12054
  · exact reject stamp11031 h hm (by omega) h12054
  by_cases h14102 : n≤14102
  · exact reject stamp12055 h hm (by omega) h14102
  by_cases h18198 : n≤18198
  · exact reject stamp14103 h hm (by omega) h18198
  by_cases h26390 : n≤26390
  · exact reject stamp18199 h hm (by omega) h26390
  by_cases h42774 : n≤42774
  · exact reject stamp26391 h hm (by omega) h42774
  exact reject stamp42775 h hm (by omega) (by omega)

open TailWindow

theorem large {v n x y e : ℕ} (h : Window n e v x y) (hn : 10001≤n) :
    5001 ≤ n-v := by
  by_contra! hm
  have he := h.bit
  have hv : v≤n := by
    by_contra! hv
    have hp := Nat.le_of_dvd (by omega : 0<2*y^2+1) h.val
    have hs := h.size
    have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 2*n+e+1≤2*v by omega)
    rw [pow_succ] at hh
    omega
  have h0 := frontier hn (by omega) (by omega : n=v+(n-v)) h.size h.val
  have ht : n≤43827 := by omega
  exact exclude h (by omega) hn ht

end Checkpoint

namespace ParityEnvelope

theorem bound {n v x y e : ℕ} (he : e≤1) (hn : 10≤n)
    (hx : 3^v∣x) (ht : 3^(2*n+e-1)≤x^2) (hy : y^2<3^(2*n+e))
    (hw : 2*y^2+1=2*x^2+3^(2*n+e)) (hd : ∀ i : ℕ, x^2/3^i%3≤1) :
    (n≤2*v → 5001≤n-v ∧ 29*v≤225*(n-v)+995) ∧
    (2*v<n → 15≤v → v≤5000 → 2*v+3≤n) ∧
    (2*v<n → 15≤v → v≤2000 → 2*v+4≤n) := by
  constructor
  · intro hh
    have h := TailWindow.canonical hn (by omega : 2*n+e=2*n ∨ 2*n+e=2*n+1) hh ht hy hw hx hd
    have hb := h.bounds
    have hh' : OddPacking.Window n e v x y := ⟨by omega,he,hw,ht,hy,h.divides⟩
    exact ⟨Checkpoint.large hh' hb.1,hb.2.2.2.2.1⟩
  rw [sq x,sq y,←mul_assoc,←mul_assoc] at hw
  rw [sq y] at hy
  simp only [sq] at hd
  constructor
  · intro hl hv hu
    by_contra! h
    exact A402459.HenselBandCollapse.no_band_d2_le_5000 hv hu (by omega) (by omega) hl
      (by omega) hw hx hy hd
  · intro hl hv hu
    by_contra! h
    exact A402459.HenselBandCollapse.no_band_d3_le_2000 hv hu (by omega) (by omega) hl
      (by omega) hw hx hy hd

end ParityEnvelope

theorem OMA.solution : OMA.R_oeis_a402459_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n v x y L hn _ hx ht hy hw hd
  exact ParityEnvelope.bound (e:=0) (by decide) hn hx ht hy hw hd
