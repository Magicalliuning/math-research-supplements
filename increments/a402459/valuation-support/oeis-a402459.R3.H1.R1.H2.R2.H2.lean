import OMAReductions.R_oeis_a402459_R3_H1_R1_H2_R2

/-!
High-valuation estimate for OEIS A402459.
Liuning Peng (@Magicalliuning) with OpenAI Codex. The proof is adapted
from the author's earlier work on the ternary square shift. See
https://github.com/Magicalliuning/math-research-supplements/tree/ec1ed5f26d7f19e5933edffcba2bc4b93255de15/increments/a402459/valuation-frontier
-/

-- Specialization of the author's HenselCollapse10000 certificate.
-- https://github.com/Magicalliuning/math-research-supplements/tree/aba15ca6b135edf2bb9cacba320ab02e0138e09d/increments/a402459/hensel-collapse-10000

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

-- Short independent checks bound the memory used by each kernel reduction.
-- Every starting value is verified by its exact equation and residue.

private def startY1 : Nat := 0x1
private def startQ1 : Nat := 0x1

set_option maxHeartbeats 0 in
private theorem checked1 :
    ∀ k : Nat, 1 ≤ k → k < 2001 →
      ∃ y0 q, y0 < 3 ^ k ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ k * q ∧
        checkStep k (3 ^ k) y0 q = true := by
  exact runBlocks_sound 4 500 1 (3^1) startY1 startQ1 rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def startY2001 : Nat := 0x8b79308a2184eafbffa93efc996b9740898c960aec5115995b19632fbde3199d88b765d65d72d6f9238841f8f9e91e0aacedffb3c7c69e95724e8f8c8a91ab4f3d3e59713a9d24667710d88bb1358c491e39922562d921f72c5472551a6e52762d927b33325f81307879bee1d3f41fc438818ee7648741f74b694501a65a94f16257951eaa5e4638907223e7cb78e508b24171de22f76b457577da0ab3bb32d13b54dfc71d4ef69448d956320962346c6307e6a5c2602ef11deeb1ff84318fbf35163c16b2947e8f49d518fd4af9630ff4640e8002d8f2a042ec58682933fb1e241308624e4a7426059a639d2119aeacbafcfb63acb195653d86ef8cde7a633a55976f618dcfffabd6128b03e8f6b0d581da16ce30f8a8f1c9400b4fe6435509bc13477acbb8bce9ff59b1b8a709898d71b264d8db6a84b59413ec652a6a87d32f08ba25b0a99d66b1e596229ada20acbf903e2982ce65762feed41b34716ed14e9f29a3472973a1dd8168cb48991b678359fb499e487f131435924e529d29358191d595bbf55f2024f030a21
private def startQ2001 : Nat := 0xd572375238d40a6c4054179be8b1e47eec0200d1b5764b21a010f9d9262e2a3d9e6b44d9fa7d77164a961c5c8991e0c3ef75582abdffec9e39efacf2f130dad6c12aa5ba249dee8a381d791d2ddc7c87856ad8a9523980ef163aefdb3c7d5faa03b98d7f4cb6d8e14a5f1481eb434d9a926e2afe7fa31d2b3dd4cb687410c41e20f89468da49921e1309c94047142827046d7d21453fdc59645fa71df0fc16ca2ea3a1841d49dd0410eed93237d2209d3a645d757f4842374f9075caa90a2a767691aa050b14fc64c2e8dfb8620b36f41e728c2a44ffe2f5e761feb11eac5d408f729f40921dc8dbbe19618af6f8a38855b42af4cd89a38b9a0bfa1db79f2370066b99dc2da8941281a2b016f49a794b48f69e547ab5fb9211d8db3cadb200f04eb34bd2694f28b5f28f0568698c197736c7e2c49002181603191e6704db6916857451388c31c2d86353d609a2fa2cfba9830c3f108276f679c7be7d315c68f79322398ac979e4fc66a13b2fd2b4402f7238294335f6c853c834764be93a83e6e756e47110e4ce9b77bc49b41

set_option maxHeartbeats 0 in
private theorem checked2001 :
    ∀ k : Nat, 2001 ≤ k → k < 4001 →
      ∃ y0 q, y0 < 3 ^ k ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ k * q ∧
        checkStep k (3 ^ k) y0 q = true := by
  exact runBlocks_sound 4 500 2001 (3^2001) startY2001 startQ2001 rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def startY4001 : Nat := 0x28580ffc0a81f54bdc58ab4b5ac16691a6bf6736d7f26853bd42c31059194dfe2a7b25d0c64508a0fcea34aa861df84c5d1e2875bf7e4313622ea15162ddb189a11b5f0b66702ed6ed3c7e2632972d86cb8e12c1e2a4f5c26d9b06dcfe626dec32ec97e2dff00614c1e0e9a4401c4f88b85c7edd4f23e63c16c773e3274add4f08229e5732389739c3d9a85007123249b01358f59a1299a21dfef05f2ff1fd2078f5299fac4368f9eedaa67b48584c43bfec03c608cf71980ae03da9e2b069d70c0f615d6ee8ae43040d581de4c3a9a50d125c07516ee3ea233de0e8d190d76d42713847242f33d25b653f00f8ac21c7025196518df2320fc8511bbab70aa67f28974713bb6b75c72aba4eafc90a301aa8462923ab896a8229f22bff74e215e2f8fe7246f1b228003c63af247627f3c45c06b658c40849950a5739f6fc1024ab8024f87a5e3787d3de4f75ac570709ebee9f60106c7ea344d1792a43b564c375d9c4362d3cba995bf3d3d13c685a736ca69872b6aef383c869b4365d38bce1593ed18c0e8e9ac821064b41593dab0f5fd0c08868c57ff3924d437cee41350c0e202569c88e1917fedfb3b6f6d6cf83752cf1795c75a6b2976c3909b9cf8e462a00382172b9ec52cd376690fc187b9863881ab3a325f05e4fd95980f08c9ab83f37fda694ea4d2a07a10f6b09fd8534aa6be608ca74a6e9ae4d213d27d79773df08294b71d5fae2f6da4e5e1df4c67cfd136c4e890286721a42f846dd76dd05df67c1e1ec9eaf9cf1b62cfb24343fb180a9940752f6d0c840faae599b1d8c992220ccc92fc5a8b2bdaa56412e3fa5867e41a53f31e5162151ab77e7df25caea7e8fb38de46b3142aad904eb9f28e5796a05fdcb5334a36b7c6bd1726d4625ef6dc63f494563e2b68164a338226a4abd66b266afae13ed77684908850399df270621b535754dba554580938ace4ec00554d1e95b23fa4e95fb9cbaaf60e0cd95bd501e5a34f9a3781eac4322ec30296b7f04e890199c8e1b96717692f0d332e2602641aae55b9509b975c04bba6370bc395ae4708177a9d553167739a5f81c2ad1ac5e95187456ed0a2373471340ed0aad5ac8a28070535ceb3
private def startQ4001 : Nat := 0x4b3fb80dc173425b989ac0e34e1d6c61dbc45ec7ff8e7b856a735fcbf4d1ec97333c72248c10eb0c762bda2cdb4f6a7860821050bef9450efce1e13336cbc39cc4eadc96a08bf1cfd549d2afc4032980b6c3e788310663e366c6f4f587ef0bfebccab3200f6f224ccca0c9235e31c410df6e6ebab02f31d235b2fc9bd90b40f5d9ede10dacebbd3dac54fccf5d67f0fc97762f2d38dcbb52d9cae8bdbaff1e5dd0405369907b6e3fa6737d3112eab80401e666afcda2366b38917851f624f3c9125f0eaeaf958190a26bb441e807716e3a8df60c83f75238acf3c736f34a39442275c108dd201de777d6946859d2114f49226c2cd8154fd0db6a9318cd234126d2623d4ece389143ff4b21df237753cc2ae1ce0da36cfb4887075a0a450d28c0b401dcf4c9d921fae5661b8cb966535d695c8ad7c61359237bb93c11e95c3a72b02a1d60d0be609c3701fdd7fb134629e7d15297adcd5936ee71433663fbf282f5b22634f34c12b0cc137ab3e66bb011c7595dbacc7dc4b9da79ff898cfaf47384db913e8058fa85aa4b3c43dcad8412f4c5a636248eeff9e48df25efe5cabf5a545db080199e4a9555a1d966675f7b04c4f45f0f625f4120ae41c50b18405b8950e7329e9fcb913dcc28732354e8af0c28a4f13b7fa4fb372832eb65519aabd17256479c41e509f2d10609994bb0ff1043acc36007593643651ba055b0c9089d5821502a995b8f2309121d2d75c30c69f01fd426a4a5d5ac0ec6b41bfb1efec119915c047d11504436a303f2abb5cbcce2aba9e5108bd162e9b37d4e6c4f91ac72c2090dfa25ad83413bfc6c4af967aaa768259e99de5c47ea7f30b14f3d1b10d70faa5f5da7b34844321c4283836c85c34315836e7cd7f0dc113ddde8c471f1e10dd9d8b2433dc7f7a789770f038c84ce89846f082ed32a938ec478cbc64360cf0b72ebf90f16e8982c2e14e3bed35b36e861315c383102e2967b7628db9e1dbb966e72a8b4a9eb32670eb139acc43c20a3937c802cee7da19ef07d8bfb130d4ee402283feeb8528eb842a3bc9bafb0d62a62995febb2895c3655aacf9bc76a49e3ce022997a65ce68b45c8cf6d772fb145decf531cef1

set_option maxHeartbeats 0 in
private theorem checked4001 :
    ∀ k : Nat, 4001 ≤ k → k < 6001 →
      ∃ y0 q, y0 < 3 ^ k ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ k * q ∧
        checkStep k (3 ^ k) y0 q = true := by
  exact runBlocks_sound 4 500 4001 (3^4001) startY4001 startQ4001 rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def startY6001 : Nat := 0x44356c7444e2b3cdf5b85ff93be62deeff2070922b70230971fc8de3d20038b2ebd209c017a7253f60544b2a983680dc5f841a253a94db6a84b362d6e4c2d95fcb3c52505f2d91621279045e290bc82858a2353fa6390bdc3710218a86951e45571c464ea1ef7f5eb6154ee44d084d76a0b6f8af9a38de14ea83cbf7fd1488d56096d29c5196a59bde76b57f979007f9710644fda383453f79d6cb2bf29dad98d3e50398b266c253a6a61c46bad9775c7e8d2b2e51111541dff8351a569e4df7015d2bf719214770f8a1016b6fe5d9b1f7a3cb81bb543a977590d763347b2a500e6416e801ab8d572f3feb9b0afb8cd59d0720a1637c1f47a2831e392eeb05239eafa8ccc717fc8817792c0ac2f4f5a14058e4b955d26ea3f0a610efcd2e3d8c3037e35461d7f062941530adaf083a2aeaafbb9b4eaa86d8f67e664b819ed68ce1ad3d812a47f74629f94e13fbf70f6c32708981ff966b9c5e014dc422e0e2d72cad5727853ab85bbe2675f6db65d7a567eba7bcbc3efc462907ea24bc9c38a01e132656c41ccb502bbad892c73b09741ef66e553e134de5ffe8bc316ff323d4b98b91a569b0b819c3bef5c0cbff1c2899096e6b88823bb2f9e32c9f512ec38d367dde1e3f0315aeddd1c67198e95b359bde7854b26875325a2e70d207858983e31ba983d4bd5bfe333736865e957620554b8b0a76644cc5f27371342f088fbbffbb85f6e501665840ad29a3d74fc984f795af5daf73a3ca1a87872d26fce392b456774bde69d0e1ce32120b42c17a9bd010288cd5df423b85c9ff9f302397dae3acd3fc5e3c10d9ace821825fdf1f9334d2fc0a6e65d08e7cea3c99e0adb006a0e47204e6f2ba0ef97fa9c4fe318120cc7dab0b84cc21cfe1497c3975a904fe4f5b5c44bc9c3bb415c0d18e845f8cd43215c16df4df420733232f5a19f216b2d977c0b03a181af47444477c57f8215975e1847cade1eb396896ac0d854cfb689d5a0f2b3dffca6b368d342dde19968243363c3aa804070520b7320129cc1ba7a9c3d7f0bef295ca902f07c2ed7ad13e85dff1644026f12565cd695b9be1f6d36b7755a934f52243cd1d3d7250f6b2f496775a959f864ecd70a167c6994b265d6748d08ecb188bff0836f2e62ec1b8246e17ba221d6130c73ac6a8eea877e52933a1ff3d2c97c4163369e9eab20a4045074551f6feb675c42ba51172891ee5a40d6a57e812c153a6fd459143bad169b797658e5f3948b3d4a4a6a58574bc1c8175cc4d2fb8378f86167f306da4366bf1c50c203b660944fb24acbf7508c45c6e4cb2fb52a8947f4c274c311bcde1153e5c37736da95e228eda18b8213b50c9dd1cff1962cc9c4338d4dc15f870cbaf76a3c41035c84e3436444bc82bc8db7941431d4dfd58a263c2529cd41b9254ed4445a2bb2a2ad54d94dfb900d3b5d2994e0f377112cb1a0cd9d34cd64855385f606c238c26601385aef1a7534b7bf50001dcf43f99d8e58f74c0416c9401a6e91b11beed45b6063288f4a5087fa54bfad10ff31d56fa6a002cf183284cac126e7870661533f4a6f9c94fb7884c6229786b23f516aea36ad5343cade440cfb0160c3dd337f26ec167b9e9eb9e4c7a84144e4b00a19713ec15d5d38ead4168e03cb16cb164ca37dcb5c6bafa1cb7a9c185542256bf265a
private def startQ6001 : Nat := 0x38a45a209ada4d7dab82cd890c265a5ac6fec2ae463cebdf8e1f67a401b8f70e09b45ca50d3954260fc33618d2750464f6d193edb6c82bfe04a58408708828403d1b909fd50f0adaefbc6fd143fd68b0ebf5487bd18208193cc56018afa7dcbf6bf5a9fe02a6a02dd640ad7eb0d5fd035ee96ff82618a25a6cdd7122d92300e9ab38e86ec77d0bbd01084ced877b2811a2dc07a22a4be887240c04ee1042b8c9796bb610e8fc850f9e8e631cb8abc93703e182ea24190cd2f944b72de1610165fb0fccc47577df8b239bfd5119efbd6803730f423618c842c29941e56eaa834f55ec25f3d5a76493f5a9bbc583f1230370bb8e3851522781d3949f11c36f414f74c64b0e3cdf9bccc39abf141ca3433ce0594252c8a3a91f0bffaa6bca415769ca6fda94fca59d02eaf81a994136fccf105773c8d0b3b3fdbbc7c160ec3b730a912c025c0b0f712eda31ca169b648a76a486ffa1f6f41cd0f24513a0fc5c6300079ec6e292937ae09bba350def808e28fae69b2406b45b7dcb90e0f4421556edb309f74a63f65cc3420e5f80c26455c2aa3c957deffcf10e5812003db6498608f391960f91841c1e9097dfe5dcfe7163ac8bda5e7c0905b0470888b43ed5e8c4a0b05899bffb0b0346e554a43bdac13486720ec440231e52aa7d59accff829b4fd2e9197cb0ea738591692d731e39434d0ea278206548bd76e62ac1433ff737e9488e7a7684cfdfdee3a073f202e58111e0a157b4af93dd280fdc0cf18de669012beec59eb571cb0f6dc95481fa1a712b0364f29708370a34bfd10b2b39e74d74f18184096f82a823a5faa280c71c82c167abf9fa51d792985e96b3fcf2322144e157c4962ef5e34501f711253eed22729893084c4614fb8e169c11fb9be620c1f9253e2ce796c73e0da7a0a8d634c67f1b8c0a05202d73787b32f116691ed42860a776478f84a07d607789b5dcdac9eed10a0f0e4588f2f872869ed4b0c6cc10b5318966959866510bd82df8bc99f67c8d81f8978e8741ef59cc53c12279003936e4b653b8c36bdb29a5525ff47ab9982404122c9b05b8da1d52d8aec9195fd6124689b4626a10741991b6ab72e669438919117482057414ef4dc5e0132824f715b11ba8a04f690780b117913b78ddf0ad0ec1387a3a6492158db9e42a8e52909b9a2e5bf261f63568d000e319aaf87a97a384a61d252a56056a874dcb2213b44479a398bafeb22707e589b0047046922aca83a900670a77bd8df73834f72b3e45abfc6292835953407b62fe6169b7347e3dd9c6ba6c4b95563fae65df3974e4c884cb07ce95a240673328a13b17d2d3058f4fb1496addd02a1dbcff1d78fbb128cf5cc467faa13d7e1cf4288894daa61abfa8be4262ba70c3b1d077d744222d80c3b04b45dba97e6d734104acfc9925a6c7e01d88f2987fcf4a9abd63bfbb1e0d377fc6d9f55f27beeef41f2d622f6fd4c00f5d335d28e10f4ae2332b57147f56855d8d3f87e1d985dde562139b604b39dc6be36685f8481e0fa806cc49567ebc2ed6b608dddad68222e22d3cd063082cd108376e0699758a327183b70ce1201e2568818271f29b502514f67e3ea6b5f45b729965972a8217c0aad3caf1724ea4a3e7101b84d9d485de408c734aa4ba8d8e1b80123cae2d0bfa4d762bebf2c59fb0b1383

set_option maxHeartbeats 0 in
private theorem checked6001 :
    ∀ k : Nat, 6001 ≤ k → k < 8001 →
      ∃ y0 q, y0 < 3 ^ k ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ k * q ∧
        checkStep k (3 ^ k) y0 q = true := by
  exact runBlocks_sound 4 500 6001 (3^6001) startY6001 startQ6001 rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def startY8001 : Nat := 0x533543d159b8265c4d6ecee3f8b840f96b6d9d92fe0c3b5c729db59476b0f27da046bda7bc20016b56e3c5f4abc974f9f382e4b8dfea7388dc36d1e5a86924f6941d0da2602f377684a48b3ef4a5edd7da219612a56c9be14b939b5318eb24b5d10ec7ffd6daf281335191a71cd6135cd119195eba5d750d5de1a209689357b2980de79c38036fbf7ffc86544d10811335147546d32d1728f4586221d1a3954ebbf6208ebf02036e734d5412695afa2fc5241e43c8e9b74faf69b42e0cd5e5baf56b455699a057086508745d6037ba3e75fcd31508f2f2dda6f06022edcfa16b48c768357f0a68f3df3e526f75e6c0d2576e7a589ed146fa9f9134f5ec11422e27c57da54b4024375f0fe044aad03b3348003e20e03f4b9c64f2e80b614a6742b73f09e9ddf75907139e5e94241e3796d4be5b42cc1f84b6ef645747830b84ab70b4ebc6e3a28682b9f310d537535ff3c750d6a0690f5a11b25972b44d854084a45fe91629d54c4f4d4d41b3f7d7d9072ed81225c2c86cb98825843a38c18bf5cb63fc11a77fca670d243169889eb44d91b13610e21a5407decc51bbc9717ed2bab06e868c36adf5dec3552778587b9b7931aeaa1480fd400752b6eea66a6345386b745c62c239c2c48d02a49da49e613f8c135cf73e104222e6c69925caa0bce15cad4d66646435077d4535fe9f0a15691c0814575e6d54876560f3f4ec4bb27f14c13c34c88b3e9f642edfbcfb5824f9573f057d591b774b2a431a8277ab060d5bf4b23af54142c848b9c6fd8cb8952b67a0f1bf9f3e776db2a356a1db3e43c59580541ce310ff34b244bf03a1665f383abb09185bfa4233713676213bbaa87d019b96b2bfd7e8f137fc964c3349c98e91ad0b54c7cd30ca2eb1c363cd0991c5677e99e25f37f1ac57a7528e16efa57844ae68f3d49142c2a0f4c7023539bb42545100efa3369d651f43a1f95733ed17ca4aba13240365ceab8bedfec11815ea201455178bae12d4d0876f28b89bfe1f28736e5dcab308398c6034a633579e207c1ef91366a93cdca2cfcf5ac3328382ec2383a64cc7cdd761d00e575ac94d89a1664612df961cb0eaf2be52434d0b04ea94b7ca80fafccf0e9abd474e48ab24aea811b363c27210ab587fd7465850e22ca6ee29cb99717229a77d21291702d17548553160e363064711d249a71b8b20ed7834c5ffb33c3262880b7b99a8bee5424f586636e23664e163bcde2de9d2650b9efa9fea94ffaf2638fa0bfea44041c9377a1cff9772e4e0350b19c92c7a8d87fa7fa71d5fb2ebf060ccff53e9aade0042207337e86571e075226d44e38253cd4791b1bc107b42736b4f3c195e3eb3a7e4ca95d1c54c5041c1d87f4bb2ff34aa4df7c6272c977d6a9d44dccf0294c63613f5b6f47e93e89bce890617b5145335431afe5a3c5512f7ca27f2dd716a7b6045076d7b90c8595d05c1bbb68021dcfd5b91a232be2df71e15ff5f29509b2c1c1abfa703366a63590889dc8ab5a362e57d762f696006df77adaa1d59c87017f0bbf59aa247171b4153470ad9623dd39c4c838dc16ecce0a8092356c314143b83760009be238b1a4518c9787f59c126243e9e9339ce40acc037a7392982544defac830f15ae4b0a33edfe88824e733b7442d82ed921ab7bc990e6604816315159176caf035ca6401b3d7ada452fc0fb5ffe07a2d466f4de248d253a12a6c164e387660a00e1c8c95b0dbc20299f640cae7b69b403b16c8b99e8d77fea8fd9f5aecd33f582d12a2d697f1b9be6a809e196f5f34fd56da84556fe19b38edbdfc2dbf5d99205c667da84b1c50d086719c8ec082aa0064c03c797528ccd2470e5ee4f27c7a27b307062a2ff7669a150e2c16b3313b9f9e21b095eb4408d278b5cb042ddd9270c001fa9166984116567374175bae81a818ce28e73c90a9e049e80ed8e72fc5b264b07044218062deb91330911049b305c3cda0017e8e37dff59867eb6b4b9b800b26f655318ba2a946489678c8c4aa858073bf972f35d87c3df955dcbe1070117ad61dd225e209c4f12065f4dc2afcbee6501b516a135e96474ea733322a5972dccb41cb070fa87b4409bb9fb3afa99fcb5616789c521f908cc41f0992fce334282e0dcca83dff42c2c3bb0450de720b0d75965ee6972c0d696c06b6b6183392af8a2a5447b29e792a9796f37c6240673492e181431884ce4407686045b0e4dc44b20241513b4ce825941e6
private def startQ8001 : Nat := 0x163298d65d9f1f2716868424ef325417220c8805dff855a091d319f446ff9fbbba3c053514d250c325329c2c3aa3594b866bcf7d3a0f4a3a2fbf7d7a660aa2ca2a375b0a664603893489686406f1d58f66ea001543a93f94f4dc01ff12c1d126835b9f91e980bcb7d2f40140aa6a8954d92dc965dd95ef1ceb2b1d7690cf503648af86094545a87549e49960932572a2ee41a52bf9dd0ecde8e3856c7676bcc1b24899ec26f965e981a3acade756f30d2b022c3fba09758a48239d046c8d22f53641e1e44ad663698b1fee074cadaa603200938f132d33c76b4db4035a168497effce35c1f430f1bff64947c0e41a74f0984a4438a223e82b9e7d5523e6a485deb8f3063ea892f09c45e8ff78f6b9f3b868cd14ca5cefa4d34501b742c64bdbeebacc22b5d6a3aa11eb717565896b76665862beba5e6c24fb9618328b6cea5d670deec9355e18356c86cb88b8aa96cef6622d1502d9beb93527e65dfeafe2fd3d5bbcbb9d8b6757e62d93bf25000205cf2e92ca7b282dd2a4af78b6e1d6f24d3f6309387ee00ad82c27ece59c840d96d8580f43066d813f5d85e6c9d10e76f04c8672d7f6c00cd5d2baf9404298d3d9ce154ca9c9b4fce91d74f7fbf09a6d308bf43798b750cfba56762f7d766abd0e0ab2bd615549157b36103b3b4dd09618cd52592f9c768355d5670c6aeb2f23803733fe1178d86f838895a34fe169059a0d74d6dddebcfc01f4c16464a7f09340c8d98d30ecdd637f6b10caabe957bd0065958c2cac629548fda34b3a0ce575569797271a6b857f81b2ef859981594c7734ccabc21746ed7b78e5703936efd26d1d5ce12c5d69c0da7537577f8022237f51a6d9b8d5f9c946957d4290d93fbb5800ea45afdddbd73c87b90996f45770edf5275908e11a132e924a20af29c30bed2cd04218a19ec92199bbb56eb446d95ce7a7262a9405db3235d11cb228038ef76aef1d171abc808492942a186a51ae6c5a724211196ffd3903c60e2dd7cb0f922b092ad5ab7ec7ba70bdd08f7eec6cb1157c6b434e22138e289453720c51eda860a672f3a278049b7bae6f5a5dc0820817d86e787e762b3147fcff9a9e6b5c26b7e44fcbcee06611d9a2619bcee157e6ddc1fd5c0118b7632b2c2d10a98c11995d02e5d09307f96b133472c3b6f158d451d3502206acfd83e4fa66f3bbee2f31484115089c23b2f25cd9c3d7575b35893c80a7297a4882709f0dc28e2d24af1c018de9aca07655d0c5f7566d2721cdef0e2bfa900a4dcefea08aa8c6387f4a6e9a84f53958c84bcb22e7dea16d7a28f798a59517da041a1fccc57d875e79b8e399eb2375a2f355554778b9aaed65f5972eae756530370a8f60c54ebfafb71a18340a6c19f5b7c410e0012be95ba4d4c3b51005726ec169ae687e0b9501b7dc5f097eca1abfce8864500357299a00c49c7615674ce8be81c7008615874c1ba03921ba905a974ef952af9899583ebfbe13b17063e5599d6c1a710bcbc246ff06dbbbf0f5e24715255fe15b34b7dc3e3e291df812a5206a489bcdf797f81a664bda0098aa6e4e84159b035bd383812e82f11f7bc6f908543bf08ad11dac2c53c21fd7160a7011e1d9faa1cd3acb1fae7e6dfd31122ed26eb3546235e590d9e995bfb232d20317d8fa0f68b85b7d98017e8b44af418cbf4c4603c4cc743beb2c18a318424c5efbbda249e3b7fcaf44003e35350154fb7313bd7bd3b198c2d5ff7210cbab36410c426106199880fd0f584adb19c3a18364e448deb883ac20ad13318582293bb39d2bc94e6bb7f2e27a4e7ef586124d21d55a6f344b15860d77cb253c9e5c6d4322541bcf6c7f0511143c4ac14d98ce31a680195bd9b355f4f4f96884a2856d57b2b87ce4719b459341bd82e291ebb97cbcd5f66d35aa3f4a0145883feccacb95b0ba09c9680565433e9b4de198150c20c63c05d9231f48fcf69635bfdef28758a1206f301a783def0045371830d115f92c16bf2b7444ac6ac9222d1e81fa624e740538cc3bac2bfe32a5a45d02f1de93dd82a9f23c51d3adde93483adf7b0ad18c2535d7a4cd390ec1b3a375152260e13cca7065560a47c1fc4d720594cc336a2368768b9bb5cedade36fa765d5a3aaab1ea302deed2b7eda8e70b27998b4d7d1c502496659acf1c44e87c1bd2bdc9e1974a562fb22a7edd3792567b59de9f70d564d39d75d2681fff7aefb81784c624e46c640dfc9122c101134b176c3

set_option maxHeartbeats 0 in
private theorem checked8001 :
    ∀ k : Nat, 8001 ≤ k → k < 10001 →
      ∃ y0 q, y0 < 3 ^ k ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ k * q ∧
        checkStep k (3 ^ k) y0 q = true := by
  exact runBlocks_sound 4 500 8001 (3^8001) startY8001 startQ8001 rfl
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem exists_hensel_checked {n : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 10000) :
    ∃ y0 q, y0 < 3 ^ n ∧ y0 % 3 = 1 ∧ 2 * y0 * y0 + 1 = 3 ^ n * q ∧
      checkStep n (3 ^ n) y0 q = true := by
  by_cases h1 : n < 2001
  · exact checked1 n hn1 h1
  by_cases h2 : n < 4001
  · exact checked2001 n (by omega) h2
  by_cases h3 : n < 6001
  · exact checked4001 n (by omega) h3
  by_cases h4 : n < 8001
  · exact checked6001 n (by omega) h4
  exact checked8001 n (by omega) (by omega)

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

end A402459.HenselCollapse10000

theorem OMA.solution : OMA.R_oeis_a402459_R3_H1_R1_H2_R2.H2 := by
  intro n x y hn hu he hx hy hh hd
  exact A402459.HenselCollapse10000.no_odd_hi_le_10000 hn hu he hx hy hh hd
