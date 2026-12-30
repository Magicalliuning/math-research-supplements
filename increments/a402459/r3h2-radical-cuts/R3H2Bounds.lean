import Anti

/-!
# Uniform radical bounds for OEIS A402459 R3.H2 (even zero-carry branch)

Liuning Peng (@Magicalliuning), 29 December 2026.
Uses OpenAI's rational ABC (`OAI.NumberTheory.ABC`) via the pinned
`a402459-short-order-abc` / `palomar936` dependency on Lean 4.35.0-rc2.

In `oeis-a402459.R3.H2`, we have `2*x^2 + 4*u*3^n = (3^n)^2 + 2*u^2 + 1`
with `u^2 < 3^n ≤ 2*u^2 + 1`, `3 ∣ x`, and all ternary digits of both
`2*u - 1` and `3^n - 1 - u^2` in `{0, 1}`. Because `u^2 < 3^n` (half the
exponent of `x^2 < 3^(2n)`), applying the radical-cut engine to `u`
sharpens every length/valuation bound on `R3.H2` by a factor of 2, and
further yields a joint bound on `3^k * d^2 ∣ 2*u^2 + 1` and `t^2 ∣ u`.
-/
namespace R3H2Bounds

open OAI.NumberTheory.ABC ChordABC RadicalCut

/-- Exact hypothesis bundle of `oeis-a402459.R3.H2` (negating its conclusion). -/
structure Witness (n u x : ℕ) : Prop where
  hn : 2 ≤ n
  hu : 0 < u
  small_u : 10 * u < 3 ^ n
  h3x : 3 ∣ x
  usq_lt : u ^ 2 < 3 ^ n
  usq_lo : 3 ^ n ≤ 2 * u ^ 2 + 1
  digits_2u : ∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1
  digits_comp : ∀ i : ℕ, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1
  eq : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1

/-- Complement identity on a block of `W = 3^n - 1 - X`. -/
theorem block_comp {n X s r : ℕ} (hX : X < 3 ^ n) (hsr : s + r ≤ n) :
    block (3 ^ n - 1 - X) s r + block X s r + 1 = 3 ^ r := by
  have digit_sum (a b m : ℕ) (hab : a + b + 1 = 3 ^ m) (i : ℕ) (hi : i < m) :
      a / 3 ^ i % 3 + b / 3 ^ i % 3 = 2 := by
    induction m generalizing a b i with
    | zero => omega
    | succ m ih =>
      rw [pow_succ'] at hab
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact ih (a / 3) (b / 3) (by omega) i (by omega)
  have block_sum (a b s r : ℕ) (h : ∀ j, s ≤ j → j < s + r → a / 3 ^ j % 3 + b / 3 ^ j % 3 = 2) :
      block a s r + block b s r + 1 = 3 ^ r := by
    induction r generalizing s with
    | zero => simp [block, Nat.mod_one]
    | succ r ih =>
      have h0 := h s (by omega) (by omega)
      have hs1 := ih (s + 1) (fun j hj1 hj2 => h j (by omega) (by omega))
      unfold block at hs1 ⊢
      have split (z : ℕ) :
          z / 3 ^ s % 3 ^ (r + 1) = z / 3 ^ s % 3 + 3 * (z / 3 ^ (s + 1) % 3 ^ r) := by
        have hstep : z / 3 ^ s / 3 = z / 3 ^ (s + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        have hs := Nat.mod_add_div (z / 3 ^ s % (3 * 3 ^ r)) 3
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hstep, ← pow_succ'] at hs
        omega
      have hsplit_a := split a
      have hsplit_b := split b
      have hmod_a : a / 3 ^ s % 3 + b / 3 ^ s % 3 = 2 := h0
      rw [hsplit_a, hsplit_b, pow_succ' 3 r]
      omega
  exact block_sum (3 ^ n - 1 - X) X s r fun j _ hj2 =>
    digit_sum (3 ^ n - 1 - X) X n (by omega) j (by omega)

/-- In `R3.H2`, `3 ∤ u` since `3 ∣ x` forces `3 ∣ 2u² + 1`. -/
theorem not_dvd_u {n u x : ℕ} (hw : Witness n u x) : ¬ 3 ∣ u := by
  have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by have := hw.hn; omega)
  have hsq : 3 ∣ (3 ^ n) ^ 2 := dvd_pow h3n (by decide : 2 ≠ 0)
  have hx2 : 3 ∣ x ^ 2 := dvd_pow hw.h3x (by decide : 2 ≠ 0)
  have h1 : 3 ∣ 2 * x ^ 2 + 4 * u * 3 ^ n :=
    dvd_add (dvd_mul_of_dvd_right hx2 2) (dvd_mul_of_dvd_right h3n _)
  rw [hw.eq] at h1
  have h2 : 3 ∣ 2 * u ^ 2 + 1 := by
    rw [add_assoc] at h1
    exact (Nat.dvd_add_right hsq).mp h1
  intro hdu
  have h3 : 3 ∣ 2 * u ^ 2 := dvd_mul_of_dvd_right (dvd_pow hdu (by decide : 2 ≠ 0)) 2
  have : 3 ∣ 1 := (Nat.dvd_add_right h3).mp h2
  omega

/-- Every `3^k * d² ∣ 2u² + 1` and `t² ∣ u` satisfy
`(3^k * d * t)^(2m) < 3^((m + 2) * n)` uniformly for all `n > L₀(m)`. -/
theorem joint_divisor_bound (m : ℕ) (hm : 0 < m) :
    ∃ L₀ : ℕ, ∀ n u x k d t : ℕ, L₀ < n → Witness n u x →
      3 ^ k * d ^ 2 ∣ 2 * u ^ 2 + 1 → t ^ 2 ∣ u →
      (3 ^ k * d * t) ^ (2 * m) < 3 ^ ((m + 2) * n) := by
  obtain ⟨L₀, hP⟩ := primitive_bound m hm
  refine ⟨L₀, ?_⟩
  intro n u x k d t hn hw hcd ht2
  let c := 2 * u ^ 2 + 1
  have hpos_c : 0 < c := Nat.succ_pos _
  have hpos_a : 0 < 2 * u ^ 2 := Nat.mul_pos (by decide) (pow_pos hw.hu 2)
  have hc_le : c ≤ 2 * (3 ^ n) ^ 2 := by
    have h1 := hw.usq_lt
    have h2 : 3 ^ n ≤ (3 ^ n) ^ 2 := by
      have hp : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      nlinarith
    unfold c; omega
  have hprim := hP n (2 * u ^ 2) 1 c hn hpos_a (by decide) rfl hc_le
  rw [one_mul] at hprim
  obtain ⟨Q, hQ⟩ := hcd
  change c = 3 ^ k * d ^ 2 * Q at hQ
  obtain ⟨R, hR⟩ := ht2
  have hQpos : 0 < Q := Nat.pos_of_mul_pos_left (hQ ▸ hpos_c)
  have hRpos : 0 < R := Nat.pos_of_mul_pos_left (hR ▸ hw.hu)
  have hd_pos : 0 < d := by
    by_contra! hh; rw [show d = 0 by omega] at hQ; simp at hQ
  have ht_pos : 0 < t := by
    by_contra! hh; rw [show t = 0 by omega] at hR; simp at hR; exact absurd hR hw.hu.ne'
  have hrad_c : 3 ^ k * d * radical c ≤ 3 * c := by
    have hr1 : radical c ≤ 3 * d * Q := by
      rw [hQ]
      have h1 := radical_mul_le (by positivity : 3 ^ k * d ^ 2 ≠ 0) hQpos.ne'
      have h2 := radical_mul_le (by positivity : 3 ^ k ≠ 0) (by positivity : d ^ 2 ≠ 0)
      have h3 : radical (3 ^ k) ≤ 3 :=
        (radical_pow_le k).trans_eq (radical_prime Nat.prime_three)
      have h4 : radical (d ^ 2) ≤ d := (radical_pow_le 2).trans (radical_le_self hd_pos)
      have h5 : radical Q ≤ Q := radical_le_self hQpos
      calc radical (3 ^ k * d ^ 2 * Q)
          ≤ radical (3 ^ k * d ^ 2) * radical Q := h1
        _ ≤ (radical (3 ^ k) * radical (d ^ 2)) * radical Q := Nat.mul_le_mul_right _ h2
        _ ≤ (3 * d) * Q := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hmul := Nat.mul_le_mul_left (3 ^ k * d) hr1
    have hce : 3 ^ k * d * (3 * d * Q) = 3 * c := by rw [hQ]; ring
    linarith only [hmul, hce]
  have hrad_a : t * radical (2 * u ^ 2) ≤ 2 * u := by
    have hr1 : radical (2 * u ^ 2) ≤ 2 * t * R := by
      have h1 := radical_mul_le (by decide : (2 : ℕ) ≠ 0) (pow_pos hw.hu 2).ne'
      have h2 : radical 2 = 2 := radical_prime Nat.prime_two
      have h3 : radical (u ^ 2) ≤ radical u := radical_pow_le 2
      have h4 : radical u ≤ t * R := by
        rw [hR]
        exact (radical_mul_le (by positivity : t ^ 2 ≠ 0) hRpos.ne').trans
          (Nat.mul_le_mul ((radical_pow_le 2).trans (radical_le_self ht_pos))
            (radical_le_self hRpos))
      nlinarith only [h1, h2, h3, h4]
    have hmul := Nat.mul_le_mul_left t hr1
    have hue : t * (2 * t * R) = 2 * u := by rw [hR]; ring
    linarith only [hmul, hue]
  have hrad_ac : 3 ^ k * d * t * radical (2 * u ^ 2 * c) ≤ 6 * c * u := by
    have h1 := radical_mul_le hpos_a.ne' hpos_c.ne'
    have h2 := Nat.mul_le_mul_left (3 ^ k * d * t) h1
    have h3 := Nat.mul_le_mul hrad_c hrad_a
    linarith only [h2, h3]
  have hstep : (3 ^ k * d * t) ^ m < 3 ^ n * u ^ m := by
    have hh := Nat.mul_lt_mul_of_pos_right hprim (by positivity : 0 < (3 ^ k * d * t) ^ m)
    rw [← mul_pow, mul_assoc (3 ^ n), ← mul_pow, mul_comm (radical (2 * u ^ 2 * c))] at hh
    have hi := hh.trans_le (Nat.mul_le_mul_left (3 ^ n) (Nat.pow_le_pow_left hrad_ac m))
    have h6 : 6 * c * u ≤ 27 * c * u := by nlinarith
    have hi' := hi.trans_le (Nat.mul_le_mul_left (3 ^ n) (Nat.pow_le_pow_left h6 m))
    rw [show 27 * c * (3 ^ k * d * t) = (27 * c) * (3 ^ k * d * t) by ring,
      show 27 * c * u = (27 * c) * u by ring,
      mul_pow (27 * c), mul_pow (27 * c), mul_left_comm (3 ^ n)] at hi'
    exact Nat.lt_of_mul_lt_mul_left hi'
  have hsq := Nat.pow_lt_pow_left hstep (by decide : 2 ≠ 0)
  rw [← pow_mul (3 ^ k * d * t) m 2, mul_comm m 2,
    mul_pow (3 ^ n) (u ^ m) 2, ← pow_mul u m 2, mul_comm m 2, pow_mul u 2 m] at hsq
  have husq := Nat.pow_le_pow_left hw.usq_lt.le m
  have hfinal := hsq.trans_le (Nat.mul_le_mul_left ((3 ^ n) ^ 2) husq)
  rw [show ((3 ^ n) ^ 2) * (3 ^ n) ^ m = 3 ^ ((m + 2) * n) by
    rw [← pow_mul 3 n 2, ← pow_mul 3 n m, ← pow_add]; ring_nf] at hfinal
  exact hfinal

/-- For `m ≥ 2` and `n > L₀(m)`, `3^v ∣ x` forces `4mv < (m + 2)n`
(so `v₃(x) ≤ (1/4 + o(1))n = (1/8 + o(1))L`, twice as tight as the general bound). -/
theorem valuation_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ L₀ : ℕ, ∀ n u x v : ℕ, L₀ < n → Witness n u x → 3 ^ v ∣ x →
      4 * m * v < (m + 2) * n := by
  obtain ⟨L₀, hJ⟩ := joint_divisor_bound m (by omega)
  refine ⟨L₀, ?_⟩
  intro n u x v hn hw hv
  let k := min (2 * v) n
  have h3k : 3 ^ k ∣ 2 * u ^ 2 + 1 := by
    have h1 : 3 ^ (2 * v) ∣ 2 * x ^ 2 := by
      have : 3 ^ (2 * v) ∣ x ^ 2 := by rw [mul_comm 2 v, pow_mul]; exact pow_dvd_pow_of_dvd hv 2
      exact dvd_mul_of_dvd_right this 2
    have hk1 : 3 ^ k ∣ 2 * x ^ 2 := (pow_dvd_pow 3 (min_le_left _ _)).trans h1
    have hk2 : 3 ^ k ∣ 3 ^ n := pow_dvd_pow 3 (min_le_right _ _)
    have hk3 : 3 ^ k ∣ (3 ^ n) ^ 2 := hk2.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hk4 : 3 ^ k ∣ 4 * u * 3 ^ n := dvd_mul_of_dvd_right hk2 _
    have he := hw.eq
    have : 2 * u ^ 2 + 1 + (3 ^ n) ^ 2 = 2 * x ^ 2 + 4 * u * 3 ^ n := by linarith
    exact (Nat.dvd_add_left hk3).mp (by rw [this]; exact dvd_add hk1 hk4)
  have h := hJ n u x k 1 1 hn hw (by simpa using h3k) (by simp)
  simp only [mul_one, ← pow_mul] at h
  have hlt : k * (2 * m) < (m + 2) * n := by
    by_contra! hh
    exact h.not_ge (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hh)
  have hkn : k < n := by
    by_contra! hh
    have : n * (2 * m) ≤ k * (2 * m) := Nat.mul_le_mul_right _ hh
    nlinarith only [hm, this, hlt]
  have hkv : k = 2 * v := by unfold k at hkn ⊢; omega
  rw [hkv] at hlt
  linarith only [hlt]

/-- Joint bound coupling `3^v ∣ x`, a coprime square divisor `d² ∣ 2u² + 1`,
and a square divisor `t² ∣ u`. -/
theorem joint_x_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ L₀ : ℕ, ∀ n u x v d t : ℕ, L₀ < n → Witness n u x →
      3 ^ v ∣ x → ¬ 3 ∣ d → d ^ 2 ∣ 2 * u ^ 2 + 1 → t ^ 2 ∣ u →
      (3 ^ (2 * v) * d * t) ^ (2 * m) < 3 ^ ((m + 2) * n) := by
  obtain ⟨L₁, hV⟩ := valuation_bound m hm
  obtain ⟨L₂, hJ⟩ := joint_divisor_bound m (by omega)
  refine ⟨max L₁ L₂, ?_⟩
  intro n u x v d t hn hw hv hd3 hd2 ht2
  have hvn : 2 * v < n := by
    have := hV n u x v (by omega) hw hv
    nlinarith only [hm, this]
  have h3v : 3 ^ (2 * v) ∣ 2 * u ^ 2 + 1 := by
    have h1 : 3 ^ (2 * v) ∣ 2 * x ^ 2 := by
      have : 3 ^ (2 * v) ∣ x ^ 2 := by rw [mul_comm 2 v, pow_mul]; exact pow_dvd_pow_of_dvd hv 2
      exact dvd_mul_of_dvd_right this 2
    have h2 : 3 ^ (2 * v) ∣ 3 ^ n := pow_dvd_pow 3 hvn.le
    have h3 : 3 ^ (2 * v) ∣ (3 ^ n) ^ 2 := h2.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have h4 : 3 ^ (2 * v) ∣ 4 * u * 3 ^ n := dvd_mul_of_dvd_right h2 _
    have he := hw.eq
    have : 2 * u ^ 2 + 1 + (3 ^ n) ^ 2 = 2 * x ^ 2 + 4 * u * 3 ^ n := by linarith
    exact (Nat.dvd_add_left h3).mp (by rw [this]; exact dvd_add h1 h4)
  have hcop : Nat.Coprime (3 ^ (2 * v)) (d ^ 2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hd3).pow_left (2 * v)).pow_right 2
  exact hJ n u x (2 * v) d t (by omega) hw (hcop.mul_dvd_of_dvd_of_dvd h3v hd2) ht2

/-- Half-scale constant-run and equal/complementary block-pair bounds on
`W = 3^n - 1 - u²` in `oeis-a402459.R3.H2` (twice as tight as the general
`radical-cuts` bounds on `x²`). -/
theorem block_bounds (m : ℕ) (hm : 0 < m) :
    ∃ L₀ : ℕ, ∀ n u x : ℕ, L₀ < n → Witness n u x →
      (∀ s r, s + r ≤ n →
        (block (3 ^ n - 1 - u ^ 2) s r = 0 ∨ 2 * block (3 ^ n - 1 - u ^ 2) s r + 1 = 3 ^ r) →
        2 * m * r < (m + 2) * n) ∧
      (∀ i d r, 0 < d → 0 < r → i + d + r ≤ n →
        (block (3 ^ n - 1 - u ^ 2) i r = block (3 ^ n - 1 - u ^ 2) (i + d) r →
          2 * m * r < (m + 2) * n + 2 * m * d ∧ 4 * m * r + 2 * m * i < (3 * m + 2) * n) ∧
        (2 * (block (3 ^ n - 1 - u ^ 2) i r + block (3 ^ n - 1 - u ^ 2) (i + d) r) + 1 = 3 ^ r →
          2 * m * r < (m + 2) * n + 2 * m * (d + 1) ∧
          4 * m * r + 2 * m * i < (3 * m + 2) * n + 2 * m)) := by
  obtain ⟨L₀, hC⟩ := all_cuts m hm
  refine ⟨L₀, ?_⟩
  intro n u x hn hw
  have hc := hC n hn
  have hW := hw.digits_comp
  have husq := hw.usq_lt
  have hupos := hw.hu
  have hn3 : 3 ^ n = 3 * 3 ^ (n - 1) := by
    have := hw.hn
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hlo : 3 ^ (n - 1) ≤ u ^ 2 := by
    have h1 := hw.usq_lo
    omega
  constructor
  · intro s r hsr hrun
    have hcomp := block_comp husq hsr
    have heq := cut_eq (u ^ 2) s r
    rcases hrun with hz | h1
    · rw [hz, zero_add] at hcomp
      have hB : 0 < 3 ^ s - u ^ 2 % 3 ^ s ∧ 3 ^ s - u ^ 2 % 3 ^ s ≤ 3 ^ s := by
        have := Nat.mod_lt (u ^ 2) (by positivity : 0 < 3 ^ s); omega
      have hsig : Signed (u ^ 2 / 3 ^ (s + r) + 1) (3 ^ s - u ^ 2 % 3 ^ s) (s + r) 1 u :=
        .inr (by
          rw [one_mul, pow_add]
          rw [pow_add] at heq
          have hmod := Nat.mod_lt (u ^ 2) (by positivity : 0 < 3 ^ s)
          have hsub : u ^ 2 % 3 ^ s + (3 ^ s - u ^ 2 % 3 ^ s) = 3 ^ s := Nat.add_sub_cancel' hmod.le
          have hstep : 3 ^ s * block (u ^ 2) s r + 3 ^ s = 3 ^ s * 3 ^ r := by
            linarith only [congrArg (fun v => 3 ^ s * v) hcomp]
          have hmul : 3 ^ s * 3 ^ r * (u ^ 2 / (3 ^ s * 3 ^ r) + 1) =
              3 ^ s * 3 ^ r * (u ^ 2 / (3 ^ s * 3 ^ r)) + 3 ^ s * 3 ^ r := by ring
          linarith only [heq, hstep, hsub, hmul])
      simpa using hc.gap (by positivity) hB.1 hB.2 (by omega) (by decide : 0 < 1)
        (by have := hw.hn; exact Nat.one_le_pow _ _ (by decide)) hupos husq hsig
        (by decide : 1 ≤ 3 * 3 ^ 0) (by simp : 3 ^ 0 ∣ u)
    · have hbu : 2 * block (u ^ 2) s r + 1 = 3 ^ r := by omega
      let A := 2 * (u ^ 2 / 3 ^ (s + r)) + 1
      let P := 2 * (u ^ 2 % 3 ^ s)
      let S := 3 ^ s
      have hP : P < 2 * S := by
        unfold P S; have := Nat.mod_lt (u ^ 2) (by positivity : 0 < 3 ^ s); omega
      have hSodd : S % 2 = 1 := by unfold S; rw [Nat.pow_mod]; simp
      have hne : P ≠ S := by unfold P; omega
      have hrel : 2 * u ^ 2 + S = 3 ^ (s + r) * A + P := by
        unfold A P S
        rw [pow_add] at heq ⊢
        linarith only [heq, congrArg (fun v => 3 ^ s * v) hbu]
      have hsig : ∃ B, 0 < B ∧ B ≤ S ∧ Signed A B (s + r) 2 u := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨S - P, by omega, by omega, .inr (by
            have hsub : P + (S - P) = S := Nat.add_sub_cancel' hlt.le
            change 2 * u ^ 2 + (S - P) = 3 ^ (s + r) * A
            linarith only [hrel, hsub])⟩
        · exact ⟨P - S, by omega, by omega, .inl (by
            have hsub : S + (P - S) = P := Nat.add_sub_cancel' hgt.le
            change 3 ^ (s + r) * A + (P - S) = 2 * u ^ 2
            linarith only [hrel, hsub])⟩
      obtain ⟨B, hB1, hB2, hs⟩ := hsig
      have hq : 2 ≤ 3 ^ n := by
        have := hw.hn
        exact (by decide : 2 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) this)
      simpa using hc.gap (by unfold A; omega) hB1 hB2 (by omega) (by decide : 0 < 2)
        hq hupos husq hs (by decide : 2 ≤ 3 * 3 ^ 0) (by simp : 3 ^ 0 ∣ u)
  · intro i d r hd hr hle
    have hc1 := block_comp husq (show i + r ≤ n by omega)
    have hc2 := block_comp husq hle
    constructor
    · intro heq
      have hbu : block (u ^ 2) i r = block (u ^ 2) (i + d) r := by omega
      have hid : 3 ^ (i + d) ≤ u ^ 2 :=
        (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : i + d ≤ n - 1)).trans hlo
      have hgap : 2 * m * r < (m + 2) * n + 2 * m * d := by
        rcases difference rfl hd hid hbu with hdiv | ⟨A, B, hA, hB1, hB2, hs⟩
        · exfalso
          have h3 : 3 ∣ u ^ 2 := (dvd_pow_self 3 (by omega : i + d + r ≠ 0)).trans hdiv
          exact not_dvd_u hw (Nat.prime_three.dvd_of_dvd_pow h3)
        · have hqd : 1 < 3 ^ d := Nat.one_lt_pow hd.ne' (by decide)
          have hqle : 3 ^ d - 1 ≤ 3 ^ n :=
            (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hqD : 3 ^ d - 1 ≤ 3 * 3 ^ d := by omega
          simpa using hc.gap hA hB1 hB2 (by omega) (by omega) hqle hupos husq hs hqD
            (by simp : 3 ^ 0 ∣ u)
      refine ⟨hgap, ?_⟩
      have hu := Nat.mul_le_mul_left (2 * m) hle
      linarith only [hgap, hu]
    · intro hanti
      have hbu : 2 * (block (u ^ 2) i r + block (u ^ 2) (i + d) r) + 3 = 3 * 3 ^ r := by omega
      have hlow (k : ℕ) (hk : k ≤ n) : 3 ^ k ≤ 2 * (u ^ 2 % 3 ^ k) + 1 := by
        have aux (M j : ℕ) (hM : ∀ t, M / 3 ^ t % 3 ≤ 1) : 2 * (M % 3 ^ j) < 3 ^ j := by
          induction j generalizing M with
          | zero => simp [Nat.mod_one]
          | succ j ih =>
            have h0 := hM 0; rw [pow_zero, Nat.div_one] at h0
            have ht := ih (M / 3) (fun t => by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hM (t + 1))
            have hs := Nat.mod_add_div (M % (3 * 3 ^ j)) 3
            rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at hs
            rw [pow_succ']
            omega
        have h1 := aux (3 ^ n - 1 - u ^ 2) k hW
        have h2 : (3 ^ n - 1 - u ^ 2) % 3 ^ k + u ^ 2 % 3 ^ k + 1 = 3 ^ k := by
          have := block_comp husq (s := 0) (r := k) (by omega)
          simpa [block] using this
        omega
      have hf := cut_eq (u ^ 2) i r
      have hg := cut_eq (u ^ 2) (i + d) r
      let Q1 := u ^ 2 / 3 ^ (i + r)
      let Q2 := u ^ 2 / 3 ^ (i + d + r)
      let r1 := u ^ 2 % 3 ^ i
      let r2 := u ^ 2 % 3 ^ (i + d)
      let A := 2 * (Q1 + Q2) + 3
      let S := 3 ^ (i + d)
      let b := 2 * (3 ^ d * r1 + r2)
      have hrel : 2 * (3 ^ d + 1) * u ^ 2 + 3 * S = 3 ^ (i + d + r) * A + b := by
        have hp1 : 3 ^ (i + r) = 3 ^ i * 3 ^ r := pow_add 3 i r
        have hp2 : 3 ^ (i + d) = 3 ^ i * 3 ^ d := pow_add 3 i d
        have hp3 : 3 ^ (i + d + r) = 3 ^ i * 3 ^ d * 3 ^ r := by rw [pow_add, pow_add]
        have hf' : u ^ 2 = 3 ^ i * 3 ^ r * Q1 + 3 ^ i * block (u ^ 2) i r + r1 := by
          rw [← hp1]; exact hf
        have hg' : u ^ 2 = 3 ^ i * 3 ^ d * 3 ^ r * Q2 + 3 ^ i * 3 ^ d * block (u ^ 2) (i + d) r + r2 := by
          rw [← hp3, ← hp2]; exact hg
        dsimp [A, b, S]
        rw [hp2, hp3]
        linear_combination 2 * 3 ^ d * hf' + 2 * hg' + 3 ^ i * 3 ^ d * hbu
      have hSodd : (3 * S) % 2 = 1 := by
        unfold S; rw [Nat.mul_mod, Nat.pow_mod]; simp
      have hne : b ≠ 3 * S := by unfold b; omega
      have hbhi : b < 4 * S := by
        have h1 : r1 < 3 ^ i := Nat.mod_lt (u ^ 2) (by positivity : 0 < 3 ^ i)
        have h2 : r2 < S := Nat.mod_lt (u ^ 2) (by positivity : 0 < S)
        have h3 : 3 ^ d * r1 < S := by
          dsimp [S]; rw [pow_add, mul_comm (3 ^ i)]
          exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        dsimp [b]; linarith only [h2, h3]
      have hblo : S < b + 3 ^ d + 1 := by
        have h1 := hlow i (by omega)
        have h2 : S ≤ 2 * (u ^ 2 % S) + 1 := hlow (i + d) (by omega)
        have h3 : 3 ^ d * 3 ^ i = S := by unfold S; rw [pow_add, mul_comm]
        have h4 := Nat.mul_le_mul_left (3 ^ d) h1
        have hSpos : 0 < S := by unfold S; positivity
        change S < 2 * (3 ^ d * (u ^ 2 % 3 ^ i) + u ^ 2 % S) + 3 ^ d + 1
        linarith only [h2, h3, h4, hSpos]
      have hBbound : ∃ B, 0 < B ∧ B ≤ 3 ^ (i + d + 1) ∧
          Signed A B ((i + d + 1) + (r - 1)) (2 * (3 ^ d + 1)) u := by
        have hpow : (i + d + 1) + (r - 1) = i + d + r := by omega
        have h3S : 3 ^ (i + d + 1) = 3 * S := by unfold S; rw [pow_succ']
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨3 * S - b, by omega, by rw [h3S]; exact Nat.sub_le _ _, .inr (by rw [hpow]; omega)⟩
        · exact ⟨b - 3 * S, by omega, by omega, .inl (by rw [hpow]; omega)⟩
      obtain ⟨B, hB1, hB2, hs⟩ := hBbound
      have hqD : 2 * (3 ^ d + 1) ≤ 3 * 3 ^ d := by
        have : 3 ≤ 3 ^ d := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hd
        omega
      have hqle : 2 * (3 ^ d + 1) ≤ 3 ^ n :=
        hqD.trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
      have hgap := hc.gap (by unfold A; omega) hB1 hB2 (by omega) (by positivity)
        hqle hupos husq hs hqD (by simp : 3 ^ 0 ∣ u)
      have hgap' : 2 * m * r < (m + 2) * n + 2 * m * (d + 1) := by
        rw [add_zero] at hgap
        have hrr : r = (r - 1) + 1 := by omega
        rw [hrr]
        linarith only [hgap]
      refine ⟨hgap', ?_⟩
      have hu := Nat.mul_le_mul_left (2 * m) hle
      linarith only [hgap', hu]

end R3H2Bounds
