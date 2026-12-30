import PlusChart
import Joint
import Macroscopic

namespace HalfRepeat
open TernaryGap

/-- Unified signed-return width bound valid for **both** `p ∣ w*(3^n - 1)`
and `p ∣ w*(3^n + 1)`. -/
theorem factor_width_either {x y n t p q w : ℕ} {E r : ℤ}
    (hn : 3 ≤ n) (ht : 0 < t) (hp : Sides x y p q)
    (hw : SFAWindow (2 * n) x y) (hc : Legal n (x ^ 2))
    (hpos : 0 < w) (h3 : ¬ 3 ∣ w)
    (hdiv : p ∣ w * (3 ^ n - 1) ∨ p ∣ w * (3 ^ n + 1)) (hr : Near y t E r) :
    2 * t ≤ n ∧ (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * w ^ 2) ∧
      3 ^ t < 16 * w ^ 2 ∧ (3 * t ≤ n → 3 ^ t < 4 * w) := by
  obtain ⟨he, hx, hlo⟩ := hw
  rw [mul_comm 2 n, pow_mul] at he hx hlo
  obtain ⟨D, a, b, hf, hd, hy⟩ := one_coord_either (by omega) hp he hx hpos h3 hdiv
  have hy' : 1 < y := by
    have hh : 3 ≤ (3 : ℕ) ^ n := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 1 ≤ n)
    by_contra! hh'
    nlinarith
  have hyh : y < 3 ^ n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hm := near_precision ht hr hy' hyh
  have hb := joint_gap hf hn ht hlo he hc hy hr
  have hu : (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * w ^ 2) := by
    exact_mod_cast hb.trans_le (mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℤ) ≤ 3 ^ t))
  refine ⟨hm, hu, ?_, ?_⟩
  · have hh := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : t + t ≤ min n (3 * t))).trans_lt hu
    rw [pow_add] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  · intro h
    rw [min_eq_right h, show 3 * t = t + t * 2 by omega, pow_add, pow_mul] at hu
    have := Nat.lt_of_mul_lt_mul_left hu
    nlinarith

/-- Unconditional signed-return width bound on **every** even-length window,
parameterized by the mixing defect `W = g * min(gcd(p, 3^n + 1), gcd(p, 3^n - 1))`
where `g = gcd(x, y)` and `p = (y - x) / g`. -/
theorem mix_width_bound {x y n t : ℕ} {E r : ℤ}
    (hn : 3 ≤ n) (ht : 0 < t) (hw : SFAWindow (2 * n) x y) (hc : Legal n (x ^ 2))
    (hr : Near y t E r) :
    let g := Nat.gcd x y
    let p := (y - x) / g
    let W := g * min (Nat.gcd p (3 ^ n + 1)) (Nat.gcd p (3 ^ n - 1))
    2 * t ≤ n ∧ (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * W ^ 2) ∧
      3 ^ t < 16 * W ^ 2 ∧ (3 * t ≤ n → 3 ^ t < 4 * W) := by
  have he := hw.1
  rw [mul_comm 2 n, pow_mul] at he
  obtain ⟨hg, h3g, hwm, h3wm, hwp, h3wp, hdm, hdp⟩ := gcd_mix_bounds (by omega) he
  have hyx : x < y := by
    have ht' : 1 < 3 ^ n := Nat.one_lt_pow (by omega) (by decide)
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have hsides : Sides x y (y - x) (y + x) := Or.inl ⟨Nat.sub_add_cancel hyx.le, rfl⟩
  let g := Nat.gcd x y
  let p := (y - x) / g
  let wm := Nat.gcd p (3 ^ n + 1)
  let wp := Nat.gcd p (3 ^ n - 1)
  by_cases hle : wm ≤ wp
  · have hW : g * min wm wp = g * wm := by rw [min_eq_left hle]
    change 2 * t ≤ n ∧ (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * (g * min wm wp) ^ 2) ∧
      3 ^ t < 16 * (g * min wm wp) ^ 2 ∧ (3 * t ≤ n → 3 ^ t < 4 * (g * min wm wp))
    rw [hW]
    exact factor_width_either hn ht hsides hw hc (Nat.mul_pos hg hwm)
      (fun h => (Nat.prime_three.dvd_mul.mp h).elim h3g h3wm) (.inl hdm) hr
  · have hW : g * min wm wp = g * wp := by rw [min_eq_right (le_of_not_ge hle)]
    change 2 * t ≤ n ∧ (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * (g * min wm wp) ^ 2) ∧
      3 ^ t < 16 * (g * min wm wp) ^ 2 ∧ (3 * t ≤ n → 3 ^ t < 4 * (g * min wm wp))
    rw [hW]
    exact factor_width_either hn ht hsides hw hc (Nat.mul_pos hg hwp)
      (fun h => (Nat.prime_three.dvd_mul.mp h).elim h3g h3wp) (.inr hdp) hr

/-- Normalized gcd version covering **both** `Returns` (`3^n - 1`) and
`PlusReturns` (`3^n + 1`). -/
theorem gcd_width_any {x y n t : ℕ} {E r : ℤ}
    (hn : 3 ≤ n) (ht : 0 < t) (hw : SFAWindow (2 * n) x y) (hc : Legal n (x ^ 2))
    (hs : AnyReturns n x y) (hr : Near y t E r) :
    2 * t ≤ n ∧ (3 : ℕ) ^ (min n (3 * t)) < 3 ^ t * (16 * (Nat.gcd x y) ^ 2) ∧
      3 ^ t < 16 * (Nat.gcd x y) ^ 2 ∧ (3 * t ≤ n → 3 ^ t < 4 * Nat.gcd x y) := by
  have he := hw.1
  rw [mul_comm 2 n, pow_mul] at he
  have hy : x < y := by
    have ht' : 1 < 3 ^ n := Nat.one_lt_pow (by omega) (by decide)
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  let g := Nat.gcd x y
  have hd : g ∣ x := Nat.gcd_dvd_left _ _
  have hb : g ∣ y := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h3g : ¬ 3 ∣ g := by
    intro h
    have h1 := dvd_pow (h.trans hd) (by decide : 2 ≠ 0)
    have h2 := dvd_pow (h.trans hb) (by decide : 2 ≠ 0)
    have h3 := dvd_pow (dvd_pow_self 3 (by omega : n ≠ 0)) (by decide : 2 ≠ 0)
    omega
  have lift (p M : ℕ) (hgp : g ∣ p) (hdiv : p / g ∣ M) : p ∣ g * M := by
    obtain ⟨j, hj⟩ := hdiv
    refine ⟨j, ?_⟩
    calc g * M = g * (p / g * j) := by rw [hj]
      _ = (g * (p / g)) * j := by ring
      _ = p * j := by rw [Nat.mul_div_cancel' hgp]
  rcases hs with hs | hs
  · rcases hs with hs | hs
    · exact factor_width_either hn ht (.inl ⟨Nat.sub_add_cancel hy.le, rfl⟩) hw hc hg h3g
        (.inl (lift _ _ (Nat.dvd_sub hb hd) hs)) hr
    · exact factor_width_either hn ht (.inr ⟨Nat.sub_add_cancel hy.le, rfl⟩) hw hc hg h3g
        (.inl (lift _ _ (dvd_add hb hd) hs)) hr
  · rcases hs with hs | hs
    · exact factor_width_either hn ht (.inl ⟨Nat.sub_add_cancel hy.le, rfl⟩) hw hc hg h3g
        (.inr (lift _ _ (Nat.dvd_sub hb hd) hs)) hr
    · exact factor_width_either hn ht (.inr ⟨Nat.sub_add_cancel hy.le, rfl⟩) hw hc hg h3g
        (.inr (lift _ _ (dvd_add hb hd) hs)) hr

/-- Asymptotic `o(n)` vanishing of signed root returns under `AnyReturns`. -/
theorem vanishing_any (K : ℕ) (hK : 0 < K) :
    ∃ C : ℕ, ∀ n x y t : ℕ, C < 2 * n → SFAWindow (2 * n) x y →
      Legal n (x ^ 2) → AnyReturns n x y → 2 * n ≤ t * K → ∀ E r : ℤ, ¬ Near y t E r := by
  obtain ⟨C, hC⟩ := ((A402459ABC.a402459_exp_gcd_finite K (16 ^ K) hK).image Prod.fst).bddAbove
  refine ⟨max C 5, ?_⟩
  intro n x y t hl hw hc hs hk E r hr
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, zero_mul] at hk
    omega
  have hd := (gcd_width_any (by omega) ht hw hc hs hr).2.2.1
  have hu := Nat.pow_le_pow_left hd.le K
  rw [mul_pow, ← pow_mul 3, ← pow_mul (Nat.gcd x y)] at hu
  have hh := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hk).trans hu
  exact (show C < 2 * n by omega).not_ge (hC ⟨(2 * n, x, y), ⟨hw, hh⟩, rfl⟩)

/-- Equal-block repetition bound on the complementary `3^n + 1` branch
(and unconditionally via `W`). -/
theorem finite_scale_plus {n x y p q w l i s : ℕ}
    (hn : 2 ≤ n) (hh : Sides x y p q) (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2)
    (hx : 2 * x ^ 2 < (3 ^ n) ^ 2) (hw : 0 < w) (h3 : ¬ 3 ∣ w)
    (hdiv : p ∣ w * (3 ^ n - 1) ∨ p ∣ w * (3 ^ n + 1))
    (hd : Legal n (x ^ 2)) (hl : 0 < l) (hi : i < s) (hs : s + l ≤ 2 * n)
    (heq : chunk (x ^ 2) i l = chunk (x ^ 2) s l) :
    3 ^ l < 2048 ^ 3 * w ^ 12 := by
  obtain ⟨D, a, b, h, hD, _⟩ := one_coord_either hn hh he hx hw h3 hdiv
  have h1 := repeat_bound h hd hl hi hs heq
  have h2 : D ^ 2 ≤ (16 * (w : ℤ) ^ 2) ^ 2 := pow_le_pow_left₀ h.pos.le hD 2
  have h3' := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * D ^ 2)
    (mul_le_mul_of_nonneg_left h2 (by decide : (0 : ℤ) ≤ 8)) 3
  have hf : (3 : ℤ) ^ l < 2048 ^ 3 * (w : ℤ) ^ 12 :=
    h1.trans_le (h3'.trans_eq (by ring))
  exact_mod_cast hf

end HalfRepeat
