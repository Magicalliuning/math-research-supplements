import HalfReturn
import Solution

/-!
# Complementary half-return chart (`p * j = w * (3^n + 1)`) for A402459 even lengths

Liuning Peng (@Magicalliuning), 29 December 2026.

The earlier `half-return-blocks`, `square-period`, and `coupled-returns` packages
parametrize even-length windows `2y² + 1 = 2x² + (3^n)²` assuming one factor
`p ∈ {y - x, y + x}` divides `w * (3^n - 1)`. This module supplies the exact
symmetric chart for `p * j = w * (3^n + 1)` (valid for all `n ≥ 2`), so every
theorem proved from `HalfRepeat.Data n (x^2) D a b` with `D ≤ 16*w^2` and
`D*y = b*3^n + a` holds on **either** side `3^n - 1` or `3^n + 1`.
-/
namespace HalfRepeat

/-- Complementary half-return parametrization for `p * j = w * (3^n + 1)`. -/
theorem one_coord_plus {n x y p q w j : ℕ} (hn : 2 ≤ n) (h : Sides x y p q)
    (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2) (hx : 2 * x ^ 2 < (3 ^ n) ^ 2)
    (hw : 0 < w) (h3 : ¬ 3 ∣ w) (hj : p * j = w * (3 ^ n + 1)) :
    ∃ D a b : ℤ, Data n (x ^ 2) D a b ∧ D ≤ 16 * (w : ℤ) ^ 2 ∧ D * y = b * 3 ^ n + a := by
  let H := (3 : ℕ) ^ n
  have hH : 9 ≤ H := (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have ht : 3 ∣ H := dvd_pow_self _ (by omega)
  change p * j = w * (H + 1) at hj
  have hp : 0 < j := by
    by_contra! hv
    rw [show j = 0 by omega, mul_zero] at hj
    have : 0 < w * (H + 1) := by positivity
    omega
  have hj3 : ¬ 3 ∣ j := by
    intro hv
    have h1 : 3 ∣ p * j := dvd_mul_of_dvd_right hv p
    rw [hj] at h1
    rcases Nat.prime_three.dvd_mul.mp h1 with h1 | h1
    · exact h3 h1
    · omega
  have hy : y < H := by
    change 2 * y ^ 2 + 1 = 2 * x ^ 2 + H ^ 2 at he
    change 2 * x ^ 2 < H ^ 2 at hx
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hx4 : 4 * x < 3 * H := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left hle 2
    change 2 * x ^ 2 < H ^ 2 at hx
    nlinarith only [hx, hsq]
  have hc := pair h he hx
  have h1 : 2 * p * q + 1 = H ^ 2 := hc.elim (fun a => a.1) (fun a => a.1)
  have h2 : p + q = 2 * y := hc.elim (fun a => a.2.1) (fun a => a.2.1)
  have hpos_p : 0 < p := by
    by_contra! hz; rw [show p = 0 by omega] at h1; nlinarith
  have hk : 2 * w * q = j * (H - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hpos_p
    have hfac : (H - 1) * (H + 1) = H ^ 2 - 1 := by
      rw [mul_comm]
      have := Nat.sq_sub_sq H 1
      simpa using this.symm
    have h2pq : 2 * p * q = (H - 1) * (H + 1) := by omega
    calc p * (2 * w * q) = w * (2 * p * q) := by ring
      _ = w * ((H - 1) * (H + 1)) := by rw [h2pq]
      _ = (w * (H + 1)) * (H - 1) := by ring
      _ = (p * j) * (H - 1) := by rw [hj]
      _ = p * (j * (H - 1)) := by ring
  have hq : q < 2 * (H - 1) := by
    have hq_le : q ≤ x + y := by
      rcases h with ⟨_, rfl⟩ | ⟨hsub, _⟩ <;> omega
    have h4q : 4 * q < 8 * (H - 1) := by omega
    omega
  have h4 : j < 4 * w := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (H - 1) hle
    have hlt := Nat.mul_lt_mul_of_pos_left hq hw
    linarith only [hk, hmul, hlt]
  let D := 4 * (w : ℤ) * j
  let a := 2 * (w : ℤ) ^ 2 - j ^ 2
  let b := (j : ℤ) ^ 2 + 2 * w ^ 2
  have hj' : (p : ℤ) * j = (w : ℤ) * ((H : ℤ) + 1) := by exact_mod_cast hj
  have hk' : 2 * (w : ℤ) * q = (j : ℤ) * ((H : ℤ) - 1) := by
    have hsub : ((H - 1 : ℕ) : ℤ) = (H : ℤ) - 1 := by omega
    rw [← hsub]; exact_mod_cast hk
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : b * H + a = D * y := by
    have hy' : (p : ℤ) + q = 2 * y := by exact_mod_cast h2
    unfold D a b
    linear_combination -2 * w * hj' - j * hk' + 2 * w * j * hy'
  have ha : -b < a := by unfold a b; linarith only [show 0 < (w : ℤ) ^ 2 by positivity]
  have hsb : b < D := by
    have hY : (y : ℤ) + 1 ≤ H := by omega
    by_contra! hle
    have hl : 0 ≤ (H : ℤ) - 1 := by omega
    linarith only [hd, ha, mul_le_mul_of_nonneg_left hY hD.le,
      mul_le_mul_of_nonneg_right hle hl]
  have hu : ¬ 3 ∣ D := by
    have hwd : ¬ 3 ∣ 4 * w * j := by
      intro hdiv
      rcases Nat.prime_three.dvd_mul.mp hdiv with ht1 | ht1
      · rcases Nat.prime_three.dvd_mul.mp ht1 with hv | hv <;> omega
      · omega
    unfold D; exact_mod_cast hwd
  have hb3 : 3 ∣ b := by
    have aux (z : ℕ) (hz : ¬ 3 ∣ z) : (z : ℤ) ^ 2 % 3 = 1 := by
      rw [sq, Int.mul_emod]
      rcases (show (z : ℤ) % 3 = 1 ∨ (z : ℤ) % 3 = 2 by omega) with h | h <;> rw [h] <;> decide
    have := aux w h3
    have := aux j hj3
    unfold b; omega
  have hs : a * (H : ℤ) + b = 2 * (w : ℤ) * (j : ℤ) * ((p : ℤ) - q) := by
    unfold a b
    linear_combination -2 * w * hj' + j * hk'
  refine ⟨D, a, b, ⟨hD, ⟨hb, hsb⟩, ?_, ?_, hu, hb3⟩, ?_, ?_⟩
  · unfold D a b; ring
  · push_cast
    have hh' : (3 : ℤ) ^ n = H := by unfold H; push_cast; rfl
    rw [hh', hs, mul_pow _ ((p : ℤ) - q)]
    have hi : ((p : ℤ) - q) ^ 2 = (2 * (x : ℤ)) ^ 2 := by
      rcases hc with h | h
      · rw [show (p : ℤ) - q = -(2 * (x : ℤ)) by linarith only [h.2.2], neg_sq]
      · rw [h.2.2]
    rw [hi]
    unfold D; ring
  · unfold D
    have ht' : (j : ℤ) ≤ 4 * w := by omega
    linarith only [mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg w)]
  · unfold H at hd; push_cast at hd; exact hd.symm

/-- Unified chart covering **both** `p ∣ w * (3^n - 1)` and `p ∣ w * (3^n + 1)`. -/
theorem one_coord_either {n x y p q w : ℕ} (hn : 2 ≤ n) (h : Sides x y p q)
    (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2) (hx : 2 * x ^ 2 < (3 ^ n) ^ 2)
    (hw : 0 < w) (h3 : ¬ 3 ∣ w) (hdiv : p ∣ w * (3 ^ n - 1) ∨ p ∣ w * (3 ^ n + 1)) :
    ∃ D a b : ℤ, Data n (x ^ 2) D a b ∧ D ≤ 16 * (w : ℤ) ^ 2 ∧ D * y = b * 3 ^ n + a := by
  rcases hdiv with hdiv | hdiv
  · obtain ⟨j, hj⟩ := hdiv
    have hge : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
    have hjeq : p * j + w = w * 3 ^ n := by
      have : w * (3 ^ n - 1) + w = w * 3 ^ n := by
        rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right w hge)
      omega
    exact one_coord (by omega) h he hx hw h3 hjeq
  · obtain ⟨j, hj⟩ := hdiv
    exact one_coord_plus hn h he hx hw h3 hj.symm

/-- Complementary half-return predicate on normalized factors `(y ± x) / gcd(x, y)`. -/
def PlusReturns (n x y : ℕ) : Prop :=
  (y - x) / Nat.gcd x y ∣ 3 ^ n + 1 ∨ (y + x) / Nat.gcd x y ∣ 3 ^ n + 1

/-- Either half-return (`3^n - 1` or `3^n + 1`). -/
def AnyReturns (n x y : ℕ) : Prop :=
  Returns n x y ∨ PlusReturns n x y

/-- Every even-length window produces a factor witness `w` with `p ∣ w*(3^n - 1)`
and a witness `w'` with `p ∣ w'*(3^n + 1)` via gcd with `3^n ± 1`. -/
theorem gcd_mix_bounds {n x y : ℕ} (hn : 2 ≤ n)
    (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2) :
    let g := Nat.gcd x y
    let p := (y - x) / g
    let wm := Nat.gcd p (3 ^ n + 1)
    let wp := Nat.gcd p (3 ^ n - 1)
    0 < g ∧ ¬ 3 ∣ g ∧ 0 < wm ∧ ¬ 3 ∣ wm ∧ 0 < wp ∧ ¬ 3 ∣ wp ∧
    (y - x) ∣ g * wm * (3 ^ n - 1) ∧ (y - x) ∣ g * wp * (3 ^ n + 1) := by
  have hH : 9 ≤ 3 ^ n := (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have hyx : x < y := by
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
  have hgd : g ∣ y - x := Nat.dvd_sub hb hd
  let p := (y - x) / g
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hg
  have hfac : 2 * g ^ 2 * (p * ((y + x) / g)) = (3 ^ n - 1) * (3 ^ n + 1) := by
    have hsq : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by
      have := Nat.sq_sub_sq y x; rw [mul_comm] at this; exact this.symm
    have h2yx : 2 * (y - x) * (y + x) = (3 ^ n) ^ 2 - 1 := by
      rw [mul_assoc, hsq]
      have : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hyx.le 2
      omega
    have hH2 : (3 ^ n - 1) * (3 ^ n + 1) = (3 ^ n) ^ 2 - 1 := by
      rw [mul_comm]
      have := Nat.sq_sub_sq (3 ^ n) 1; simpa using this.symm
    have hgy : g ∣ y + x := dvd_add hb hd
    rw [hH2, ← h2yx]
    calc 2 * g ^ 2 * (p * ((y + x) / g))
        = 2 * (g * p) * (g * ((y + x) / g)) := by ring
      _ = 2 * (y - x) * (y + x) := by rw [Nat.mul_div_cancel' hgd, Nat.mul_div_cancel' hgy]
  have hp_dvd_prod : p ∣ (3 ^ n - 1) * (3 ^ n + 1) :=
    ⟨2 * g ^ 2 * ((y + x) / g), by linarith only [hfac]⟩
  let wm := Nat.gcd p (3 ^ n + 1)
  let wp := Nat.gcd p (3 ^ n - 1)
  have hwm_pos : 0 < wm := Nat.gcd_pos_of_pos_left _ hp_pos
  have hwp_pos : 0 < wp := Nat.gcd_pos_of_pos_left _ hp_pos
  have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have h3wm : ¬ 3 ∣ wm := fun h => by
    have := h.trans (Nat.gcd_dvd_right _ _); omega
  have h3wp : ¬ 3 ∣ wp := fun h => by
    have := h.trans (Nat.gcd_dvd_right _ _); omega
  have div_split (u v : ℕ) (huv : p ∣ u * v) : p ∣ Nat.gcd p v * u := by
    let d := Nat.gcd p v
    have hdp : d ∣ p := Nat.gcd_dvd_left _ _
    have hdv : d ∣ v := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (p / d) (v / d) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hp_pos)
    have hred : p / d ∣ u * (v / d) := by
      obtain ⟨k, hk⟩ := huv
      refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left v hp_pos) ?_⟩
      calc d * (u * (v / d)) = u * (d * (v / d)) := by ring
        _ = u * v := by rw [Nat.mul_div_cancel' hdv]
        _ = p * k := hk
        _ = (d * (p / d)) * k := by rw [Nat.mul_div_cancel' hdp]
        _ = d * (p / d * k) := by ring
    have hpd : p / d ∣ u := hcop.dvd_of_dvd_mul_right hred
    obtain ⟨t, ht⟩ := hpd
    refine ⟨t, ?_⟩
    calc d * u = d * (p / d * t) := by rw [ht]
      _ = (d * (p / d)) * t := by ring
      _ = p * t := by rw [Nat.mul_div_cancel' hdp]
  have hdm : y - x ∣ g * wm * (3 ^ n - 1) := by
    have h1 := div_split (3 ^ n - 1) (3 ^ n + 1) hp_dvd_prod
    obtain ⟨t, ht⟩ := h1
    refine ⟨t, ?_⟩
    calc g * wm * (3 ^ n - 1) = g * (wm * (3 ^ n - 1)) := by ring
      _ = g * (p * t) := by rw [ht]
      _ = (g * p) * t := by ring
      _ = (y - x) * t := by rw [Nat.mul_div_cancel' hgd]
  have hdp : y - x ∣ g * wp * (3 ^ n + 1) := by
    have h1 := div_split (3 ^ n + 1) (3 ^ n - 1) (by rwa [mul_comm] at hp_dvd_prod)
    obtain ⟨t, ht⟩ := h1
    refine ⟨t, ?_⟩
    calc g * wp * (3 ^ n + 1) = g * (wp * (3 ^ n + 1)) := by ring
      _ = g * (p * t) := by rw [ht]
      _ = (g * p) * t := by ring
      _ = (y - x) * t := by rw [Nat.mul_div_cancel' hgd]
  exact ⟨hg, h3g, hwm_pos, h3wm, hwp_pos, h3wp, hdm, hdp⟩

end HalfRepeat
