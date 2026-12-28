import Mathlib

/- Standalone prelude. When joining the H2 proof, keep the shared definitions
   of repSum and rep_geom and start this section at pellStep. -/
private def repSum (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x ^ i

private theorem rep_geom (x n : ℕ) (hx : 1 ≤ x) :
    repSum x n * (x - 1) + 1 = x ^ n := by
  simpa only [repSum, Nat.sub_add_cancel hx] using geom_sum_mul_add (x - 1) n

/- A pair (x,y) denotes x√T + y√(T-1). We work entirely with integer
   coordinates. The step multiplies by (√T + √(T-1))². -/
private def pellStep (T : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2*T - 1)*z.1 + 2*(T-1)*z.2, 2*T*z.1 + (2*T - 1)*z.2)

private def pellCube (T : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * (T*z.1^2 + 3*(T-1)*z.2^2), z.2 * (3*T*z.1^2 + (T-1)*z.2^2))

private def pellOK (T : ℤ) (z : ℤ × ℤ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ T*z.1^2 - (T-1)*z.2^2 = 1

private theorem pell_step_ok {T : ℤ} (hT : 2 ≤ T) {z : ℤ × ℤ} (hz : pellOK T z) :
    pellOK T (pellStep T z) := by
  obtain ⟨hx, hy, he⟩ := hz
  have h₁ : 0 < 2*T - 1 := by omega
  have h₂ : 0 < 2*(T-1) := by omega
  have h₃ : 0 < 2*T := by omega
  refine ⟨Int.add_pos (Int.mul_pos h₁ hx) (Int.mul_pos h₂ hy),
    Int.add_pos (Int.mul_pos h₃ hx) (Int.mul_pos h₁ hy), ?_⟩
  refine Eq.trans ?_ he
  dsimp [pellStep]
  grind only

/- Writing d = y - x, the preceding pair is (a,d-a) with
   a*x = 1 + (T-1)*d². This identity gives both strict positivity bounds. -/
private theorem pell_descent {T x y : ℤ} (hT : 2 ≤ T) (h : pellOK T (x,y)) (hx : 1 < x) :
    ∃ a b : ℤ, a < x ∧ pellOK T (a,b) ∧ pellStep T (a,b) = (x,y) := by
  obtain ⟨_, hy, he⟩ := h
  change 0 < y at hy
  change T*x^2 - (T-1)*y^2 = 1 at he
  have hxy : x < y := by
    apply Int.lt_of_not_ge
    intro hle
    have hsq : y^2 ≤ x^2 := by
      have h := Int.mul_self_le_mul_self (show 0 ≤ y by omega) hle
      simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h
    have h₁ := Int.mul_nonneg (show 0 ≤ T-1 by omega) (Int.sub_nonneg_of_le hsq)
    have h₂ := Int.mul_self_le_mul_self (show 0 ≤ (2 : ℤ) by omega) (show 2 ≤ x by omega)
    grind only
  let d := y - x
  let a := x - 2*(T-1)*d
  have hd : 0 < d := Int.sub_pos_of_lt hxy
  have hd₁ : 0 < (T-1)*d := Int.mul_pos (by omega) hd
  have hd₂ : 0 < (T-1)*d^2 := Int.mul_pos (by omega) (Int.pow_pos hd)
  have hax : a*x = 1 + (T-1)*d^2 := by
    dsimp [a, d]
    grind only
  have ha : 0 < a := Int.pos_of_mul_pos_left (by omega) (by omega : 0 < x)
  have had : a < d := by
    have hlt : 2*(T-1)*d < x := Int.lt_of_sub_pos ha
    have hge : 1 ≤ (T-1)*d^2 := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hlt hd
    apply Int.lt_of_mul_lt_mul_right (a := x) _ (by omega)
    grind only
  refine ⟨a, d-a, ?_, ⟨ha, Int.sub_pos_of_lt had, ?_⟩, ?_⟩
  · dsimp [a]
    grind only
  · refine Eq.trans ?_ he
    dsimp [a, d]
    grind only
  · apply Prod.ext <;> dsimp [pellStep, a, d] <;> grind only

/- The three consecutive positions are just before, at, and just after a
   cube. Advancing past the last one advances the cube root by one step. -/
private def pellGroup (T : ℤ) (z : ℤ × ℤ) : Prop :=
  ∃ q, pellOK T q ∧ (pellStep T z = pellCube T q ∨
    z = pellCube T q ∨ z = pellStep T (pellCube T q))

private theorem pell_cube_step (T : ℤ) (q : ℤ × ℤ) :
    pellStep T (pellStep T (pellStep T (pellCube T q))) = pellCube T (pellStep T q) := by
  apply Prod.ext <;> dsimp [pellStep, pellCube] <;> grind only

private theorem pell_group_step {T : ℤ} (hT : 2 ≤ T) {z : ℤ × ℤ} (h : pellGroup T z) :
    pellGroup T (pellStep T z) := by
  obtain ⟨q, hq, h | h | h⟩ := h
  · exact ⟨q, hq, Or.inr (Or.inl h)⟩
  · exact ⟨q, hq, Or.inr (Or.inr (congrArg (pellStep T) h))⟩
  · exact ⟨pellStep T q, pell_step_ok hT hq, Or.inl (by rw [h, pell_cube_step])⟩

private theorem pell_group {T x y : ℤ} (hT : 2 ≤ T) (h : pellOK T (x,y)) :
    pellGroup T (x,y) := by
  induction hn : x.toNat using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    by_cases hx : 1 < x
    · obtain ⟨a, b, hlt, hab, hstep⟩ := pell_descent hT h hx
      have : pellGroup T (a,b) := ih a.toNat (by omega) hab rfl
      rw [← hstep]
      exact pell_group_step hT this
    · have hx₀ : 0 < x := h.1
      have hx₁ : x = 1 := by omega
      subst x
      have hy : 0 < y := h.2.1
      have he : T*1^2 - (T-1)*y^2 = 1 := h.2.2
      have hy₁ : y = 1 := by
        have hsq : y^2 = 1 := by
          apply Int.eq_of_mul_eq_mul_left (show T - 1 ≠ 0 by omega)
          grind only
        have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ y by omega)
        grind only
      subst y
      refine ⟨(1,1), h, Or.inl ?_⟩
      apply Prod.ext <;> dsimp [pellStep, pellCube] <;> grind only

private theorem pell_back_step (T : ℤ) (z : ℤ × ℤ) :
    (2*T-1)*(pellStep T z).1 - 2*(T-1)*(pellStep T z).2 = z.1 := by
  dsimp [pellStep]
  grind only

/- Modulo three the first coordinate of a cube vanishes. A solution with
   first coordinate divisible by three cannot be adjacent to such a cube,
   since its second coordinate is a unit modulo three. -/
private theorem pell_is_cube {T x y : ℤ} (hT : (3 : ℤ) ∣ T) (hx : (3 : ℤ) ∣ x)
    (he : T*x^2 - (T-1)*y^2 = 1) (hg : pellGroup T (x,y)) :
    ∃ q, pellOK T q ∧ (x,y) = pellCube T q := by
  obtain ⟨q, hq, h⟩ := hg
  have hc : (3 : ℤ) ∣ (pellCube T q).1 :=
    Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hT)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_refl 3))))
  have ha : (3 : ℤ) ∣ (2*T-1)*x := Int.dvd_mul_of_dvd_right hx
  have hb : ¬ (3 : ℤ) ∣ 2*(T-1)*y := by
    rw [Int.mul_assoc, Int.sub_mul, Int.one_mul]
    have hTy : (3 : ℤ) ∣ T*y := Int.dvd_mul_of_dvd_left hT
    intro hd
    have hy : (3 : ℤ) ∣ y := by omega
    have hy₂ : (3 : ℤ) ∣ y^2 := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right hy
    have hbad : (3 : ℤ) ∣ T*x^2 - (T-1)*y^2 :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_left hT) (Int.dvd_mul_of_dvd_right hy₂)
    rw [he] at hbad
    omega
  rcases h with h | h | h
  · have hl : (2*T-1)*x + 2*(T-1)*y = (pellCube T q).1 := congrArg Prod.fst h
    omega
  · exact ⟨q, hq, h⟩
  · have hr := pell_back_step T (pellCube T q)
    rw [← h] at hr
    change (2*T-1)*x - 2*(T-1)*y = (pellCube T q).1 at hr
    omega

private theorem pell_factor {T x y : ℤ} (hT : 2 ≤ T) (ht : (3 : ℤ) ∣ T)
    (hx : (3 : ℤ) ∣ x) (h : pellOK T (x,y)) :
    ∃ a : ℤ, 0 < a ∧ x = a * (4*T*a^2 - 3) := by
  obtain ⟨q, hq, he⟩ := pell_is_cube ht hx h.2.2 (pell_group hT h)
  refine ⟨q.1, hq.1, (congrArg Prod.fst he).trans ?_⟩
  dsimp [pellCube]
  have heq := hq.2.2
  exact congrArg (q.1 * ·) (by grind only)

/- If 4·3^l - 3 is itself a power of three with l positive, it is at least
   nine. Divisibility by nine forces l = 1. -/
private theorem pell_power_gap {l j : ℕ} (hl : 0 < l)
    (he : 4 * 3^l - 3 = 3^j) : l = 1 := by
  have h₁ := Nat.le_self_pow hl.ne' 3
  have hj : 2 ≤ j := by
    by_contra hlt
    have hj₁ : 3^j ≤ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd : 9 ∣ 3^j := Nat.pow_dvd_pow 3 hj
  by_contra hne
  have hd' : 9 ∣ 3^l := Nat.pow_dvd_pow 3 (show 2 ≤ l by omega)
  omega

private theorem pell_power_unique {b n a : ℕ} (hb : 0 < b)
    (he : 3^n = a * (4 * 3^b * a^2 - 3)) : b = 1 ∧ n = 2 := by
  have ha : a ∣ 3^n := ⟨_, he⟩
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ha
  rw [Nat.mul_assoc 4, ← Nat.pow_mul, ← Nat.pow_add] at he
  have hd : 4 * 3^(b+k*2) - 3 ∣ 3^n := by
    rw [he]
    exact Nat.dvd_mul_left _ _
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hl := pell_power_gap (by omega : 0 < b+k*2) hj
  have hk : k = 0 := by omega
  refine ⟨by omega, Nat.pow_right_injective (by decide : 2 ≤ 3) ?_⟩
  change 3^n = 3^2
  rw [he, hl, hk]
  decide

private theorem pell_cast_factor {b n : ℕ} {a : ℤ} (hb : 0 < b) (ha : 0 < a)
    (he : ((3^n : ℕ) : ℤ) = a * (4 * ((3^b : ℕ) : ℤ) * a^2 - 3)) :
    3^n = a.toNat * (4 * 3^b * a.toNat^2 - 3) := by
  have hge : 3 ≤ 4 * 3^b * a.toNat^2 := by
    have ht := Nat.le_self_pow hb.ne' 3
    have ha₂ : 1 ≤ a.toNat^2 := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul (show 3 ≤ 4 * 3^b by omega) ha₂
    omega
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, Int.natCast_sub hge, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_pow a.toNat 2, Int.toNat_of_nonneg (show 0 ≤ a by omega)]
  exact he

private theorem pell_square_odd {b m y : ℕ} (hb : 0 < b) (hm : 0 < m)
    (he : repSum (3^b) (2*m+1) = y^2) : b = 1 ∧ m = 2 := by
  let T := 3^b
  have ht : 3 ≤ T := Nat.le_self_pow hb.ne' 3
  have ht₁ : 1 ≤ T := by omega
  have hx : 0 < T^m := Nat.pow_pos ht₁
  have hg : y^2 * (T-1) + 1 = T * (T^m)^2 := by
    change repSum T (2*m+1) = y^2 at he
    have hg := rep_geom T (2*m+1) ht₁
    rw [he, Nat.pow_succ T (2*m), Nat.mul_comm 2 m, Nat.pow_mul, Nat.mul_comm ((T^m)^2)] at hg
    exact hg
  have hy : 0 < y := by
    have hge := Nat.mul_le_mul ht (show 1 ≤ (T^m)^2 from Nat.pow_pos hx)
    by_contra! hzero
    rw [show y = 0 by omega, Nat.zero_pow (by decide : 0 < 2), Nat.zero_mul] at hg
    omega
  have hs : pellOK (T : ℤ) (((T^m : ℕ) : ℤ), (y : ℤ)) := by
    refine ⟨by change 0 < ((T^m : ℕ) : ℤ); omega, by change 0 < (y : ℤ); omega, ?_⟩
    have hz := congrArg (fun k : ℕ => (k : ℤ)) hg
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub ht₁, Int.natCast_one,
      Int.natCast_pow] at hz
    rw [Int.mul_comm ((y : ℤ)^2)] at hz
    change (T : ℤ) * ((T^m : ℕ) : ℤ)^2 - ((T : ℤ)-1) * (y : ℤ)^2 = 1
    rw [Int.natCast_pow T m]
    omega
  have ht₃ : (3 : ℕ) ∣ T := Nat.pow_dvd_pow 3 (show 1 ≤ b from hb)
  have hx₃ : (3 : ℕ) ∣ T^m := Nat.dvd_trans ht₃
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow T (show 1 ≤ m from hm))
  obtain ⟨a, ha, hfac⟩ := pell_factor (by omega : 2 ≤ (T : ℤ))
    (Int.natCast_dvd_natCast.mpr ht₃) (Int.natCast_dvd_natCast.mpr hx₃) hs
  unfold T at hfac
  rw [← Nat.pow_mul] at hfac
  obtain ⟨hb₁, hn⟩ := pell_power_unique hb (pell_cast_factor hb ha hfac)
  rw [hb₁, Nat.one_mul] at hn
  exact ⟨hb₁, hn⟩

private theorem pell_rep_square {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (ho : Odd p) :
    (∃ y : ℕ, repSum (3^b) p = y^2) ↔ b = 1 ∧ p = 5 := by
  constructor
  · rintro ⟨y, he⟩
    obtain ⟨m, rfl⟩ := ho
    have := hp.two_le
    obtain ⟨hb₁, hm⟩ := pell_square_odd hb (by omega : 0 < m) he
    exact ⟨hb₁, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have h := rep_geom 3 5 (by decide)
    change repSum 3 5 * 2 + 1 = 243 at h
    exact ⟨11, by change repSum 3 5 = 121; omega⟩

private theorem no_rep_square {b p y : ℕ} (hb : 0 < b) (hp : p.Prime) (hp3 : p % 3 = 1)
    (he : repSum (3^b) p = y^2) : False := by
  have ho := hp.odd_of_ne_two (by omega)
  have hp₅ := ((pell_rep_square hb hp ho).mp ⟨y, he⟩).2
  omega
