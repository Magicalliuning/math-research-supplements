import F03


namespace F03

variable {m : ℕ} {a : ℕ → ℕ}

theorem clock_ge (hm : 1 ≤ m) (n : ℕ) : n ≤ clock m n := by
  unfold clock
  exact le_trans (by simpa using Nat.mul_le_mul_right n hm : n ≤ m*n) (Nat.le_add_right ..)

theorem two (ha : Orbit m a) : a 2 = 0 := by
  rw [show 2=1+1 by rfl, ha.2 1 le_rfl, ha.1]
  simp

theorem restart (ha : Orbit m a) {i : ℕ} (hi : 1 ≤ i) (h : a i = 0) :
    a (i+1) = clock m i := by
  rw [ha.2 i hi, h]
  simp

/-- The most recent reset or nonunit subtraction before n. The intervening
    heights h+1,...,h+r are all coprime to the same candidate. -/
structure Previous (m : ℕ) (a : ℕ → ℕ) (n i d r : ℕ) : Prop where
  index : 2 ≤ i
  distance : n = i+1+r
  jump : Nat.gcd (a i) (clock m i) = d
  large : 1 < d
  height : a (i+1) = a n + r
  clear : ∀ j, 1 ≤ j → j ≤ r → Nat.gcd (a n+j) (clock m (n+a n)) = 1

theorem previous (hm : 1 ≤ m) (ha : Orbit m a) (n : ℕ) (hn : 3 ≤ n) :
    ∃ i d r, Previous m a n i d r := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨2, clock m 2, 0, le_rfl, rfl, by rw [two ha, Nat.gcd_zero_left],
      clock_ge hm 2, rfl, by intros; omega⟩
  | succ n hn ih =>
    let d := Nat.gcd (a n) (clock m n)
    by_cases h : 1 < d
    · exact ⟨n, d, 0, by omega, rfl, rfl, h, rfl, by intros; omega⟩
    have hp : 0 < a n := by
      by_contra! he
      have h0 : a n = 0 := by omega
      apply h
      simpa [d, h0] using (show 1 < clock m n from lt_of_lt_of_le (by omega) (clock_ge hm n))
    have hu : Nat.gcd (a n) (clock m (n+a n)) = 1 := by
      rw [← change_gcd]
      have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
      change d = 1
      omega
    have hs := step ha (by omega : 1 ≤ n) hp
    rw [hu] at hs
    obtain ⟨i,b,r,hb⟩ := ih
    refine ⟨i,b,r+1,hb.index,by have := hb.distance; omega,hb.jump,hb.large,
      by have := hb.height; omega,?_⟩
    intro j hj hjr
    rw [show n+1+a (n+1) = n+a n by omega]
    by_cases hj1 : j = 1
    · rwa [show a (n+1)+j = a n by omega]
    · rw [show a (n+1)+j = a n+(j-1) by omega]
      exact hb.clear _ (by omega) (by omega)

theorem Previous.wait_lt {n i d r p : ℕ} (h : Previous m a n i d r)
    (hp : 1 < p) (hd : p ∣ clock m (n+a n)) : r < p := by
  by_contra! he
  have hl := Nat.mod_lt (a n) (show 0 < p by omega)
  let j := p - a n % p
  have hx : a n + j = p * (a n / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div (a n) p
    omega
  have hdg := Nat.dvd_gcd (show p ∣ a n+j from ⟨_,hx⟩) hd
  rw [h.clear j (by omega) (by omega)] at hdg
  exact (ne_of_gt hp) (Nat.dvd_one.mp hdg)

theorem Previous.divides {n i d r : ℕ} (h : Previous m a n i d r) (ha : Orbit m a) :
    d ∣ a n+r ∧ d ∣ clock m i := by
  rw [← h.height, ← h.jump]
  refine ⟨?_, Nat.gcd_dvd_right ..⟩
  by_cases hz : a i = 0
  · rw [restart ha (by have := h.index; omega) hz]
    exact Nat.gcd_dvd_right ..
  · rw [step ha (by have := h.index; omega) (by omega), ← change_gcd]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl _)

/-- Normalize the current event by its gcd g. Every earlier event immediately
    preceding it has size d dividing the indicated linear expression. -/
theorem predecessor_bound {n i d r g A B : ℕ} (ha : Orbit m a)
    (h : Previous m a n i d r) (hm : 1 ≤ m)
    (hx : a n = g*A) (ht : clock m n = g*B) (hA : 0 < A) (hB : 0 < B) :
    let C := B+m*A
    d ∣ C*r + m*A ∧ r < C.minFac ∧ d+B ≤ C*C.minFac := by
  let C := B+m*A
  have hAm : 1 ≤ m*A := Nat.mul_pos hm hA
  have hc : 1 < C := by unfold C; omega
  have hT : clock m (n+a n) = g*C := by
    rw [clock_add, ht, hx]; unfold C; ring
  have hgap := h.wait_lt (Nat.minFac_prime (ne_of_gt hc)).one_lt
    (show C.minFac ∣ clock m (n+a n) by
      rw [hT]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd C) g)
  obtain ⟨hdx,hdt⟩ := h.divides ha
  have hdiff : B*(a n+r) = A*clock m i + (C*r+m*A) := by
    have ht' : clock m i + m*(1+r) = g*B := by
      rw [← clock_add, ← Nat.add_assoc, ← h.distance, ht]
    rw [hx]
    unfold C
    calc
      _ = A*(g*B) + B*r := by ring
      _ = A*(clock m i + m*(1+r)) + B*r := by rw [ht']
      _ = _ := by ring
  have hprod := dvd_mul_of_dvd_right hdx B
  rw [hdiff] at hprod
  have hd : d ∣ C*r + m*A := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdt A)).mpr hprod
  have hle := Nat.le_of_dvd (show 0 < C*r + m*A by omega) hd
  have hmul := Nat.mul_le_mul_left C (show r+1 ≤ C.minFac from hgap)
  change C*(r+1) ≤ C*C.minFac at hmul
  rw [Nat.mul_succ] at hmul
  refine ⟨hd, hgap, ?_⟩
  change d+B ≤ C*C.minFac
  have : C = B + m*A := rfl
  omega

#print axioms predecessor_bound
end F03
