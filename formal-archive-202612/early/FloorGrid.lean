import OMAStatements.S_mo_487180

open OMA.S_mo_487180

namespace FloorSumResearch

/-- Rounding a nonnegative argument down to the common grid preserves each summand. -/
private theorem grid_summand (n D : ℕ) (hD : 0 < D) (hn : n ∣ D) (x : ℝ) (hx : 0 ≤ x) :
    ⌊(n : ℝ) * ((⌊(D : ℝ) * x⌋₊ : ℝ) / D)⌋ = ⌊(n : ℝ) * x⌋ := by
  obtain ⟨q, hq⟩ := hn
  have hn0 : n ≠ 0 := by intro h; simp [h, hq] at hD
  have hq0 : q ≠ 0 := by intro h; simp [h, hq] at hD
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have fac : (D : ℝ) = n * q := by exact_mod_cast hq
  have cancel (z : ℝ) : (n : ℝ) * (z / D) = z / q := by rw [fac]; field_simp
  have mul_eq : (n : ℝ) * x = (D * x) / q := by rw [fac]; field_simp
  rw [cancel, mul_eq, Int.floor_div_natCast, Int.floor_div_natCast, Int.floor_natCast]
  rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg D) hx)]

/-- A floor sum is constant on every half-open cell of the common denominator grid. -/
theorem floorSum_grid (ns : List ℕ) (D : ℕ) (hD : 0 < D) (hdiv : ∀ n ∈ ns, n ∣ D)
    (x : ℝ) (hx : 0 ≤ x) :
    floorSum ns ((⌊(D : ℝ) * x⌋₊ : ℝ) / D) = floorSum ns x := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change ⌊(n : ℝ) * _⌋ + floorSum ns _ = ⌊(n : ℝ) * x⌋ + floorSum ns x
    rw [grid_summand n D hD (hdiv n (by simp)) x hx,
      ih (fun k hk => hdiv k (List.mem_cons_of_mem _ hk))]

private theorem grid_zero (ns : List ℕ) : floorSum ns 0 = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change ⌊(n : ℝ) * 0⌋ + floorSum ns 0 = 0
    simp [ih]

/-- Every strict minimum at a positive real argument is realized by the same function at
a positive grid point. The first cell requires the singleton case, since all floor sums
vanish there. The numerator is bounded in terms of the original argument. -/
theorem positive_grid_minimum (S : Finset (ℝ → ℤ)) (D : ℕ) (hD : 0 < D)
    (hrep : ∀ g ∈ S, ∃ ns : List ℕ, (∀ n ∈ ns, n ∣ D) ∧ g = floorSum ns)
    (x : ℝ) (hx : 0 < x) (f : ℝ → ℤ) (hf : f ∈ S)
    (hmin : ∀ g ∈ S, g ≠ f → f x < g x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ max 1 ⌊(D : ℝ) * x⌋₊ ∧
      ∀ g ∈ S, g ≠ f → f ((k : ℝ) / D) < g ((k : ℝ) / D) := by
  classical
  let k : ℕ := ⌊(D : ℝ) * x⌋₊
  have vals (g : ℝ → ℤ) (hg : g ∈ S) : g ((k : ℝ) / D) = g x := by
    obtain ⟨ns, hn, rfl⟩ := hrep g hg
    exact floorSum_grid ns D hD hn x hx.le
  by_cases hk : k = 0
  · have hz (g : ℝ → ℤ) (hg : g ∈ S) : g x = 0 := by
      have eq := vals g hg
      obtain ⟨ns, hn, rfl⟩ := hrep g hg
      simpa [hk, grid_zero] using eq.symm
    refine ⟨1, by decide, le_max_left _ _, ?_⟩
    intro g hg hne
    have h := hmin g hg hne
    rw [hz f hf, hz g hg] at h
    exact False.elim (lt_irrefl _ h)
  · refine ⟨k, Nat.pos_of_ne_zero hk, le_max_right _ _, ?_⟩
    intro g hg hne
    rw [vals f hf, vals g hg]
    exact hmin g hg hne

#print axioms floorSum_grid
#print axioms positive_grid_minimum


/-- On the first unit interval the height of a floor sum lies between zero and its slope. -/
private theorem grid_height (ns : List ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ floorSum ns t ∧ floorSum ns t ≤ (ns.sum : ℤ) := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have hl : 0 ≤ ⌊(n : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) ht)
    have hu : ⌊(n : ℝ) * t⌋ ≤ (n : ℤ) := by
      simpa using Int.floor_mono (show (n : ℝ) * t ≤ n from
        (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n)).trans_eq (mul_one _))
    change 0 ≤ ⌊(n : ℝ) * t⌋ + floorSum ns t ∧
      ⌊(n : ℝ) * t⌋ + floorSum ns t ≤ (((n :: ns).sum : ℕ) : ℤ)
    rw [List.sum_cons, Nat.cast_add]
    exact ⟨add_nonneg hl ih.1, add_le_add hu ih.2⟩

private theorem grid_shift (ns : List ℕ) (t : ℝ) (j : ℤ) :
    floorSum ns (t + j) = floorSum ns t + (ns.sum : ℤ) * j := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have hn : (n : ℝ) * (t + j) = n * t + ((n : ℤ) * j : ℤ) := by push_cast; ring
    change ⌊(n : ℝ) * (t + j)⌋ + floorSum ns (t + j) =
      ⌊(n : ℝ) * t⌋ + floorSum ns t + (((n :: ns).sum : ℕ) : ℤ) * j
    rw [hn, Int.floor_add_intCast, ih, List.sum_cons, Nat.cast_add]
    ring

/-- At a fixed fractional part, every order comparison beyond period B+1 is
already present at period B+1. Distinct integer slopes differ by at least one. -/
private theorem grid_clip (u v p q B j : ℤ) (hu : 0 ≤ u) (hu' : u ≤ B)
    (hv : 0 ≤ v) (hv' : v ≤ B) (hj : B + 1 ≤ j) (h : u + p*j < v + q*j) :
    u + p*(B+1) < v + q*(B+1) := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have hstep := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ q-p by omega)
        (show 0 ≤ B+1 by omega)
    nlinarith
  · subst q
    linarith
  · have hstep := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ p-q by omega)
        (show 0 ≤ j by omega)
    nlinarith

/-- The positive grid search is finite using only the data of the family. If B bounds
the sum of the coefficients of each list, then checking k=1,…,D(B+2) suffices. -/
theorem bounded_grid_minimum (S : Finset (ℝ → ℤ)) (D B : ℕ) (hD : 0 < D)
    (hrep : ∀ g ∈ S, ∃ ns : List ℕ, (∀ n ∈ ns, n ∣ D) ∧ ns.sum ≤ B ∧ g = floorSum ns)
    (x : ℝ) (hx : 0 < x) (f : ℝ → ℤ) (hf : f ∈ S)
    (hmin : ∀ g ∈ S, g ≠ f → f x < g x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ D * (B+2) ∧
      ∀ g ∈ S, g ≠ f → f ((k : ℝ) / D) < g ((k : ℝ) / D) := by
  classical
  have grid (t : ℝ) (ht : 0 < t) (ht' : t < (B : ℝ) + 2)
      (h : ∀ g ∈ S, g ≠ f → f t < g t) :
      ∃ k : ℕ, 0 < k ∧ k ≤ D*(B+2) ∧
        ∀ g ∈ S, g ≠ f → f ((k : ℝ) / D) < g ((k : ℝ) / D) := by
    have hreps (g) (hg : g ∈ S) := hrep g hg
    obtain ⟨k, hk, hbound, hmins⟩ := positive_grid_minimum S D hD
      (fun g hg => by obtain ⟨ns, hn, _, he⟩ := hreps g hg; exact ⟨ns, hn, he⟩)
      t ht f hf h
    refine ⟨k, hk, hbound.trans (max_le ?_ ?_), hmins⟩
    · have hpos : 0 < D*(B+2) := Nat.mul_pos hD (by omega)
      omega
    · apply Nat.floor_le_of_le
      push_cast
      exact mul_le_mul_of_nonneg_left ht'.le (Nat.cast_nonneg D)
  by_cases hsmall : x < (B : ℝ)+2
  · exact grid x hx hsmall hmin
  let r := Int.fract x
  have hr : 0 ≤ r := Int.fract_nonneg _
  have hr' : r < 1 := Int.fract_lt_one _
  let j : ℤ := (B : ℤ)+1
  have hj : (B : ℤ)+1 ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have heval (ns : List ℕ) : floorSum ns x = floorSum ns r + (ns.sum : ℤ) * ⌊x⌋ := by
    simpa only [r, Int.fract_add_floor] using grid_shift ns (Int.fract x) ⌊x⌋
  apply grid (r + j) (by dsimp [j]; push_cast; positivity) (by dsimp [j]; push_cast; linarith)
  intro g hg hgf
  obtain ⟨a, _, ha, hfa⟩ := hrep f hf
  obtain ⟨b, _, hb, hgb⟩ := hrep g hg
  have orig := hmin g hg hgf
  rw [hfa, hgb, heval, heval] at orig
  rw [hfa, hgb, grid_shift, grid_shift]
  have ab := grid_height a r hr hr'.le
  have bb := grid_height b r hr hr'.le
  exact grid_clip _ _ _ _ _ _ ab.1 (ab.2.trans (by exact_mod_cast ha))
    bb.1 (bb.2.trans (by exact_mod_cast hb)) hj orig

#print axioms bounded_grid_minimum

/-- Integer arithmetic computes every value used by the finite grid search. -/
def gridValue (ns : List ℕ) (k D : ℕ) : ℕ :=
  (ns.map (fun n => n*k/D)).sum

theorem floorSum_gridValue (ns : List ℕ) (k D : ℕ) :
    floorSum ns ((k : ℝ) / D) = (gridValue ns k D : ℤ) := by
  have summand (n : ℕ) : ⌊(n : ℝ) * (k / D)⌋ = ((n*k/D : ℕ) : ℤ) := by
    have he : (n : ℝ) * (k / D) = ((n*k : ℕ) : ℝ) / D := by push_cast; ring
    rw [he, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change ⌊(n : ℝ) * (k / D)⌋ + floorSum ns _ = (((n*k/D + gridValue ns k D : ℕ)) : ℤ)
    rw [summand, ih, Nat.cast_add]

#print axioms floorSum_gridValue

end FloorSumResearch
