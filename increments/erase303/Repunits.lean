import SharpLength
/-!
# Unconditional Appearance of All Decimal Repunits and Periodic-Ray Families in OEIS A303462

Uses iterated lifting (`Lift.lift`) combined with `Suffix.every_suffix` and the
logarithmic length bound (`SharpLength.term_len_le_two_log10`) to prove unconditionally
that explicit infinite families of positive integers appear in OEIS A303462:

* `periodic_ray_parity_attained`: for any odd period `p ≥ 1`, any nonzero period-`p`
  digit cycle `v`, and any two families `m₀, m₁ : Fin p → Fin p → ℕ` matching the
  `2`-decimated rays `v(((p+1)/2)^j * (φ + t/2))` on even (resp. odd) digit indices,
  at least one `m₀ j φ` or `m₁ j φ` appears in OEIS A303462.
* `either_even_or_odd_const_attained`: for every nonzero digit `c ∈ {1..9}`, either
  **every** positive integer whose even-indexed decimal digits are all `c` appears in
  OEIS A303462, or **every** positive integer whose odd-indexed decimal digits are all
  `c` appears in OEIS A303462.
* `repunit_word_attained` & `repunit_attained`: **every** decimal repunit
  `c * (10^d - 1) / 9` (`1 ≤ c ≤ 9`, `d ≥ 1`) appears unconditionally in OEIS A303462.
* `single_digit_attained`: every single-digit positive integer `1..9` appears in A303462.
* `periodic_doubled_orbit_attained`: for every odd `p ≥ 1`, every nonzero cycle `v` of
  period `p`, and every length `d ≥ 1`, at least one of the `≤ p^2` doubled-digit
  numbers with word `t ↦ v(((p+1)/2)^j * (φ + t/2))` appears in OEIS A303462.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

private theorem periodic_mod_eq {p : ℕ} (v : ℕ → ℕ) (hper : ∀ t, v (t + p) = v t)
    (_hp : 0 < p) (t : ℕ) : v (t % p) = v t := by
  have hmul : ∀ q r : ℕ, v (r + q * p) = v r := by
    intro q r; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hdiv : t % p + t / p * p = t := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div t p
  conv_rhs => rw [← hdiv]
  exact (hmul (t / p) (t % p)).symm

private theorem coprime_inv2_odd {p : ℕ} (hp : p % 2 = 1) : Nat.Coprime ((p + 1) / 2) p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hd : Nat.gcd ((p + 1) / 2) p ∣ 1 := by
    have hd1 : Nat.gcd ((p + 1) / 2) p ∣ 2 * ((p + 1) / 2) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    rw [h2] at hd1
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hd1
  exact Nat.eq_one_of_dvd_one hd

private theorem exists_pow_period_inv2 {p : ℕ} (hp : p % 2 = 1) :
    ∃ ord : ℕ, 1 ≤ ord ∧ ord ≤ p ∧ ((p + 1) / 2) ^ ord % p = 1 % p := by
  have hp_pos : 0 < p := by omega
  let f : ℕ → ℕ := fun j => ((p + 1) / 2) ^ j % p
  have hmaps : ∀ j ∈ Finset.range (p + 1), f j ∈ Finset.range p := fun j _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
  have hnot_inj : ¬Set.InjOn f (Finset.range (p + 1)) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [Finset.card_range] at hle
    omega
  unfold Set.InjOn at hnot_inj
  push Not at hnot_inj
  obtain ⟨j₁, hj₁, j₂, hj₂, hfeq, hjne⟩ := hnot_inj
  have hlt1 : j₁ < p + 1 := Finset.mem_range.mp hj₁
  have hlt2 : j₂ < p + 1 := Finset.mem_range.mp hj₂
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hfeq.symm hjne.symm hlt2 hlt1 (by omega)
  refine ⟨j₂ - j₁, by omega, by omega, ?_⟩
  have hcop : Nat.Coprime (((p + 1) / 2) ^ j₁) p := (coprime_inv2_odd hp).pow_left j₁
  have hmod : ((p + 1) / 2) ^ j₁ * 1 ≡ ((p + 1) / 2) ^ j₁ * ((p + 1) / 2) ^ (j₂ - j₁) [MOD p] := by
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact hfeq
  exact (Nat.ModEq.cancel_left_of_coprime hcop.symm hmod).symm

/-- Master theorem: for any odd `p ≥ 1`, any nonzero period-`p` digit cycle `v`,
and any two families `m₀, m₁ : Fin p → Fin p → ℕ` whose even-indexed (resp. odd-indexed)
digits match the `2`-decimated periodic rays of `v`, at least one member of `m₀ ∪ m₁`
must appear in OEIS A303462. -/
theorem periodic_ray_parity_attained {p : ℕ} (hp : p % 2 = 1)
    (v : ℕ → ℕ) (hv_pos : ∀ t, 1 ≤ v t) (hv_lt : ∀ t, v t < 10)
    (hper : ∀ t, v (t + p) = v t)
    (m₀ m₁ : Fin p → Fin p → ℕ)
    (hm₀_pos : ∀ j φ, 1 ≤ m₀ j φ) (hm₁_pos : ∀ j φ, 1 ≤ m₁ j φ)
    (hm₀_dig : ∀ j φ t, t < (word (m₀ j φ)).length → t % 2 = 0 →
      (word (m₀ j φ)).getD t 0 = v (((p + 1) / 2) ^ j.val * (φ.val + t / 2)))
    (hm₁_dig : ∀ j φ t, t < (word (m₁ j φ)).length → t % 2 = 1 →
      (word (m₁ j φ)).getD t 0 = v (((p + 1) / 2) ^ j.val * (φ.val + t / 2))) :
    ∃ j φ : Fin p, (∃ i ≥ 1, a i = m₀ j φ) ∨ (∃ i ≥ 1, a i = m₁ j φ) := by
  have hp_pos : 0 < p := by omega
  let inv2 := (p + 1) / 2
  let ray (j t : ℕ) : ℕ := v (inv2 ^ j * t)
  have hray_per : ∀ j t, ray j (t + p) = ray j t := by
    intro j t; dsimp [ray]
    rw [← periodic_mod_eq v hper hp_pos (inv2 ^ j * (t + p)),
      ← periodic_mod_eq v hper hp_pos (inv2 ^ j * t)]
    congr 1; rw [Nat.mul_add, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
  have hray_double : ∀ j t, ray (j + 1) (2 * t) = ray j t := by
    intro j t; dsimp [ray, inv2]
    rw [← periodic_mod_eq v hper hp_pos, ← periodic_mod_eq v hper hp_pos (inv2 ^ j * t)]
    congr 1
    have h2 : 2 * ((p + 1) / 2) % p = 1 % p := by
      rw [show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.add_mod_left]
    calc ((p + 1) / 2) ^ (j + 1) * (2 * t) % p
        = (((p + 1) / 2) ^ j * t) * (2 * ((p + 1) / 2)) % p := by rw [pow_succ]; ring_nf
      _ = ((((p + 1) / 2) ^ j * t) % p * (2 * ((p + 1) / 2) % p)) % p := Nat.mul_mod _ _ _
      _ = ((((p + 1) / 2) ^ j * t) % p * (1 % p)) % p := by rw [h2]
      _ = ((p + 1) / 2) ^ j * t % p := by rw [← Nat.mul_mod, mul_one]
  obtain ⟨ord, hord_pos, hord_le, hord_pow⟩ := exists_pow_period_inv2 hp
  have hray_ord : ∀ j t, ray j t = ray (j % ord) t := by
    intro j t; dsimp [ray, inv2]
    rw [← periodic_mod_eq v hper hp_pos, ← periodic_mod_eq v hper hp_pos (((p + 1) / 2) ^ (j % ord) * t)]
    congr 1
    have hdiv : ord * (j / ord) + j % ord = j := Nat.div_add_mod j ord
    have hpow_q : ∀ q : ℕ, ((p + 1) / 2) ^ (ord * q) % p = 1 % p := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, hord_pow, ← Nat.mul_mod, one_mul]
    conv_lhs => rw [← hdiv, pow_add, Nat.mul_assoc]
    rw [Nat.mul_mod, hpow_q (j / ord), ← Nat.mul_mod, one_mul]
  by_contra! hmiss
  -- Finite upper bounds on all `m₀ j φ`, `m₁ j φ` and their decimal lengths.
  let Mmax : ℕ :=
    (Finset.univ.sup fun jp : Fin p × Fin p => max (m₀ jp.1 jp.2) (m₁ jp.1 jp.2)) + 1
  let Dmax : ℕ :=
    (Finset.univ.sup fun jp : Fin p × Fin p =>
      max (word (m₀ jp.1 jp.2)).length (word (m₁ jp.1 jp.2)).length) + 1
  have hm₀_lt : ∀ j φ, m₀ j φ < Mmax := fun j φ => by
    have h1 : max (m₀ j φ) (m₁ j φ) ≤
        Finset.univ.sup (fun jp : Fin p × Fin p => max (m₀ jp.1 jp.2) (m₁ jp.1 jp.2)) :=
      Finset.le_sup (f := fun jp : Fin p × Fin p => max (m₀ jp.1 jp.2) (m₁ jp.1 jp.2)) (Finset.mem_univ (j, φ))
    have := le_max_left (m₀ j φ) (m₁ j φ); dsimp [Mmax]; omega
  have hm₁_lt : ∀ j φ, m₁ j φ < Mmax := fun j φ => by
    have h1 : max (m₀ j φ) (m₁ j φ) ≤
        Finset.univ.sup (fun jp : Fin p × Fin p => max (m₀ jp.1 jp.2) (m₁ jp.1 jp.2)) :=
      Finset.le_sup (f := fun jp : Fin p × Fin p => max (m₀ jp.1 jp.2) (m₁ jp.1 jp.2)) (Finset.mem_univ (j, φ))
    have := le_max_right (m₀ j φ) (m₁ j φ); dsimp [Mmax]; omega
  have hd₀_lt : ∀ j φ, (word (m₀ j φ)).length < Dmax := fun j φ => by
    have h1 : max (word (m₀ j φ)).length (word (m₁ j φ)).length ≤
        Finset.univ.sup (fun jp : Fin p × Fin p =>
          max (word (m₀ jp.1 jp.2)).length (word (m₁ jp.1 jp.2)).length) :=
      Finset.le_sup (f := fun jp : Fin p × Fin p =>
        max (word (m₀ jp.1 jp.2)).length (word (m₁ jp.1 jp.2)).length) (Finset.mem_univ (j, φ))
    have := le_max_left (word (m₀ j φ)).length (word (m₁ j φ)).length; dsimp [Dmax]; omega
  have hd₁_lt : ∀ j φ, (word (m₁ j φ)).length < Dmax := fun j φ => by
    have h1 : max (word (m₀ j φ)).length (word (m₁ j φ)).length ≤
        Finset.univ.sup (fun jp : Fin p × Fin p =>
          max (word (m₀ jp.1 jp.2)).length (word (m₁ jp.1 jp.2)).length) :=
      Finset.le_sup (f := fun jp : Fin p × Fin p =>
        max (word (m₀ jp.1 jp.2)).length (word (m₁ jp.1 jp.2)).length) (Finset.mem_univ (j, φ))
    have := le_max_right (word (m₀ j φ)).length (word (m₁ j φ)).length; dsimp [Dmax]; omega
  -- Pick cutoff `K₀` so `a (k + 1) ≥ Mmax` and `Dmax < cut k` for all `k ≥ K₀`.
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (divergent.eventually (Filter.eventually_ge_atTop Mmax))
  let K₀ := max K₁ (Dmax + 1)
  have hK₀_val : ∀ k ≥ K₀, Mmax ≤ a (k + 1) := fun k hk => hK₁ k (le_trans (le_max_left _ _) hk)
  have hK₀_cut : ∀ k ≥ K₀, Dmax < cut k := fun k hk => by
    have hk1 : Dmax + 1 ≤ k := le_trans (le_max_right _ _) hk
    have : k ≤ cut k := longer_tape k
    omega
  -- Initial run of `ray 0` of length `r₀ = B + 10` via `Suffix.every_suffix`.
  let B := 2 * cut K₀ + 2 * Dmax + 10
  let r₀ := B + 10
  obtain ⟨i₀, _, o₀, ho₀, hw₀⟩ := every_suffix r₀ (fun t => ray 0 t) (fun t => hv_lt _) 0
  let x₀ := cut i₀ + o₀
  have hx₀_eq : ∀ t < r₀, D (x₀ + t) = ray 0 (0 + t) := by
    intro t ht
    rw [zero_add]; dsimp [x₀]
    rw [Nat.add_assoc, digit i₀ (o₀ + t) (by omega), hw₀ t ht]
  -- Iterated lifting: construct runs of `ray j` of exponential length `≥ B + 10 * 2^j`
  -- at position `≤ 2^j * (x₀ + 2 * cut K₀)`, with an actual term `i` at step `j + 1`.
  have hiter : ∀ j : ℕ, ∃ x s r : ℕ,
      B + 10 * 2 ^ j ≤ r ∧
      x + 2 * cut K₀ ≤ 2 ^ j * (x₀ + 2 * cut K₀) ∧
      (∀ t < r, D (x + t) = ray j (s + t)) ∧
      (1 ≤ j → ∃ i : ℕ, i < 2 ^ j * (x₀ + 2 * cut K₀) ∧ r ≤ (W i).length) := by
    intro j; induction j with
    | zero =>
      exact ⟨x₀, 0, r₀, by dsimp [r₀]; omega, by omega, hx₀_eq, fun h => by omega⟩
    | succ j ih =>
      obtain ⟨xj, sj, rj, hrj_ge, hxj_le, hxj_eq, _⟩ := ih
      let xt := max xj (cut K₀)
      let rt := rj - (xt - xj)
      let st := sj + (xt - xj)
      have hxt_sub : xt - xj ≤ cut K₀ := by dsimp [xt]; omega
      have hrt_ge : rj - cut K₀ ≤ rt := by dsimp [rt]; omega
      have hxt_eq : ∀ t < rt, D (xt + t) = ray j (st + t) := by
        intro t ht
        have h1 := hxj_eq (xt - xj + t) (by dsimp [rt] at ht; omega)
        have heq1 : xj + (xt - xj + t) = xt + t := by dsimp [xt]; omega
        have heq2 : sj + (xt - xj + t) = st + t := by dsimp [st]; omega
        rwa [heq1, heq2] at h1
      obtain ⟨q, hqlo, hqhi⟩ := locate (2 * xt)
      have hq1_ge : K₀ ≤ q + 1 := by
        have hcut_gt : cut K₀ < cut (q + 1) := by
          have : cut K₀ ≤ xt := le_max_right _ _
          have hpos : 0 < cut K₀ := lt_of_lt_of_le (by dsimp [K₀, Dmax]; omega) (longer_tape K₀)
          omega
        by_contra! hlt
        have := mono.monotone hlt.le; omega
      have hq1_far : xt + rt - Dmax - 1 < (cut (q + 1) + 1) / 2 := by
        by_contra! hnear
        let y := (cut (q + 1) + 1) / 2
        have hy_gt : xt < y := by dsimp [y]; omega
        let j' : Fin p := ⟨j % ord, lt_of_lt_of_le (Nat.mod_lt j hord_pos) hord_le⟩
        let φ : Fin p := ⟨(st + (y - xt)) % p, Nat.mod_lt _ hp_pos⟩
        have hD_y : ∀ u ≤ Dmax, D (y + u) = ray j'.val (φ.val + u) := by
          intro u hu
          have h1 := hxt_eq (y - xt + u) (by dsimp [y]; omega)
          rw [show xt + (y - xt + u) = y + u by omega] at h1
          rw [h1, hray_ord j, show st + (y - xt + u) = (st + (y - xt)) + u by omega]
          dsimp [ray, j', φ]
          rw [← periodic_mod_eq v hper hp_pos, ← periodic_mod_eq v hper hp_pos (inv2 ^ (j % ord) * ((st + (y - xt)) % p + u))]
          congr 1
          have hmod_eq : (st + (y - xt) + u) % p = ((st + (y - xt)) % p + u) % p := by
            rw [Nat.add_mod ((st + (y - xt)) % p), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.mul_mod, hmod_eq, ← Nat.mul_mod]
        have hcut_gtD : Dmax < cut (q + 1) := hK₀_cut (q + 1) hq1_ge
        by_cases hpar : cut (q + 1) % 2 = 0
        · -- Even start parity: `m₀ j' φ` fits `stream (q + 1)`!
          let m := m₀ j' φ
          have hm_len : (word m).length < Dmax := hd₀_lt j' φ
          have hfits : Fits (stream (q + 1)) m := by
            constructor
            · intro u hu
              rw [List.length_append] at hu
              change 2 * u < cut (q + 1) + (word m).length at hu
              rw [List.getD_append _ _ _ u (by change u < cut (q + 1); omega)]
              by_cases hu0 : 2 * u < cut (q + 1)
              · rw [List.getD_append _ _ _ _ hu0]
                exact (good (q + 1)).1.2.2 u hu0
              · rw [List.getD_append_right _ _ _ _ (by change cut (q + 1) ≤ 2 * u; omega),
                  stable (by omega)]
                change (word m).getD (2 * u - cut (q + 1)) 0 = D u
                dsimp only [m]
                rw [hm₀_dig j' φ (2 * u - cut (q + 1)) (by dsimp only [m] at hu; omega) (by omega)]
                have huy : y ≤ u := by dsimp [y]; omega
                have hleD : u - y ≤ Dmax := by dsimp [y]; omega
                have h2u : (2 * u - cut (q + 1)) / 2 = u - y := by dsimp [y]; omega
                conv_rhs => rw [show u = y + (u - y) by omega, hD_y (u - y) hleD]
                rw [h2u]
            · rw [Erasure.next]
              by_cases hne : 0 < (stream (q + 1) ++ word m).length ∧ (stream (q + 1) ++ word m).length % 2 = 0
              · rw [if_pos hne]
                rw [List.length_append] at hne ⊢
                change 0 < cut (q + 1) + (word m).length ∧ (cut (q + 1) + (word m).length) % 2 = 0 at hne
                change (stream (q + 1) ++ word m).getD ((cut (q + 1) + (word m).length) / 2) 0 ≠ 0
                rw [List.getD_append _ _ _ _ (by change (cut (q + 1) + (word m).length) / 2 < cut (q + 1); omega),
                  stable (by omega)]
                have hidx : (cut (q + 1) + (word m).length) / 2 = y + (word m).length / 2 := by dsimp [y]; omega
                rw [hidx, hD_y ((word m).length / 2) (by omega)]
                dsimp only [ray]
                have := hv_pos (inv2 ^ j'.val * (φ.val + (word m).length / 2)); omega
              · rw [if_neg hne]; decide
          have hlt_a : m < a (q + 1 + 1) := lt_of_lt_of_le (hm₀_lt j' φ) (hK₀_val (q + 1) hq1_ge)
          obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier (hm₀_pos j' φ) hfits hlt_a)
          have ha_eq : a (i + 1) = m := by
            have eq := terms_getD_eq_a (n := i + 1) (N := q + 1) (by omega) (by rw [terms_length] at hi; omega)
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
            exact eq.symm
          exact (hmiss j' φ).1 (i + 1) (by omega) ha_eq
        · -- Odd start parity: `m₁ j' φ` fits `stream (q + 1)`!
          let m := m₁ j' φ
          have hm_len : (word m).length < Dmax := hd₁_lt j' φ
          have hfits : Fits (stream (q + 1)) m := by
            constructor
            · intro u hu
              rw [List.length_append] at hu
              change 2 * u < cut (q + 1) + (word m).length at hu
              rw [List.getD_append _ _ _ u (by change u < cut (q + 1); omega)]
              by_cases hu0 : 2 * u < cut (q + 1)
              · rw [List.getD_append _ _ _ _ hu0]
                exact (good (q + 1)).1.2.2 u hu0
              · rw [List.getD_append_right _ _ _ _ (by change cut (q + 1) ≤ 2 * u; omega),
                  stable (by omega)]
                change (word m).getD (2 * u - cut (q + 1)) 0 = D u
                dsimp only [m]
                rw [hm₁_dig j' φ (2 * u - cut (q + 1)) (by dsimp only [m] at hu; omega) (by omega)]
                have huy : y ≤ u := by dsimp [y]; omega
                have hleD : u - y ≤ Dmax := by dsimp [y]; omega
                have h2u : (2 * u - cut (q + 1)) / 2 = u - y := by dsimp [y]; omega
                conv_rhs => rw [show u = y + (u - y) by omega, hD_y (u - y) hleD]
                rw [h2u]
            · rw [Erasure.next]
              by_cases hne : 0 < (stream (q + 1) ++ word m).length ∧ (stream (q + 1) ++ word m).length % 2 = 0
              · rw [if_pos hne]
                rw [List.length_append] at hne ⊢
                change 0 < cut (q + 1) + (word m).length ∧ (cut (q + 1) + (word m).length) % 2 = 0 at hne
                change (stream (q + 1) ++ word m).getD ((cut (q + 1) + (word m).length) / 2) 0 ≠ 0
                rw [List.getD_append _ _ _ _ (by change (cut (q + 1) + (word m).length) / 2 < cut (q + 1); omega),
                  stable (by omega)]
                have hidx : (cut (q + 1) + (word m).length) / 2 = y + ((word m).length - 1) / 2 := by
                  have hml : 1 ≤ (word m).length := headsize (hm₁_pos j' φ)
                  dsimp [y]; omega
                rw [hidx, hD_y (((word m).length - 1) / 2) (by omega)]
                dsimp only [ray]
                have := hv_pos (inv2 ^ j'.val * (φ.val + ((word m).length - 1) / 2)); omega
              · rw [if_neg hne]; decide
          have hlt_a : m < a (q + 1 + 1) := lt_of_lt_of_le (hm₁_lt j' φ) (hK₀_val (q + 1) hq1_ge)
          obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier (hm₁_pos j' φ) hfits hlt_a)
          have ha_eq : a (i + 1) = m := by
            have eq := terms_getD_eq_a (n := i + 1) (N := q + 1) (by omega) (by rw [terms_length] at hi; omega)
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
            exact eq.symm
          exact (hmiss j' φ).2 (i + 1) (by omega) ha_eq
      -- Apply `Lift.lift` inside term `q` to double the run length!
      let z := xt + 1
      let nlen := rt - Dmax - 3
      have hleft : cut q + 1 < 2 * z := by dsimp [z]; omega
      have hright : 2 * (z + nlen) + 1 < cut (q + 1) := by dsimp [z, nlen]; omega
      let g (t : ℕ) := ray (j + 1) (2 * (st + 1) + p - 1 + t)
      have hg : ∀ t, g t < 10 := fun t => hv_lt _
      obtain ⟨i, hiq, o, ho_len, _, hwi⟩ := lift hleft hright g hg
      have hcut_i : cut (i + 1) ≤ cut q := mono.monotone (show i + 1 ≤ q by omega)
      rw [add] at hcut_i
      have hpow_step : 2 * (2 ^ j * (x₀ + 2 * cut K₀)) = 2 ^ (j + 1) * (x₀ + 2 * cut K₀) := by
        rw [← mul_assoc, ← pow_succ']
      have hpow10 : 2 * (10 * 2 ^ j) = 10 * 2 ^ (j + 1) := by rw [pow_succ]; ring
      refine ⟨cut i + o, 2 * (st + 1) + p - 1, 2 * nlen + 2, ?_, ?_, ?_, ?_⟩
      · dsimp [nlen, B] at *; omega
      · have hxt_le : xt ≤ xj + cut K₀ := by dsimp [xt]; omega
        omega
      · intro t ht
        rw [Nat.add_assoc, digit i (o + t) (by omega), hwi t ht]
        by_cases hev : t % 2 = 0
        · rw [if_pos hev]
        · rw [if_neg hev]
          have hd_eq := hxt_eq (1 + t / 2) (by dsimp [nlen] at ht; omega)
          rw [show z + t / 2 = xt + (1 + t / 2) by dsimp [z]; omega, hd_eq,
            ← hray_double j (st + (1 + t / 2)), ← hray_per (j + 1) (2 * (st + (1 + t / 2)))]
          congr 1; omega
      · intro _
        have hi_lt : i < 2 ^ (j + 1) * (x₀ + 2 * cut K₀) := by
          have hi1 : i < cut q := lt_of_lt_of_le hiq (longer_tape q)
          have hxt_le : xt ≤ xj + cut K₀ := by dsimp [xt]; omega
          omega
        exact ⟨i, hi_lt, by omega⟩
  -- Contradiction with `term_len_le_two_log10` for large `j`!
  let C := x₀ + 2 * cut K₀ + 1
  let j0 := Nat.log 2 C + 20
  obtain ⟨_, _, r, hr_ge, _, _, hex_term⟩ := hiter j0
  obtain ⟨i, hi_lt, hi_len⟩ := hex_term (by dsimp [j0]; omega)
  have hlen_ub : (W i).length ≤ 2 * Nat.log 10 (i + 1) + 5 :=
    term_len_le_two_log10_of_lt (p := i) (N := i + 1) (by omega)
  have hlog10_le_log2 : Nat.log 10 (i + 1) ≤ Nat.log 2 (i + 1) := by
    by_cases h0 : Nat.log 10 (i + 1) = 0
    · omega
    · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      calc 2 ^ Nat.log 10 (i + 1) ≤ 10 ^ Nat.log 10 (i + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ i + 1 := Nat.pow_log_le_self 10 (by omega)
  have hi_le_pow : i + 1 ≤ 2 ^ (j0 + Nat.log 2 C + 2) := by
    have hC_lt : x₀ + 2 * cut K₀ < 2 ^ (Nat.log 2 C + 1) :=
      lt_of_lt_of_le (by dsimp [C]; omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le
    have h1 : 2 ^ j0 * (x₀ + 2 * cut K₀) ≤ 2 ^ j0 * 2 ^ (Nat.log 2 C + 1) :=
      Nat.mul_le_mul_left _ hC_lt.le
    rw [← pow_add] at h1
    have h2 : 2 ^ (j0 + (Nat.log 2 C + 1)) ≤ 2 ^ (j0 + Nat.log 2 C + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog2_ub : Nat.log 2 (i + 1) ≤ j0 + Nat.log 2 C + 2 := by
    have h1 := Nat.log_mono_right (b := 2) hi_le_pow
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  have hpow_gt : ∀ m : ℕ, 20 ≤ m → 4 * m + 10 < 10 * 2 ^ m := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hbig := hpow_gt j0 (by dsimp [j0]; omega)
  have hcmp : 2 * (j0 + Nat.log 2 C + 2) + 5 ≤ 4 * j0 + 10 := by dsimp [j0]; omega
  omega

/-- For every nonzero digit `c ∈ {1..9}`, either EVERY positive integer whose even-indexed
decimal digits are all `c` appears in OEIS A303462, OR EVERY positive integer whose
odd-indexed decimal digits are all `c` appears in OEIS A303462. -/
theorem either_even_or_odd_const_attained {c : ℕ} (hc1 : 1 ≤ c) (hc9 : c < 10) :
    (∀ m : ℕ, 1 ≤ m →
      (∀ t < (word m).length, t % 2 = 0 → (word m).getD t 0 = c) →
      ∃ i ≥ 1, a i = m) ∨
    (∀ m : ℕ, 1 ≤ m →
      (∀ t < (word m).length, t % 2 = 1 → (word m).getD t 0 = c) →
      ∃ i ≥ 1, a i = m) := by
  by_contra! hboth
  rcases hboth with ⟨⟨m₀, hm₀p, hm₀d, hm₀_miss⟩, ⟨m₁, hm₁p, hm₁d, hm₁_miss⟩⟩
  obtain ⟨_, _, hex⟩ := periodic_ray_parity_attained (p := 1) (by decide)
    (fun _ => c) (fun _ => hc1) (fun _ => hc9) (fun _ => rfl)
    (fun _ _ => m₀) (fun _ _ => m₁)
    (fun _ _ => hm₀p) (fun _ _ => hm₁p)
    (fun _ _ t ht he => hm₀d t ht he) (fun _ _ t ht ho => hm₁d t ht ho)
  rcases hex with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
  · exact hm₀_miss i hi heq
  · exact hm₁_miss i hi heq

/-- Every decimal repunit word `List.replicate d c` (`1 ≤ c ≤ 9`, `d ≥ 1`) appears
unconditionally as a term of OEIS A303462. -/
theorem repunit_word_attained {c d : ℕ} (hc1 : 1 ≤ c) (hc9 : c < 10) (hd : 1 ≤ d) :
    ∃ i ≥ 1, word (a i) = List.replicate d c := by
  obtain ⟨m, hmp, hwm⟩ := encode (d := c) (r := List.replicate (d - 1) c) (by omega)
    (fun x hx => by
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> exact hc9)
  have hrep : word m = List.replicate d c := by
    rw [hwm, ← List.replicate_succ, Nat.sub_add_cancel hd]
  have hget : ∀ t < (word m).length, (word m).getD t 0 = c := by
    intro t ht; rw [hrep] at ht ⊢
    rw [List.getD_eq_getElem _ _ ht, List.getElem_replicate]
  rcases either_even_or_odd_const_attained hc1 hc9 with hE | hO
  · obtain ⟨i, hi, heq⟩ := hE m hmp (fun t ht _ => hget t ht)
    exact ⟨i, hi, by rw [heq, hrep]⟩
  · obtain ⟨i, hi, heq⟩ := hO m hmp (fun t ht _ => hget t ht)
    exact ⟨i, hi, by rw [heq, hrep]⟩

private theorem ofDigits_replicate_eq (c d : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate d c) = c * (10 ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.mul_add, ← mul_assoc, mul_comm 9 10,
      mul_assoc, ih]
    have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by decide)
    have h10 : 1 ≤ 10 * 10 ^ d := by omega
    rw [pow_succ']
    zify [h1, h10]; ring

/-- Every decimal repunit `c * (10^d - 1) / 9` (`1 ≤ c ≤ 9`, `d ≥ 1`) appears
unconditionally in OEIS A303462! -/
theorem repunit_attained {c d : ℕ} (hc1 : 1 ≤ c) (hc9 : c < 10) (hd : 1 ≤ d) :
    ∃ i ≥ 1, a i = c * (10 ^ d - 1) / 9 := by
  obtain ⟨i, hi, hw⟩ := repunit_word_attained hc1 hc9 hd
  refine ⟨i, hi, ?_⟩
  have hdig : Nat.digits 10 (a i) = List.replicate d c := by
    have : (word (a i)).reverse = (List.replicate d c).reverse := congrArg List.reverse hw
    simpa [word, List.reverse_replicate] using this
  have hai : a i = Nat.ofDigits 10 (List.replicate d c) := by
    rw [← hdig, Nat.ofDigits_digits]
  have h9 := ofDigits_replicate_eq c d
  omega

/-- Purely conceptual proof (no finite trace computation) that every single-digit
positive integer `1, 2, ..., 9` appears in OEIS A303462. -/
theorem single_digit_attained {c : ℕ} (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    ∃ i ≥ 1, a i = c := by
  obtain ⟨i, hi, heq⟩ := repunit_attained hc1 (by omega) (d := 1) le_rfl
  exact ⟨i, hi, by simpa using heq⟩

/-- Generalized periodic-orbit theorem: for every odd `p ≥ 1`, every nonzero cycle `v`
of period `p`, and every length `d ≥ 1`, at least one of the `≤ p^2` doubled-digit
integers with word `t ↦ v(((p + 1) / 2)^j * (φ + t / 2))` appears in OEIS A303462. -/
theorem periodic_doubled_orbit_attained {p d : ℕ} (hp : p % 2 = 1) (hd : 1 ≤ d)
    (v : ℕ → ℕ) (hv_pos : ∀ t, 1 ≤ v t) (hv_lt : ∀ t, v t < 10)
    (hper : ∀ t, v (t + p) = v t) :
    ∃ j φ : Fin p, ∃ i ≥ 1,
      word (a i) = (List.range d).map fun t => v (((p + 1) / 2) ^ j.val * (φ.val + t / 2)) := by
  have hex_m : ∀ j φ : Fin p, ∃ m : ℕ, 1 ≤ m ∧
      word m = (List.range d).map fun t => v (((p + 1) / 2) ^ j.val * (φ.val + t / 2)) := by
    intro j φ
    let L := (List.range d).map fun t => v (((p + 1) / 2) ^ j.val * (φ.val + t / 2))
    have hL_ne : L ≠ [] := by
      intro h; have := congrArg List.length h; simp [L] at this; omega
    obtain ⟨c0, rest, hL_cons⟩ := List.exists_cons_of_ne_nil hL_ne
    have hc0_eq : c0 = v (((p + 1) / 2) ^ j.val * (φ.val + 0 / 2)) := by
      have h0 : L[0]'(by simp [L]; omega) = c0 := by simp [hL_cons]
      rw [← h0]; simp [L]
    have hc0_ne : c0 ≠ 0 := by
      rw [hc0_eq]; have := hv_pos (((p + 1) / 2) ^ j.val * (φ.val + 0 / 2)); omega
    have hbound : ∀ x ∈ c0 :: rest, x < 10 := by
      intro x hx; rw [← hL_cons] at hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact hv_lt _
    obtain ⟨m, hmp, hwm⟩ := encode hc0_ne hbound
    exact ⟨m, hmp, hwm.trans hL_cons.symm⟩
  let mOf (j φ : Fin p) : ℕ := Classical.choose (hex_m j φ)
  have hm_spec (j φ : Fin p) := Classical.choose_spec (hex_m j φ)
  have hm_dig (j φ : Fin p) (t : ℕ) (ht : t < (word (mOf j φ)).length) :
      (word (mOf j φ)).getD t 0 = v (((p + 1) / 2) ^ j.val * (φ.val + t / 2)) := by
    rw [(hm_spec j φ).2] at ht ⊢
    rw [List.getD_eq_getElem _ _ ht, List.getElem_map, List.getElem_range]
  obtain ⟨j, φ, hex⟩ := periodic_ray_parity_attained hp v hv_pos hv_lt hper mOf mOf
    (fun j φ => (hm_spec j φ).1) (fun j φ => (hm_spec j φ).1)
    (fun j φ t ht _ => hm_dig j φ t ht) (fun j φ t ht _ => hm_dig j φ t ht)
  rcases hex with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
  · exact ⟨j, φ, i, hi, by rw [heq, (hm_spec j φ).2]⟩
  · exact ⟨j, φ, i, hi, by rw [heq, (hm_spec j φ).2]⟩

end
end Suffix303
#print axioms Suffix303.periodic_ray_parity_attained
#print axioms Suffix303.either_even_or_odd_const_attained
#print axioms Suffix303.repunit_word_attained
#print axioms Suffix303.repunit_attained
#print axioms Suffix303.single_digit_attained
#print axioms Suffix303.periodic_doubled_orbit_attained
