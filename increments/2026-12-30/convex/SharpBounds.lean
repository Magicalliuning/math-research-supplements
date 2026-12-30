import MilmanPajor

/-!
# Partial reverse rounding and sharpened unconditional copy bounds

When forward peeling from `k + r` units of vertex mass (`d - 1 < r < d`) halts
early with every leftover weight `a i < 1` and `∑ i, a i = 1 + r`, rounding ALL
`d + 1` vertices up changes the remaining even reserve `m` by `d`, which for
odd `d` forces dropping one vertex (adding `+ 1` to the residual mass).

Instead, choose an index `j` minimizing `a j` (so `(d + 1) * a j ≤ 1 + r`),
round the other `d` vertices UP, and keep `j` DOWN. This peels `d` vertices
(shifting `k` by `d - 1`, which is EVEN whenever `d` is odd!), with strictly
smaller effective residual mass
  `d^2 - d + 1 - (d - 1) * r  <  d * (d - r) + 1`
(strictly better by `d - r > 0` for every `r < d`).

Consequences:
- `spatial_179`: every 3D convex body is `n`-completely mixable for `n ≥ 179`
  (down from `spatial_192`).
- `five_2013`: every 5D convex body is `n`-completely mixable for `n ≥ 2013`
  (down from `five_2076`).
-/

noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k m n : ℕ} {K : Set (V d)} {A : Finset (V d)} {r : ℝ}

/-- Partial reverse rounding: either peel `k` vertices leaving positive residual
mass `r`, or peel `k + d - 1` vertices leaving one minimized vertex weight
`α ≤ (1 + r) / (d + 1)` down and the other `d` vertices rounded up with surplus
`β = d - 1 - r + α > 0`. -/
lemma forward_or_partial_reverse (hk : Convex ℝ K) (hd : 1 ≤ d)
    (z : Fin (d + 1) → V d) (hz : ∀ i, z i ∈ K)
    (hr : 0 < r) (_hr' : r < d) (hb : (d : ℝ) < r + 1)
    (k : ℕ) (a : Fin (d + 1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = (k : ℝ) + r) :
    (∃ p : Fin k → V d, (∀ i, p i ∈ range z) ∧
      ∃ y ∈ K, (∑ i, p i) + r • y = ∑ i, a i • z i) ∨
    (∃ (p : Fin (k + (d - 1)) → V d), (∀ i, p i ∈ range z) ∧
      ∃ (j : Fin (d + 1)) (α β : ℝ),
        0 ≤ α ∧ 0 < β ∧ β = (d : ℝ) - 1 - r + α ∧
        (d : ℝ) * β + α ≤ (d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) - 1) * r ∧
        ∃ y ∈ K, (∑ i, p i) + α • z j = (∑ i, a i • z i) + β • y) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨y, hy, he⟩ := bary_mass hk z hz a ha (by simpa using hs) hr
    exact Or.inl ⟨Fin.elim0, fun i => i.elim0, y, hy, by simpa using he⟩
  | succ k ih =>
    by_cases hex : ∃ j, 1 ≤ a j
    · obtain ⟨j, hj⟩ := hex
      let w := fun i => a i - if i = j then 1 else 0
      have hw (i) : 0 ≤ w i := by
        by_cases h : i = j
        · subst i; exact sub_nonneg.mpr (by simpa using hj)
        · simp [w, h, ha i]
      have hw' : (∑ i, w i) = (k : ℝ) + r := by
        simp [w, Finset.sum_sub_distrib, hs]; ring
      have hz' : ∑ i, w i • z i = (∑ i, a i • z i) - z j := by
        simp [w, sub_smul, Finset.sum_sub_distrib, ite_smul]
      rcases ih w hw hw' with ⟨p, hp, y, hy, he⟩ | ⟨p, hp, j₀, α, β, hα, hβ, hβeq, hbd, y, hy, he⟩
      · left
        refine ⟨Fin.cons (z j) p, ?_, y, hy, ?_⟩
        · intro i
          refine Fin.cases (by simp) (fun l => by simpa only [Fin.cons_succ] using hp l) i
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [add_assoc, he, hz']; abel
      · right
        rw [Nat.succ_add]
        refine ⟨Fin.cons (z j) p, ?_, j₀, α, β, hα, hβ, hβeq, hbd, y, hy, ?_⟩
        · intro i
          refine Fin.cases (by simp) (fun l => by simpa only [Fin.cons_succ] using hp l) i
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [add_assoc, he, hz']; abel
    · push Not at hex
      have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hex i)
      rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hl
      have hk0 : k = 0 := by
        by_contra hn
        have hp : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith
      subst k
      right
      obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1))) a
        Finset.univ_nonempty
      have hmin_bound : ((d : ℝ) + 1) * a j ≤ 1 + r := by
        have hsum_le : ∑ _ : Fin (d + 1), a j ≤ ∑ i : Fin (d + 1), a i :=
          Finset.sum_le_sum fun i _ => hjmin i (Finset.mem_univ i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs,
          Nat.cast_add, Nat.cast_one, zero_add] at hsum_le
        exact hsum_le
      let w : Fin (d + 1) → ℝ := fun i => if i = j then 0 else 1 - a i
      have hw_nn (i : Fin (d + 1)) : 0 ≤ w i := by
        by_cases h : i = j
        · simp [w, h]
        · simp [w, h, sub_nonneg.mpr (hex i).le]
      let β : ℝ := ∑ i, w i
      have hβ_eq : β = (d : ℝ) - 1 - r + a j := by
        have h1 : ∑ i : Fin (d + 1), (if i = j then (0 : ℝ) else 1 - a i) =
            (∑ i : Fin (d + 1), (1 - a i)) - (1 - a j) := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) (fun i => 1 - a i)
            (Finset.mem_univ j)
          have h2 : ∑ i : Fin (d + 1), (if i = j then (0 : ℝ) else 1 - a i) =
              ∑ i ∈ Finset.univ.erase j, (1 - a i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
          rw [h2]; linarith
        unfold β w
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hs]
        simp only [Nat.cast_add, Nat.cast_one, zero_add]
        ring
      have hβ_pos : 0 < β := by
        have hlt : ∑ i ∈ Finset.univ.erase j, a i < (d : ℝ) := by
          have hcard : (Finset.univ.erase j : Finset (Fin (d + 1))).card = d := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            omega
          have hne : (Finset.univ.erase j : Finset (Fin (d + 1))).Nonempty :=
            Finset.card_pos.mp (by omega)
          have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hex i)
          simpa only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] using hsum
        have heq : a j + ∑ i ∈ Finset.univ.erase j, a i = 1 + r := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hs]
          simp only [Nat.cast_one, zero_add]
        linarith
      obtain ⟨y, hy, hy_eq⟩ := bary_mass hk z hz w hw_nn rfl hβ_pos
      have hbound : (d : ℝ) * β + a j ≤ (d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) - 1) * r := by
        rw [hβ_eq]; nlinarith [hmin_bound]
      have hlen : 0 + 1 + (d - 1) = d := by omega
      let p : Fin (0 + 1 + (d - 1)) → V d := fun i => z (j.succAbove (Fin.cast hlen i))
      refine ⟨p, fun i => mem_range_self _, j, a j, β, ha j, hβ_pos, hβ_eq, hbound, y, hy, ?_⟩
      have hsum_p : (∑ i, p i) = ∑ i ∈ Finset.univ.erase j, z i := by
        have h1 : (∑ i, p i) = ∑ i : Fin d, z (j.succAbove i) :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
        rw [h1]
        have h2 : ∑ i : Fin d, z (j.succAbove i) = ∑ i ∈ Finset.univ.image j.succAbove, z i :=
          (Finset.sum_image fun _ _ _ _ h => Fin.succAbove_right_injective h).symm
        have h3 : Finset.univ.image j.succAbove = Finset.univ.erase j := by
          ext i; simp
        rw [h2, h3]
      have hsum_w : (∑ i, w i • z i) = (∑ i ∈ Finset.univ.erase j, z i) -
          (∑ i ∈ Finset.univ.erase j, a i • z i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [w, ↓reduceIte, zero_smul, zero_add]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi), sub_smul, one_smul]
      have hsplit_a : (∑ i, a i • z i) = a j • z j + ∑ i ∈ Finset.univ.erase j, a i • z i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [hsum_p, hy_eq, hsum_w, hsplit_a]
      abel

theorem alternate_prefix_partial (hk : IsConvexBody K) (hd : 1 ≤ d) (hA : ContactSet K A)
    (hr : 0 < r) (hr' : r < d) (hb : (d : ℝ) < r + 1) (k : ℕ) :
    PrefixAt K A k r ∨
      PrefixAt K A (k + (d - 1)) ((d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) - 1) * r) := by
  have hne : (A : Set (V d)).Nonempty := by
    by_contra! he
    have h := hA.span
    rw [he, convexHull_empty] at h
    exact h
  obtain ⟨z, w, hz, hw, he⟩ := finite_hull
    (m := d + 1) (by rw [finrank_euclideanSpace_fin]) hne hA.span
  have hsub : range z ⊆ (A : Set (V d)) := by
    rintro _ ⟨i, rfl⟩; exact hz i
  let a := fun i => ((k : ℝ) + r) * w i
  have ha : ∑ i, a i = (k : ℝ) + r := by
    simp only [a, ← Finset.mul_sum, hw.2, mul_one]
  have hz' : (∑ i, a i • z i) = ((k : ℝ) + r) • center K := by
    rw [← he, Finset.smul_sum]; simp only [a, smul_smul]
  rcases forward_or_partial_reverse hk.2.1 hd z (fun i => hA.inside (hz i)) hr hr' hb k a
    (fun i => mul_nonneg (by positivity) (hw.1 i)) ha
    with ⟨p, hp, y, hy, hs⟩ | ⟨p, hp, j, α, β, hα, hβ, hβeq, hbd, y, hy, hs⟩
  · exact Or.inl ⟨p, fun i => hsub (hp i), y, hy, hs.trans hz'⟩
  · right
    let R₂ : ℝ := (d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) - 1) * r
    have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by positivity : 0 < (d : ℝ) * β + α) hbd
    let y' : V d := center K + (d : ℝ)⁻¹ • (center K - y)
    have hy' : y' ∈ K := centroid_reflection hk hd hy
    let δ : ℝ := R₂ - ((d : ℝ) * β + α)
    have hδ : 0 ≤ δ := sub_nonneg.mpr hbd
    let ystar : V d := ((d : ℝ) * β / R₂) • y' + (α / R₂) • z j + (δ / R₂) • center K
    have hystar_mem : ystar ∈ K := by
      have hw1 : 0 ≤ (d : ℝ) * β / R₂ := by positivity
      have hw2 : 0 ≤ α / R₂ := by positivity
      have hw3 : 0 ≤ δ / R₂ := by positivity
      have h12 : 0 ≤ (d : ℝ) * β / R₂ + α / R₂ := add_nonneg hw1 hw2
      have hsum : ((d : ℝ) * β / R₂ + α / R₂) + δ / R₂ = 1 := by
        dsimp only [δ]; field_simp [hR₂_pos.ne']; ring
      have hpos12 : 0 < (d : ℝ) * β + α := by positivity
      let u : V d := ((d : ℝ) * β / ((d : ℝ) * β + α)) • y' + (α / ((d : ℝ) * β + α)) • z j
      have hu : u ∈ K := hk.2.1 hy' (hA.inside (hz j)) (by positivity) (by positivity)
        (by rw [← add_div, div_self hpos12.ne'])
      have heq : ystar = ((d : ℝ) * β / R₂ + α / R₂) • u + (δ / R₂) • center K := by
        change ((d : ℝ) * β / R₂) • y' + (α / R₂) • z j + (δ / R₂) • center K =
          ((d : ℝ) * β / R₂ + α / R₂) • (((d : ℝ) * β / ((d : ℝ) * β + α)) • y' +
            (α / ((d : ℝ) * β + α)) • z j) + (δ / R₂) • center K
        have hc1 : ((d : ℝ) * β / R₂ + α / R₂) * ((d : ℝ) * β / ((d : ℝ) * β + α)) =
            (d : ℝ) * β / R₂ := by
          field_simp [hR₂_pos.ne', hpos12.ne']
        have hc2 : ((d : ℝ) * β / R₂ + α / R₂) * (α / ((d : ℝ) * β + α)) = α / R₂ := by
          field_simp [hR₂_pos.ne', hpos12.ne']
        conv_rhs => rw [smul_add, smul_smul, smul_smul, hc1, hc2]
      rw [heq]
      exact hk.2.1 hu (center_mem hk) h12 hw3 hsum
    refine ⟨p, fun i => hsub (hp i), ystar, hystar_mem, ?_⟩
    have hRstar : R₂ • ystar = ((d : ℝ) * β) • y' + α • z j + δ • center K := by
      dsimp only [ystar]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hR₂_pos.ne', mul_div_cancel₀ _ hR₂_pos.ne', mul_div_cancel₀ _ hR₂_pos.ne']
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have hy'_eq : ((d : ℝ) * β) • y' = (((d : ℝ) + 1) * β) • center K - β • y := by
      dsimp only [y']
      rw [smul_add, smul_smul, show (d : ℝ) * β * (d : ℝ)⁻¹ = β by field_simp [hd'],
        smul_sub, show ((d : ℝ) + 1) * β = (d : ℝ) * β + β by ring, add_smul]
      abel
    have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa using (Nat.cast_sub hd : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - (1 : ℕ))
    have hcomb : (∑ i, p i) + R₂ • ystar =
        ((k : ℝ) + r + ((d : ℝ) + 1) * β + δ) • center K := by
      rw [hRstar, hy'_eq]
      have h1 : (∑ i, p i) + ((((d : ℝ) + 1) * β) • center K - β • y + α • z j + δ • center K) =
          ((∑ i, p i) + α • z j) - β • y + (((d : ℝ) + 1) * β) • center K + δ • center K := by abel
      rw [h1, hs, hz', add_sub_cancel_right]
      simp only [add_smul]
    have hcoeff : (k : ℝ) + r + ((d : ℝ) + 1) * β + δ = ((k + (d - 1) : ℕ) : ℝ) + R₂ := by
      rw [Nat.cast_add, hcast_d]
      dsimp only [δ]
      linarith [hβeq]
    rw [hcomb, hcoeff]

/-- Adaptive count criterion using partial reverse rounding (`m - (d - 1)` is even
for every odd `d` whenever `m` is even, avoiding the `+ 1` drop penalty). -/
theorem adaptive_count_partial (hk : IsConvexBody K) (hd : 1 ≤ d) (hmd : d - 1 ≤ m) (hn : m ≤ n)
    (hr : 0 < r) (hr' : r < d) (hb : (d : ℝ) < r + 1)
    (h1 : Affordable K n m r)
    (h2 : Affordable K n (m - (d - 1)) ((d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) - 1) * r)) :
    Exact n K := by
  apply (exact_iff _ hk n).mpr
  by_contra hf
  obtain ⟨A, g, h⟩ := gap_of_failure hk (h1.2.1.trans_le hn) hf
  let k := n - m
  have he : n = k + m := by unfold k; omega
  rcases alternate_prefix_partial hk hd h.contact hr hr' hb k with ha | ha
  · exact h.not_affordable hk he ha h1
  · exact h.not_affordable hk (by omega) ha h2

/-- Every 3-dimensional compact convex body is `n`-completely mixable for all `n ≥ 179`
(improving `spatial_192` via partial reverse rounding). -/
theorem spatial_179 (K : Set (V 3)) (hk : IsConvexBody K) (n : ℕ) (hn : 179 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (179 : ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count_partial hk (by decide) (m := 10) (r := 469 / 200) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith

/-- Every 5-dimensional compact convex body is `n`-completely mixable for all `n ≥ 2013`
(improving `five_2076` via partial reverse rounding). -/
theorem five_2013 (K : Set (V 5)) (hk : IsConvexBody K) (n : ℕ) (hn : 2013 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (2013 : ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count_partial hk (by decide) (m := 26) (r := 421 / 100) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith

end Wang
