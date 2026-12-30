import SixKernel

/-! Formalization of `a22886`:
- Lemma `lem:remainder` (`eq:remainder`, using the zero marginals and `lem:five`)
- `exceptional_to_target` (`eq:exceptional`, connecting `thm_fourth_bound3` + `lem:remainder` to `eq:six-target`)
- Lemma `lem:spikes` (`G = 2` or `12`, taking `lem:three` and `lem:five` as explicit hypotheses)
- Lemma `lem:five-gap` (`G = 5`, taking `lem:five` as an explicit hypothesis).

Note: `ThreeLargest.lean` (`lem:three`) is developed in parallel, so `lem_spikes` accepts
`lem:three`'s exact three inequalities as a parameter `ThreeLargestHyp`, ready for
one-line gluing in Round-3's `FirstSix.lean`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate BigOperators
namespace Qutrit.Six
open Qutrit.Wick Qutrit.Fourth

private theorem sum_univ_nine {α : Type} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-! ### Lemma `lem:remainder` (`main.tex:2284-2339`) -/

/-- Pointwise quadratic remainder identity for `r⁴ + d r² (β - r)²` expanded around `b`. -/
theorem remainder_pointwise_id (r b β d R : ℝ) :
    r ^ 4 + d * r ^ 2 * (β - r) ^ 2 - (b ^ 4 + d * b ^ 2 * (β - b) ^ 2) -
      R * (r ^ 2 - b ^ 2) =
    (r - b) ^ 2 * (r ^ 2 + 2 * r * b + 3 * b ^ 2 +
      d * ((r + b - β) ^ 2 + 2 * b * (b - β)) - R) +
    2 * b * (2 * b ^ 2 + d * (β - b) * (β - 2 * b) - R) * (r - b) := by
  ring

/-- The remainder dominance expression of `lem:remainder`. -/
def remExpr (d r b β : ℝ) : ℝ :=
  r ^ 2 + 2 * r * b + 3 * b ^ 2 + d * ((r + b - β) ^ 2 + 2 * b * (b - β))

/-- Separate convexity in `r` and `b` for `remExpr` (since `d ≥ 0`). -/
theorem remExpr_le_corners {d r r0 r1 b b0 b1 β β0 β1 R : ℝ} (hd : 0 ≤ d)
    (hr0 : r0 ≤ r) (hr1 : r ≤ r1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1)
    (hβ0 : β0 ≤ β) (hβ1 : β ≤ β1)
    (hcor : ∀ rr ∈ ({r0, r1} : Finset ℝ), ∀ bb ∈ ({b0, b1} : Finset ℝ),
      ∀ cc ∈ ({β0, β1} : Finset ℝ), remExpr d rr bb cc ≤ R) :
    remExpr d r b β ≤ R := by
  have hconv_r : ∀ bb ∈ ({b0, b1} : Finset ℝ), ∀ cc ∈ ({β0, β1} : Finset ℝ),
      remExpr d r bb cc ≤ R := by
    intro bb hbb cc hcc
    have h0 := hcor r0 (by simp) bb hbb cc hcc
    have h1 := hcor r1 (by simp) bb hbb cc hcc
    have hsub : remExpr d r bb cc ≤
        max (remExpr d r0 bb cc) (remExpr d r1 bb cc) := by
      -- `remExpr` is a convex quadratic in `r` with leading coeff `1 + d ≥ 0`.
      by_cases hlen : r1 = r0
      · have : r = r0 := le_antisymm (hr1.trans hlen.le) hr0
        rw [this]; exact le_max_left _ _
      · have hpos : 0 < r1 - r0 := sub_pos.mpr (lt_of_le_of_ne (hr0.trans hr1) (Ne.symm hlen))
        let θ := (r - r0) / (r1 - r0)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
        have hθ1 : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
          linarith
        have hreq : r = (1 - θ) * r0 + θ * r1 := by dsimp only [θ]; field_simp [hpos.ne']; ring
        have hquad : remExpr d r bb cc ≤ (1 - θ) * remExpr d r0 bb cc + θ * remExpr d r1 bb cc := by
          rw [hreq]
          have hdiff : (1 - θ) * remExpr d r0 bb cc + θ * remExpr d r1 bb cc -
              remExpr d ((1 - θ) * r0 + θ * r1) bb cc =
              θ * (1 - θ) * (1 + d) * (r1 - r0) ^ 2 := by
            unfold remExpr; ring
          nlinarith [mul_nonneg (mul_nonneg hθ0 hθ1) (mul_nonneg (by linarith : 0 ≤ 1 + d) (sq_nonneg (r1 - r0)))]
        nlinarith [le_max_left (remExpr d r0 bb cc) (remExpr d r1 bb cc),
                   le_max_right (remExpr d r0 bb cc) (remExpr d r1 bb cc)]
    exact hsub.trans (max_le h0 h1)
  have hconv_b : ∀ cc ∈ ({β0, β1} : Finset ℝ), remExpr d r b cc ≤ R := by
    intro cc hcc
    have h0 := hconv_r b0 (by simp) cc hcc
    have h1 := hconv_r b1 (by simp) cc hcc
    by_cases hlen : b1 = b0
    · have : b = b0 := le_antisymm (hb1.trans hlen.le) hb0
      rwa [this]
    · have hpos : 0 < b1 - b0 := sub_pos.mpr (lt_of_le_of_ne (hb0.trans hb1) (Ne.symm hlen))
      let θ := (b - b0) / (b1 - b0)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
      have hθ1 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        linarith
      have hbeq : b = (1 - θ) * b0 + θ * b1 := by dsimp only [θ]; field_simp [hpos.ne']; ring
      have hquad : remExpr d r b cc ≤ (1 - θ) * remExpr d r b0 cc + θ * remExpr d r b1 cc := by
        rw [hbeq]
        have hdiff : (1 - θ) * remExpr d r b0 cc + θ * remExpr d r b1 cc -
            remExpr d r ((1 - θ) * b0 + θ * b1) cc =
            θ * (1 - θ) * (3 + 3 * d) * (b1 - b0) ^ 2 := by
          unfold remExpr; ring
        nlinarith [mul_nonneg (mul_nonneg hθ0 hθ1) (mul_nonneg (by linarith : 0 ≤ 3 + 3 * d) (sq_nonneg (b1 - b0)))]
      nlinarith
  have h0 := hconv_b β0 (by simp)
  have h1 := hconv_b β1 (by simp)
  by_cases hlen : β1 = β0
  · have : β = β0 := le_antisymm (hβ1.trans hlen.le) hβ0
    rwa [this]
  · have hpos : 0 < β1 - β0 := sub_pos.mpr (lt_of_le_of_ne (hβ0.trans hβ1) (Ne.symm hlen))
    let θ := (β - β0) / (β1 - β0)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    have hβeq : β = (1 - θ) * β0 + θ * β1 := by dsimp only [θ]; field_simp [hpos.ne']; ring
    have hquad : remExpr d r b β ≤ (1 - θ) * remExpr d r b β0 + θ * remExpr d r b β1 := by
      rw [hβeq]
      have hdiff : (1 - θ) * remExpr d r b β0 + θ * remExpr d r b β1 -
          remExpr d r b ((1 - θ) * β0 + θ * β1) =
          θ * (1 - θ) * d * (β1 - β0) ^ 2 := by
        unfold remExpr; ring
      nlinarith [mul_nonneg (mul_nonneg hθ0 hθ1) (mul_nonneg hd (sq_nonneg (β1 - β0)))]
    nlinarith

/-- On a contact pair `(V, u, x)`, `Z` from `thm:fourth` equals
`∑ i, u i ^ 2 * (1 - α * x i - u i) ^ 2 - (1 - t) ^ 2 / 9`. -/
theorem contactPair_Z_eq {V : Frame} {u x : Spec}
    (hw : Joint.Witness V u) (hbal : Joint.Balanced V u x) (α : ℝ) :
    let W := orbit V u
    let t := squareSum u
    let δ := 1 - t
    let Z := frobSq (W - orbit V (u * u) - α • orbit V (x * u) - (δ / 9 : ℝ) • (1 : Big))
    Z = (∑ i : Fin 9, u i ^ 2 * (1 - α * x i - u i) ^ 2) - δ ^ 2 / 9 := by
  dsimp only
  have hv := hw.1
  let d : Spec := fun i => u i * (1 - α * x i - u i)
  have hM_eq : orbit V u - orbit V (u * u) - α • orbit V (x * u) = orbit V d := by
    have hdiag : diagonal (fun i => (d i : ℂ)) =
        diagonal (fun i => (u i : ℂ)) - diagonal (fun i => ((u * u) i : ℂ)) -
        α • diagonal (fun i => ((x * u) i : ℂ)) := by
      ext i j; simp only [diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, d, Pi.mul_apply,
        Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    unfold orbit
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hM_herm : (orbit V d).IsHermitian := orbit_herm V d
  have htr_xu : total (x * u) = 0 := by
    have := marginalA_trace (orbit V (x * u))
    rw [hbal.1, trace_zero, orbit_trace hv] at this
    exact Complex.ofReal_eq_zero.mp this.symm
  have htr_d : (orbit V d).trace.re = 1 - squareSum u := by
    rw [orbit_trace hv, Complex.ofReal_re]
    have hsum : total d = total u - total (u * u) - α * total (x * u) := by
      simp only [total, d, Pi.mul_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, hw.2.2.1, htr_xu]
    simp [total, squareSum, sq]
  rw [hM_eq]
  have hf := frobSq_sub_mean_big hM_herm
  rw [htr_d] at hf
  rw [hf]
  congr 1
  rw [frobSq_eq_tr2 hM_herm, tr2, orbit_prod hv, orbit_trace hv, Complex.ofReal_re]
  simp only [total, Pi.mul_apply, d]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Group bound for an ordinary constant-average group (`b_i = b`, `β_i = β`, `∑ u_i = ∑ b_i`). -/
theorem remainder_group_ordinary {ι : Type} [Fintype ι]
    {u : ι → ℝ} {b β d Rd : ℝ}
    (hsum : ∑ i, u i = ∑ _i : ι, b)
    (hdom : ∀ i, remExpr d (u i) b β ≤ Rd) :
    (∑ i, u i ^ 2) ≥ ∑ _i : ι, b ^ 2 ∧
    ∑ i, (u i ^ 4 + d * u i ^ 2 * (β - u i) ^ 2) ≤
      ∑ _i : ι, (b ^ 4 + d * b ^ 2 * (β - b) ^ 2) +
        Rd * (∑ i, u i ^ 2 - ∑ _i : ι, b ^ 2) := by
  have hlin : ∑ i : ι, (u i - b) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  constructor
  · have hnn : 0 ≤ ∑ i : ι, (u i - b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq : ∑ i : ι, u i ^ 2 - ∑ _i : ι, b ^ 2 =
        ∑ i : ι, (u i - b) ^ 2 + 2 * b * ∑ i : ι, (u i - b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, mul_zero, add_zero] at heq
    linarith
  · have hsum_id :
        ∑ i : ι, (u i ^ 4 + d * u i ^ 2 * (β - u i) ^ 2) -
          ∑ _i : ι, (b ^ 4 + d * b ^ 2 * (β - b) ^ 2) -
          Rd * (∑ i : ι, u i ^ 2 - ∑ _i : ι, b ^ 2) =
        ∑ i : ι, (u i - b) ^ 2 * (remExpr d (u i) b β - Rd) +
          2 * b * (2 * b ^ 2 + d * (β - b) * (β - 2 * b) - Rd) * ∑ i : ι, (u i - b) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        unfold remExpr; exact remainder_pointwise_id (u i) b β d Rd
    rw [hlin, mul_zero, add_zero] at hsum_id
    have hle : ∑ i : ι, (u i - b) ^ 2 * (remExpr d (u i) b β - Rd) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hdom i])
    linarith

/-- Group bound for an adjusted 5-entry first group `(b, b, b, b, 0)` with `b ≤ 0` and `u 4 ≥ 0`
(`lem:five`). -/
theorem remainder_group_adjusted5
    {u : Fin 5 → ℝ} {b β d Rd : ℝ}
    (hb_le : b ≤ 0) (hu4 : 0 ≤ u 4)
    (hsum : u 0 + u 1 + u 2 + u 3 + u 4 = 4 * b)
    (hdom : ∀ i : Fin 4, remExpr d (u i.castSucc) b β ≤ Rd)
    (hdom4 : remExpr d (u 4) 0 β ≤ Rd)
    (hderiv : 2 * b ^ 2 + d * (β - b) * (β - 2 * b) ≤ Rd) :
    4 * b ^ 2 ≤ (∑ i : Fin 5, u i ^ 2) ∧
    ∑ i : Fin 5, (u i ^ 4 + d * u i ^ 2 * (β - u i) ^ 2) ≤
      4 * (b ^ 4 + d * b ^ 2 * (β - b) ^ 2) + Rd * ((∑ i : Fin 5, u i ^ 2) - 4 * b ^ 2) := by
  have hlin4 : (u 0 - b) + (u 1 - b) + (u 2 - b) + (u 3 - b) = -u 4 := by linarith
  constructor
  · rw [Fin.sum_univ_five]
    have hdiff : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 - 4 * b ^ 2 =
        (u 0 - b) ^ 2 + (u 1 - b) ^ 2 + (u 2 - b) ^ 2 + (u 3 - b) ^ 2 + u 4 ^ 2 +
        2 * b * ((u 0 - b) + (u 1 - b) + (u 2 - b) + (u 3 - b)) := by ring
    rw [hlin4] at hdiff
    nlinarith [sq_nonneg (u 0 - b), sq_nonneg (u 1 - b), sq_nonneg (u 2 - b),
      sq_nonneg (u 3 - b), sq_nonneg (u 4)]
  · have h4_id := remainder_pointwise_id (u 4) 0 β d Rd
    have h4_le : u 4 ^ 4 + d * u 4 ^ 2 * (β - u 4) ^ 2 - Rd * u 4 ^ 2 ≤ 0 := by
      have : u 4 ^ 4 + d * u 4 ^ 2 * (β - u 4) ^ 2 - Rd * u 4 ^ 2 =
          u 4 ^ 2 * (remExpr d (u 4) 0 β - Rd) := by unfold remExpr; ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hid (i : Fin 4) := remainder_pointwise_id (u i.castSucc) b β d Rd
    have hsum_id :
        (∑ i : Fin 4, (u i.castSucc ^ 4 + d * u i.castSucc ^ 2 * (β - u i.castSucc) ^ 2)) -
          4 * (b ^ 4 + d * b ^ 2 * (β - b) ^ 2) -
          Rd * ((∑ i : Fin 4, u i.castSucc ^ 2) - 4 * b ^ 2) =
        (∑ i : Fin 4, (u i.castSucc - b) ^ 2 * (remExpr d (u i.castSucc) b β - Rd)) +
          2 * b * (2 * b ^ 2 + d * (β - b) * (β - 2 * b) - Rd) * (-u 4) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      have hc0 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
      have hc1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
      have hc2 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
      have hc3 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
      have h0 := hid 0; have h1 := hid 1; have h2 := hid 2; have h3 := hid 3
      simp only [hc0, hc1, hc2, hc3] at h0 h1 h2 h3 ⊢
      unfold remExpr at *
      linear_combination h0 + h1 + h2 + h3 +
        2 * b * (2 * b ^ 2 + d * (β - b) * (β - 2 * b) - Rd) * hlin4
    have hle4 : ∑ i : Fin 4, (u i.castSucc - b) ^ 2 * (remExpr d (u i.castSucc) b β - Rd) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hdom i])
    have hlin_le : 2 * b * (2 * b ^ 2 + d * (β - b) * (β - 2 * b) - Rd) * (-u 4) ≤ 0 := by
      have : 0 ≤ (-2 * b) * u 4 := mul_nonneg (by linarith) hu4
      nlinarith
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.sum_univ_four, show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl,
      show (1 : Fin 4).castSucc = (1 : Fin 5) from rfl,
      show (2 : Fin 4).castSucc = (2 : Fin 5) from rfl,
      show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl] at hsum_id hle4
    linarith

/-! ### `eq:exceptional`: reduction of `G = 2, 12, 5` to `eq:six-target` -/

def Phi (t : ℝ) : ℝ :=
  let r : ℝ := 100 / 169
  t ^ 2 / 9 - (53 / 90 : ℝ) * (1 - t) ^ 2 + 2 * r * (t - r)

theorem exceptional_to_target {V : Frame} {u x : Spec}
    (hw : Joint.Witness V u) (hbal : Joint.Balanced V u x)
    {α tb Qb Hb Rd : ℝ} (ht_lo : 0.697 ≤ squareSum u)
    (hrem : (∑ i : Fin 9, u i ^ 4) +
        (2.7 : ℝ) * ((∑ i : Fin 9, u i ^ 2 * (1 - α * x i - u i) ^ 2) - (1 - squareSum u) ^ 2 / 9) ≤
      Qb + 2.7 * (Hb - (1 - squareSum u) ^ 2 / 9) + Rd * (squareSum u - tb))
    (hphi : Qb + 2.7 * Hb + Rd * (squareSum u - tb) < Phi (squareSum u)) :
    let t := squareSum u
    let r : ℝ := 100 / 169
    r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re := by
  dsimp only
  have hp : BlockPositive (orbit V u) := orbit_positive hw.2.2.2
  have ht1 : (orbit V u).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have hprod_ux : orbit V u * orbit V x = orbit V (x * u) := by
    rw [orbit_prod hw.1, mul_comm u x]
  have hwr_herm : (orbit V u * orbit V x).IsHermitian := by rw [hprod_ux]; exact orbit_herm V _
  have hbalA : marginalA (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.1
  have hbalB : marginalB (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.2
  have hb3 := thm_fourth_bound3 hp ht1 hwr_herm hbalA hbalB α
  dsimp only at hb3
  rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at hb3
  set t := squareSum u
  set Z := frobSq (orbit V u - orbit V (u * u) - α • orbit V (x * u) - ((1 - t) / 9 : ℝ) • (1 : Big))
  have hZ_eq : Z = (∑ i : Fin 9, u i ^ 2 * (1 - α * x i - u i) ^ 2) - (1 - t) ^ 2 / 9 :=
    contactPair_Z_eq hw hbal α
  have hZ_nn : 0 ≤ Z := frobSq_nonneg _
  have hcoef : 5 / 4 + 1 / t ≤ (2.7 : ℝ) := by
    have ht_pos : 0 < t := by linarith
    have : 1 / t ≤ 1 / 0.697 := one_div_le_one_div_of_le (by norm_num) ht_lo
    linarith
  have h27 : (5 / 4 + 1 / t) * Z ≤ 2.7 * Z := mul_le_mul_of_nonneg_right hcoef hZ_nn
  rw [← hZ_eq] at hrem
  unfold Phi at hphi
  linarith

/-! ### Lemma `lem:spikes` (`G = 2` or `12`, `main.tex:2591-2631`) -/

/-- Interface hypothesis for `lem:three` (`ThreeLargest.lean`, proved in parallel). -/
def ThreeLargestHyp (u : Spec) : Prop :=
  (u 1 < 0 → -3 * u 1 ≤ u 6 + u 7 + u 8) ∧
  (0.38 ≤ -u 0 → 3 * (-u 0) - 2.7 * (1 + 2 * u 0) ^ 2 ≤ u 6 + u 7 + u 8) ∧
  (0.395 ≤ -u 0 → 3 * (-u 0) - 2.2 * (1 + 2 * u 0) ^ 2 ≤ u 6 + u 7 + u 8)

private theorem spikes_poly_id (v : ℝ) :
    let s := v + 1 / 2
    let b := (1 + s) / 7
    let a4 := 1 / 16 - (s ^ 2 - 1 / 4) ^ 2 / 2
    let a3 := s * (3 / 8 - s ^ 2 / 2)
    let h := 0.04 - 1.12 * a3 + 1.96 * a4 + 7 * b ^ 2 * (0.4 - b) ^ 2
    a4 + 7 * b ^ 4 + 2.7 * h - 0.8 * (1 / 4 + 7 * b ^ 2) =
      -(49598 + 53103 * v + 168638 * v ^ 2 + 816230 * v ^ 3 + 537689 * v ^ 4) / 171500 := by
  dsimp only; ring

private theorem spikes_rem_corners :
    ∀ rr ∈ ({(-0.354 : ℝ), 0.5} : Finset ℝ),
    ∀ bb ∈ ({(3 / 14 : ℝ), 0.244} : Finset ℝ),
    ∀ cc ∈ ({(0.4 : ℝ), 0.4} : Finset ℝ),
    remExpr 2.7 rr bb cc ≤ 0.8 := by
  intro rr hrr bb hbb cc hcc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrr hbb hcc
  rcases hrr with rfl | rfl <;> rcases hbb with rfl | rfl <;> rcases hcc with rfl | rfl <;>
    unfold remExpr <;> norm_num

private theorem spikes_endpoint_check {s goal : ℝ}
    (_hs_ge : 0.5 ≤ s)
    (_h1 : (49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
           816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 ≥ 0)
    (hlo : -(49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
             816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 < Phi goal - 0.8 * goal)
    (hhi : -(49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
             816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 < Phi 1 - 0.8 * 1)
    {t : ℝ} (ht1 : goal ≤ t) (ht2 : t ≤ 1) (hgl : goal < 1) :
    -(49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
      816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 < Phi t - 0.8 * t := by
  -- `Phi(t) - 0.8 t` is a concave quadratic (leading coeff `1/9 - 53/90 = -43/90 < 0`).
  let θ := (t - goal) / (1 - goal)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have ht_eq : t = (1 - θ) * goal + θ * 1 := by dsimp only [θ]; field_simp [(by linarith : 1 - goal ≠ 0)]; ring
  have hconc : (1 - θ) * (Phi goal - 0.8 * goal) + θ * (Phi 1 - 0.8 * 1) ≤ Phi t - 0.8 * t := by
    rw [ht_eq]
    have hdiff : Phi ((1 - θ) * goal + θ * 1) - 0.8 * ((1 - θ) * goal + θ * 1) -
        ((1 - θ) * (Phi goal - 0.8 * goal) + θ * (Phi 1 - 0.8 * 1)) =
        (43 / 90 : ℝ) * θ * (1 - θ) * (1 - goal) ^ 2 := by
      unfold Phi; ring
    nlinarith [mul_nonneg (mul_nonneg hθ0 hθ1) (sq_nonneg (1 - goal))]
  by_cases hθz : θ = 0
  · rw [hθz] at hconc; linarith
  · have hθp : 0 < θ := hθ0.lt_of_ne' hθz
    have h1' := mul_le_mul_of_nonneg_left hlo.le hθ1
    have h2' := mul_lt_mul_of_pos_left hhi hθp
    linarith

set_option maxHeartbeats 600000 in
/-- `a22886` Lemma `lem:spikes` (`G = 2` or `G = 12`): gives `t ≥ 0.697` and `eq:six-target`. -/
theorem lem_spikes {V : Frame} {u x : Spec}
    (hw : Joint.Witness V u) (hsq : squareSum u ≤ 1) (hbal : Joint.Balanced V u x)
    (h3 : ThreeLargestHyp u)
    {n m : ℝ} (hm0 : 0 ≤ m) (hmn : m ≤ n) (hnm : n ^ 2 + m ^ 2 = 1 / 4)
    (hu0 : u 0 = -n) (hu1 : u 1 = -m) (hu8 : u 8 ≤ 0.5)
    (hx_eq : ∀ i : Fin 9, x i = if i = 0 then 1 + 4 * n else if i = 1 then 1 + 4 * m else 1) :
    let t := squareSum u
    let r : ℝ := 100 / 169
    0.697 ≤ t ∧ r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re := by
  dsimp only
  have hn_hi : n ≤ 0.5 := by nlinarith only [hm0, hmn, hnm]
  have hn_lo : 1 / 8 ≤ n ^ 2 := by nlinarith only [hm0, hmn, hnm]
  have hsum_u : ∑ i : Fin 9, u i = 1 := hw.2.2.1
  let s := n + m
  have hs_lo : 0.5 ≤ s := by dsimp only [s]; nlinarith
  have hs_hi : s ≤ 0.708 := by
    dsimp only [s]; nlinarith [sq_nonneg (n - m)]
  let b := (1 + s) / 7
  have hb_lo : 3 / 14 ≤ b := by dsimp only [b]; linarith
  have hb_hi : b ≤ 0.244 := by dsimp only [b]; linarith
  -- Entry bounds for `i ≥ 2`: `u i ∈ [-0.354, 0.5]` (since `-m ≥ -1/√8 > -0.354` and `u 8 ≤ 0.5`).
  have hu2_lo (i : Fin 9) (hi : 2 ≤ i.val) : -0.354 ≤ u i := by
    have h1 : u 1 ≤ u i := hw.2.1 (by exact Fin.le_iff_val_le_val.mpr (by omega))
    have hm_hi : m ≤ 0.354 := by nlinarith
    linarith
  have hu_hi (i : Fin 9) : u i ≤ 0.5 :=
    (hw.2.1 (Fin.le_last i)).trans hu8
  -- Remainder inequality with `α = 0.6`, `d = 2.7`, `R_d = 0.8`.
  have hsum7 : ∑ i : Fin 7, u ⟨i.val + 2, by omega⟩ = ∑ _i : Fin 7, b := by
    have ht : ∑ i : Fin 9, u i = u 0 + u 1 + ∑ i : Fin 7, u ⟨i.val + 2, by omega⟩ := by
      rw [sum_univ_nine, Fin.sum_univ_seven]
      simp; ring
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [b, s]; linarith
  have hgroup := remainder_group_ordinary (u := fun i : Fin 7 => u ⟨i.val + 2, by omega⟩)
    (b := b) (β := 0.4) (d := 2.7) (Rd := 0.8) hsum7 (fun i =>
      remExpr_le_corners (by norm_num) (hu2_lo ⟨i.val + 2, by omega⟩ (by dsimp; omega)) (hu_hi _)
        hb_lo hb_hi le_rfl le_rfl spikes_rem_corners)
  have hrem_tot :
      (∑ i : Fin 9, u i ^ 4) +
        2.7 * ((∑ i : Fin 9, u i ^ 2 * (1 - 0.6 * x i - u i) ^ 2) - (1 - squareSum u) ^ 2 / 9) ≤
      (n ^ 4 + m ^ 4 + 7 * b ^ 4) +
        2.7 * ((n ^ 2 * (0.4 - 2.4 * n + n) ^ 2 + m ^ 2 * (0.4 - 2.4 * m + m) ^ 2 +
                7 * b ^ 2 * (0.4 - b) ^ 2) - (1 - squareSum u) ^ 2 / 9) +
        0.8 * (squareSum u - (n ^ 2 + m ^ 2 + 7 * b ^ 2)) := by
    have hsplit_q : ∑ i : Fin 9, (u i ^ 4 + 2.7 * u i ^ 2 * (1 - 0.6 * x i - u i) ^ 2) =
        (n ^ 4 + 2.7 * n ^ 2 * (0.4 - 2.4 * n + n) ^ 2) +
        (m ^ 4 + 2.7 * m ^ 2 * (0.4 - 2.4 * m + m) ^ 2) +
        ∑ i : Fin 7, (u ⟨i.val + 2, by omega⟩ ^ 4 +
          2.7 * u ⟨i.val + 2, by omega⟩ ^ 2 * (0.4 - u ⟨i.val + 2, by omega⟩) ^ 2) := by
      rw [sum_univ_nine, Fin.sum_univ_seven]
      simp only [hu0, hu1, hx_eq, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        show (⟨(0 : Fin 7).val + 2, by omega⟩ : Fin 9) = 2 from rfl,
        show (⟨(1 : Fin 7).val + 2, by omega⟩ : Fin 9) = 3 from rfl,
        show (⟨(2 : Fin 7).val + 2, by omega⟩ : Fin 9) = 4 from rfl,
        show (⟨(3 : Fin 7).val + 2, by omega⟩ : Fin 9) = 5 from rfl,
        show (⟨(4 : Fin 7).val + 2, by omega⟩ : Fin 9) = 6 from rfl,
        show (⟨(5 : Fin 7).val + 2, by omega⟩ : Fin 9) = 7 from rfl,
        show (⟨(6 : Fin 7).val + 2, by omega⟩ : Fin 9) = 8 from rfl]
      ring
    have hsplit_t : squareSum u = n ^ 2 + m ^ 2 + ∑ i : Fin 7, u ⟨i.val + 2, by omega⟩ ^ 2 := by
      simp only [squareSum, sum_univ_nine, Fin.sum_univ_seven, hu0, hu1,
        show (⟨(0 : Fin 7).val + 2, by omega⟩ : Fin 9) = 2 from rfl,
        show (⟨(1 : Fin 7).val + 2, by omega⟩ : Fin 9) = 3 from rfl,
        show (⟨(2 : Fin 7).val + 2, by omega⟩ : Fin 9) = 4 from rfl,
        show (⟨(3 : Fin 7).val + 2, by omega⟩ : Fin 9) = 5 from rfl,
        show (⟨(4 : Fin 7).val + 2, by omega⟩ : Fin 9) = 6 from rfl,
        show (⟨(5 : Fin 7).val + 2, by omega⟩ : Fin 9) = 7 from rfl,
        show (⟨(6 : Fin 7).val + 2, by omega⟩ : Fin 9) = 8 from rfl]
      ring
    have hgrp2 := hgroup.2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hgrp2
    have hsum_sep :
        (∑ i : Fin 9, u i ^ 4) + 2.7 * (∑ i : Fin 9, u i ^ 2 * (1 - 0.6 * x i - u i) ^ 2) =
        ∑ i : Fin 9, (u i ^ 4 + 2.7 * u i ^ 2 * (1 - 0.6 * x i - u i) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit_t]
    linarith [hsum_sep, hsplit_q, hgrp2]
  -- Simplify `Qb + 2.7 Hb - 0.8 tb` to the exact degree-4 polynomial in `s - 0.5`.
  have hpoly :
      (n ^ 4 + m ^ 4 + 7 * b ^ 4) +
        2.7 * (n ^ 2 * (0.4 - 2.4 * n + n) ^ 2 + m ^ 2 * (0.4 - 2.4 * m + m) ^ 2 +
               7 * b ^ 2 * (0.4 - b) ^ 2) -
        0.8 * (n ^ 2 + m ^ 2 + 7 * b ^ 2) =
      -(49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
        816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 := by
    have hnm_prod : n * m = (s ^ 2 - 1 / 4) / 2 := by
      dsimp only [s]; linear_combination -hnm / 2
    have ha4 : n ^ 4 + m ^ 4 = 1 / 16 - (s ^ 2 - 1 / 4) ^ 2 / 2 := by
      linear_combination (n ^ 2 + m ^ 2 + 1 / 4) * hnm -
        2 * (n * m + (s ^ 2 - 1 / 4) / 2) * hnm_prod
    have ha3 : n ^ 3 + m ^ 3 = s * (3 / 8 - s ^ 2 / 2) := by
      have : n ^ 3 + m ^ 3 = (n + m) * (n ^ 2 - n * m + m ^ 2) := by ring
      rw [this, show n + m = s from rfl, hnm_prod]; linear_combination s * hnm
    have hsimp : n ^ 2 * (0.4 - 2.4 * n + n) ^ 2 + m ^ 2 * (0.4 - 2.4 * m + m) ^ 2 =
        0.04 - 1.12 * (n ^ 3 + m ^ 3) + 1.96 * (n ^ 4 + m ^ 4) := by
      calc _ = 0.16 * (n ^ 2 + m ^ 2) - 1.12 * (n ^ 3 + m ^ 3) + 1.96 * (n ^ 4 + m ^ 4) := by ring
        _ = 0.04 - 1.12 * (n ^ 3 + m ^ 3) + 1.96 * (n ^ 4 + m ^ 4) := by rw [hnm]; ring
    rw [hsimp, ha3, ha4, hnm]
    have hp := spikes_poly_id (s - 0.5)
    dsimp only at hp
    dsimp only [b]
    linear_combination hp
  -- Cauchy-Schwarz lower bound on `t` from `z = (u 6 + u 7 + u 8)/3`:
  -- `t ≥ 1/4 + 3 z² + (1 + s - 3 z)² / 4`.
  set z := (u 6 + u 7 + u 8) / 3
  have hcs_t : 1 / 4 + 3 * z ^ 2 + (1 + s - 3 * z) ^ 2 / 4 ≤ squareSum u := by
    have h78 : u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2 ≥ 3 * z ^ 2 := by
      dsimp only [z]; nlinarith only [sq_nonneg (u 6 - u 7), sq_nonneg (u 6 - u 8), sq_nonneg (u 7 - u 8)]
    have h25_sum : u 2 + u 3 + u 4 + u 5 = 1 + s - 3 * z := by
      rw [sum_univ_nine] at hsum_u; dsimp only [s, z]; linarith only [hsum_u, hu0, hu1]
    have h25 : (u 2 + u 3 + u 4 + u 5) ^ 2 / 4 ≤ u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 := by
      nlinarith only [sq_nonneg (u 2 - u 3), sq_nonneg (u 2 - u 4), sq_nonneg (u 2 - u 5),
        sq_nonneg (u 3 - u 4), sq_nonneg (u 3 - u 5), sq_nonneg (u 4 - u 5)]
    rw [h25_sum] at h25
    rw [squareSum, sum_univ_nine, hu0, hu1, neg_sq, neg_sq]
    linarith only [hnm, h78, h25]
  -- Helper combining the lower-`s`, lower-`z` bound with `spikes_endpoint_check` + `exceptional_to_target`.
  have hfinish (s0 z0 goal : ℝ) (hs0_lo : 0.5 ≤ s0) (hs0_le : s0 ≤ s)
      (hz0_le : z0 ≤ z) (hgoal_lo : 0.697 ≤ goal) (hgoal_lt : goal < 1)
      (h3z : 3 * z0 ≤ 1 + s0)
      (hfloor : goal ≤ 1 / 4 + 3 * z0 ^ 2 + (1 + s0 - 3 * z0) ^ 2 / 4)
      (hmid_z : (1 + s) / 7 ≤ z0)
      (hep1 : -(49598 + 53103 * (s0 - 0.5) + 168638 * (s0 - 0.5) ^ 2 +
                816230 * (s0 - 0.5) ^ 3 + 537689 * (s0 - 0.5) ^ 4) / 171500 < Phi goal - 0.8 * goal)
      (hep2 : -(49598 + 53103 * (s0 - 0.5) + 168638 * (s0 - 0.5) ^ 2 +
                816230 * (s0 - 0.5) ^ 3 + 537689 * (s0 - 0.5) ^ 4) / 171500 < Phi 1 - 0.8 * 1) :
      0.697 ≤ squareSum u ∧
        (100 / 169 : ℝ) ^ 2 + (squareSum u - 100 / 169) ^ 2 < (tr4 (revA (orbit V u))).re := by
    have hz_step : 1 / 4 + 3 * z0 ^ 2 + (1 + s - 3 * z0) ^ 2 / 4 ≤
        1 / 4 + 3 * z ^ 2 + (1 + s - 3 * z) ^ 2 / 4 := by
      have hdiff : (3 * z ^ 2 + (1 + s - 3 * z) ^ 2 / 4) -
          (3 * z0 ^ 2 + (1 + s - 3 * z0) ^ 2 / 4) =
          (z - z0) * ((21 / 4) * (z + z0) - (3 / 2) * (1 + s)) := by ring
      have h1 : 0 ≤ (21 / 4) * (z + z0) - (3 / 2) * (1 + s) := by linarith only [hz0_le, hmid_z]
      have h2 : 0 ≤ z - z0 := by linarith only [hz0_le]
      nlinarith only [hdiff, h1, h2]
    have hs_step : 1 / 4 + 3 * z0 ^ 2 + (1 + s0 - 3 * z0) ^ 2 / 4 ≤
        1 / 4 + 3 * z0 ^ 2 + (1 + s - 3 * z0) ^ 2 / 4 := by
      have hdiff : (1 + s - 3 * z0) ^ 2 - (1 + s0 - 3 * z0) ^ 2 =
          (s - s0) * ((1 + s - 3 * z0) + (1 + s0 - 3 * z0)) := by ring
      have h1 : 0 ≤ s - s0 := by linarith only [hs0_le]
      have h2 : 0 ≤ (1 + s - 3 * z0) + (1 + s0 - 3 * z0) := by linarith only [hs0_le, h3z]
      nlinarith only [hdiff, h1, h2]
    have ht_ge : goal ≤ squareSum u := by linarith only [hfloor, hs_step, hz_step, hcs_t]
    have ht_hi : squareSum u ≤ 1 := hsq
    have hpoly_mono :
        -(49598 + 53103 * (s - 0.5) + 168638 * (s - 0.5) ^ 2 +
          816230 * (s - 0.5) ^ 3 + 537689 * (s - 0.5) ^ 4) / 171500 ≤
        -(49598 + 53103 * (s0 - 0.5) + 168638 * (s0 - 0.5) ^ 2 +
          816230 * (s0 - 0.5) ^ 3 + 537689 * (s0 - 0.5) ^ 4) / 171500 := by
      have hv0 : 0 ≤ s0 - 0.5 := by linarith only [hs0_lo]
      have hv : s0 - 0.5 ≤ s - 0.5 := by linarith only [hs0_le]
      have hp1 : (s0 - 0.5) ^ 2 ≤ (s - 0.5) ^ 2 := by nlinarith only [hv0, hv]
      have hp2 : (s0 - 0.5) ^ 3 ≤ (s - 0.5) ^ 3 := by nlinarith only [hv0, hv, hp1]
      have hp3 : (s0 - 0.5) ^ 4 ≤ (s - 0.5) ^ 4 := by nlinarith only [hv0, hv, hp1, hp2]
      linarith only [hv, hp1, hp2, hp3]
    have hsc := spikes_endpoint_check hs0_lo (by
      have hv0 : 0 ≤ s0 - 0.5 := by linarith only [hs0_lo]
      positivity) hep1 hep2 ht_ge ht_hi hgoal_lt
    have hphi : (n ^ 4 + m ^ 4 + 7 * b ^ 4) +
        2.7 * (n ^ 2 * (0.4 - 2.4 * n + n) ^ 2 + m ^ 2 * (0.4 - 2.4 * m + m) ^ 2 +
               7 * b ^ 2 * (0.4 - b) ^ 2) +
        0.8 * (squareSum u - (n ^ 2 + m ^ 2 + 7 * b ^ 2)) < Phi (squareSum u) := by
      linarith only [hpoly, hpoly_mono, hsc]
    exact ⟨hgoal_lo.trans ht_ge, exceptional_to_target hw hbal (hgoal_lo.trans ht_ge) hrem_tot hphi⟩
  -- Helper: `s = n + √(1/4 - n²)` decreases with `n` for `n ≥ 1/√8`.
  have hs_anti (n1 : ℝ) (hn1 : n ≤ n1) (hn1_hi : n1 ≤ 0.5) :
      n1 + Real.sqrt (1 / 4 - n1 ^ 2) ≤ s := by
    have hn_nn : 0 ≤ n := by linarith only [hm0, hmn]
    have hrad : 0 ≤ 1 / 4 - n1 ^ 2 := by nlinarith only [hn_nn, hn1, hn1_hi]
    have hm1 : Real.sqrt (1 / 4 - n1 ^ 2) ≤ m := by
      rw [Real.sqrt_le_iff]; exact ⟨hm0, by nlinarith only [hnm, hn_nn, hn1]⟩
    have hsq_r : Real.sqrt (1 / 4 - n1 ^ 2) ^ 2 = 1 / 4 - n1 ^ 2 := Real.sq_sqrt hrad
    have hsq_diff : (n1 - n) * (n1 + n) ≤ (m - Real.sqrt (1 / 4 - n1 ^ 2)) *
        (m + Real.sqrt (1 / 4 - n1 ^ 2)) := by
      nlinarith only [hnm, hsq_r]
    have hfac : m + Real.sqrt (1 / 4 - n1 ^ 2) ≤ n1 + n := by
      linarith only [hmn, hn1, hm1]
    have hstep : n1 - n ≤ m - Real.sqrt (1 / 4 - n1 ^ 2) := by
      by_cases h0 : n1 = n
      · rw [h0]
        have : Real.sqrt (1 / 4 - n ^ 2) = m := by
          rw [show 1 / 4 - n ^ 2 = m ^ 2 by linarith only [hnm], Real.sqrt_sq hm0]
        linarith only [this]
      · have hpos : 0 < n1 + n := by nlinarith only [hn_lo, hn_nn, hn1]
        have hmdiff : 0 ≤ m - Real.sqrt (1 / 4 - n1 ^ 2) := by linarith only [hm1]
        nlinarith only [hsq_diff, hfac, hpos, hmdiff]
    dsimp only [s]; linarith only [hstep]
  -- Split into the 4 intervals of `main.tex:2613-2620`.
  by_cases hc1 : n ≤ 0.395
  · have hs0 : 0.701 ≤ s := by
      have h1 := hs_anti 0.395 hc1 (by norm_num)
      have h2 : (0.306 : ℝ) ≤ Real.sqrt (1 / 4 - 0.395 ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith only [h1, h2]
    have hz0 : 0.324 ≤ z := by
      by_cases hn38 : n ≤ 0.38
      · have hm324 : 0.324 ≤ m := by nlinarith only [hnm, hm0, hmn, hn38]
        have hu1_neg : u 1 < 0 := by linarith only [hu1, hm324]
        have h31 := h3.1 hu1_neg
        dsimp only [z]; linarith only [h31, hu1, hm324]
      · push Not at hn38
        have h321 := h3.2.1 (by linarith only [hu0, hn38])
        rw [hu0] at h321
        have hq : 0.324 ≤ n - 0.9 * (1 - 2 * n) ^ 2 := by nlinarith only [hn38, hc1, sq_nonneg (n - 0.38)]
        dsimp only [z]; linarith only [h321, hq]
    exact hfinish 0.701 0.324 0.697 (by norm_num) hs0 hz0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [hs_hi]) (by unfold Phi; norm_num) (by unfold Phi; norm_num)
  · push Not at hc1
    by_cases hc2 : n ≤ 0.430
    · have hs0 : 0.685 ≤ s := by
        have h1 := hs_anti 0.430 hc2 (by norm_num)
        have h2 : (0.255 : ℝ) ≤ Real.sqrt (1 / 4 - 0.430 ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith only [h1, h2]
      have hz0 : 0.362 ≤ z := by
        have h322 := h3.2.2 (by linarith only [hu0, hc1])
        rw [hu0] at h322
        have hq : 0.362 ≤ n - (2.2 / 3) * (1 - 2 * n) ^ 2 := by nlinarith only [hc1, hc2, sq_nonneg (n - 0.395)]
        dsimp only [z]; linarith only [h322, hq]
      exact hfinish 0.685 0.362 0.732 (by norm_num) hs0 hz0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith only [hs_hi]) (by unfold Phi; norm_num) (by unfold Phi; norm_num)
    · push Not at hc2
      by_cases hc3 : n ≤ 0.470
      · have hs0 : 0.640 ≤ s := by
          have h1 := hs_anti 0.470 hc3 (by norm_num)
          have h2 : (0.170 : ℝ) ≤ Real.sqrt (1 / 4 - 0.470 ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith only [h1, h2]
        have hz0 : 0.415 ≤ z := by
          have h322 := h3.2.2 (by linarith only [hu0, hc2])
          rw [hu0] at h322
          have hq : 0.415 ≤ n - (2.2 / 3) * (1 - 2 * n) ^ 2 := by nlinarith only [hc2, hc3, sq_nonneg (n - 0.430)]
          dsimp only [z]; linarith only [h322, hq]
        exact hfinish 0.640 0.415 0.805 (by norm_num) hs0 hz0 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by linarith only [hs_hi]) (by unfold Phi; norm_num) (by unfold Phi; norm_num)
      · push Not at hc3
        have hz0 : 0.467 ≤ z := by
          have h322 := h3.2.2 (by linarith only [hu0, hc3])
          rw [hu0] at h322
          have hq : 0.467 ≤ n - (2.2 / 3) * (1 - 2 * n) ^ 2 := by nlinarith only [hc3, hn_hi, sq_nonneg (n - 0.470)]
          dsimp only [z]; linarith only [h322, hq]
        exact hfinish 0.5 0.467 0.906 (by norm_num) hs_lo hz0 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by linarith only [hs_hi]) (by unfold Phi; norm_num) (by unfold Phi; norm_num)

/-! ### Lemma `lem:five-gap` (`G = 5`, `main.tex:2633-2664`) -/

/-- The unique positive root of `4c³ + 4c² - 2c - 1 = 0` satisfies `0.585 < c < 0.5851`. -/
theorem five_gap_cubic_bounds {c : ℝ} (hc0 : 0 < c)
    (hroot : 4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1 = 0) :
    0.585 < c ∧ c < 0.5851 := by
  constructor
  · by_contra hle; push Not at hle
    by_cases hlow : c ≤ 0.3
    · have : 4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1 < 0 := by nlinarith [sq_nonneg c]
      linarith
    · push Not at hlow
      have hf : 4 * (0.585 : ℝ) ^ 3 + 4 * 0.585 ^ 2 - 2 * 0.585 - 1 < 0 := by norm_num
      have hdiff : (4 * 0.585 ^ 3 + 4 * 0.585 ^ 2 - 2 * 0.585 - 1) -
          (4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1) =
          (0.585 - c) * (4 * (0.585 ^ 2 + 0.585 * c + c ^ 2) + 4 * (0.585 + c) - 2) := by ring
      have hpos : 0 < 4 * (0.585 ^ 2 + 0.585 * c + c ^ 2) + 4 * (0.585 + c) - 2 := by nlinarith
      nlinarith
  · by_contra hge; push Not at hge
    have hf : 0 < 4 * (0.5851 : ℝ) ^ 3 + 4 * 0.5851 ^ 2 - 2 * 0.5851 - 1 := by norm_num
    have hdiff : (4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1) -
        (4 * 0.5851 ^ 3 + 4 * 0.5851 ^ 2 - 2 * 0.5851 - 1) =
        (c - 0.5851) * (4 * (c ^ 2 + 0.5851 * c + 0.5851 ^ 2) + 4 * (c + 0.5851) - 2) := by ring
    have hpos : 0 < 4 * (c ^ 2 + 0.5851 * c + 0.5851 ^ 2) + 4 * (c + 0.5851) - 2 := by nlinarith
    nlinarith

private theorem five_gap_lower_corners :
    ∀ rr ∈ ({(-0.5 : ℝ), 0.15} : Finset ℝ),
    ∀ bb ∈ ({(-0.147 : ℝ), -0.146, 0} : Finset ℝ),
    ∀ cc ∈ ({(-0.396 : ℝ), -0.394} : Finset ℝ),
    remExpr 2.7 rr bb cc ≤ 1.6 := by
  intro rr hrr bb hbb cc hcc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrr hbb hcc
  rcases hrr with rfl | rfl <;> rcases hbb with rfl | rfl | rfl <;> rcases hcc with rfl | rfl <;>
    unfold remExpr <;> norm_num

private theorem five_gap_upper_corners :
    ∀ rr ∈ ({(0 : ℝ), 0.547} : Finset ℝ),
    ∀ bb ∈ ({(0.396 : ℝ), 0.397} : Finset ℝ),
    ∀ cc ∈ ({(0.485 : ℝ), 0.486} : Finset ℝ),
    remExpr 2.7 rr bb cc ≤ 1.6 := by
  intro rr hrr bb hbb cc hcc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrr hbb hcc
  rcases hrr with rfl | rfl <;> rcases hbb with rfl | rfl <;> rcases hcc with rfl | rfl <;>
    unfold remExpr <;> norm_num

set_option maxHeartbeats 600000 in
/-- `a22886` Lemma `lem:five-gap` (`G = 5`): gives `t > 0.7135` and `eq:six-target`. -/
theorem lem_five_gap {V : Frame} {u x : Spec}
    (hw : Joint.Witness V u) (hsq : squareSum u ≤ 1) (hbal : Joint.Balanced V u x)
    (hu4_nn : 0 ≤ u 4)
    {c : ℝ} (hc0 : 0 < c) (hroot : 4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1 = 0)
    (hu0_lo : -0.5 ≤ u 0) (hu4_hi : u 4 ≤ 0.15) (hu8_hi : u 8 ≤ 0.547)
    (hN5 : u 0 + u 1 + u 2 + u 3 + u 4 = -c)
    (hx_eq : ∀ i : Fin 9, x i = if i.val < 5 then 1 + c else c) :
    let t := squareSum u
    let r : ℝ := 100 / 169
    0.7135 < t ∧ r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re := by
  dsimp only
  obtain ⟨hc_lo, hc_hi⟩ := five_gap_cubic_bounds hc0 hroot
  have hsum_u : ∑ i : Fin 9, u i = 1 := hw.2.2.1
  have hsum4 : u 5 + u 6 + u 7 + u 8 = 1 + c := by
    rw [sum_univ_nine] at hsum_u; linarith
  let b1 := -c / 4
  let b2 := (1 + c) / 4
  have hb1_lo : -0.147 ≤ b1 := by dsimp only [b1]; linarith
  have hb1_hi : b1 ≤ -0.146 := by dsimp only [b1]; linarith
  have hb2_lo : 0.396 ≤ b2 := by dsimp only [b2]; linarith
  have hb2_hi : b2 ≤ 0.397 := by dsimp only [b2]; linarith
  have hβ1_lo : -0.396 ≤ 1 - 0.88 * (1 + c) := by linarith
  have hβ1_hi : 1 - 0.88 * (1 + c) ≤ -0.394 := by linarith
  have hβ2_lo : 0.485 ≤ 1 - 0.88 * c := by linarith
  have hβ2_hi : 1 - 0.88 * c ≤ 0.486 := by linarith
  have hderiv : 2 * b1 ^ 2 + 2.7 * ((1 - 0.88 * (1 + c)) - b1) *
      ((1 - 0.88 * (1 + c)) - 2 * b1) ≤ 1.6 := by
    nlinarith [sq_nonneg (c - 0.585)]
  have hlo_group := remainder_group_adjusted5
    (u := fun i : Fin 5 => u ⟨i.val, by omega⟩)
    (b := b1) (β := 1 - 0.88 * (1 + c)) (d := 2.7) (Rd := 1.6)
    (by dsimp only [b1]; linarith) hu4_nn
    (by
      change u 0 + u 1 + u 2 + u 3 + u 4 = 4 * b1
      dsimp only [b1]; linarith [hN5])
    (fun i => remExpr_le_corners (by norm_num)
      (hu0_lo.trans (hw.2.1 (Fin.zero_le _)))
      ((hw.2.1 (Fin.le_iff_val_le_val.mpr (by omega : i.val ≤ 4))).trans hu4_hi)
      hb1_lo hb1_hi hβ1_lo hβ1_hi
      (fun rr hrr bb hbb cc hcc => five_gap_lower_corners rr hrr bb (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbb ⊢
        rcases hbb with rfl | rfl
        · left; rfl
        · right; left; rfl) cc hcc))
    (remExpr_le_corners (by norm_num)
      (hu0_lo.trans (hw.2.1 (Fin.zero_le _))) hu4_hi
      le_rfl le_rfl hβ1_lo hβ1_hi
      (fun rr hrr bb hbb cc hcc => five_gap_lower_corners rr hrr bb (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbb ⊢
        rcases hbb with rfl | rfl <;> (right; right; rfl)) cc hcc))
    hderiv
  have hhi_group := remainder_group_ordinary
    (u := fun i : Fin 4 => u ⟨i.val + 5, by omega⟩)
    (b := b2) (β := 1 - 0.88 * c) (d := 2.7) (Rd := 1.6)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Fin.sum_univ_four,
        show (⟨(0 : Fin 4).val + 5, by omega⟩ : Fin 9) = 5 from rfl,
        show (⟨(1 : Fin 4).val + 5, by omega⟩ : Fin 9) = 6 from rfl,
        show (⟨(2 : Fin 4).val + 5, by omega⟩ : Fin 9) = 7 from rfl,
        show (⟨(3 : Fin 4).val + 5, by omega⟩ : Fin 9) = 8 from rfl]
      dsimp only [b2]; linarith only [hsum4])
    (fun i => remExpr_le_corners (by norm_num)
      (hu4_nn.trans (hw.2.1 (Fin.le_iff_val_le_val.mpr (by omega : 4 ≤ i.val + 5))))
      ((hw.2.1 (Fin.le_last _)).trans hu8_hi)
      hb2_lo hb2_hi hβ2_lo hβ2_hi five_gap_upper_corners)
  have htb_gt : 0.7135 < 4 * b1 ^ 2 + 4 * b2 ^ 2 := by
    dsimp only [b1, b2]; nlinarith only [hc_lo, hc_hi]
  have hsplit_sq : squareSum u = (∑ i : Fin 5, u ⟨i.val, by omega⟩ ^ 2) +
      (∑ i : Fin 4, u ⟨i.val + 5, by omega⟩ ^ 2) := by
    simp only [squareSum, sum_univ_nine, Fin.sum_univ_five, Fin.sum_univ_four,
      show (⟨(0 : Fin 5).val, by omega⟩ : Fin 9) = 0 from rfl,
      show (⟨(1 : Fin 5).val, by omega⟩ : Fin 9) = 1 from rfl,
      show (⟨(2 : Fin 5).val, by omega⟩ : Fin 9) = 2 from rfl,
      show (⟨(3 : Fin 5).val, by omega⟩ : Fin 9) = 3 from rfl,
      show (⟨(4 : Fin 5).val, by omega⟩ : Fin 9) = 4 from rfl,
      show (⟨(0 : Fin 4).val + 5, by omega⟩ : Fin 9) = 5 from rfl,
      show (⟨(1 : Fin 4).val + 5, by omega⟩ : Fin 9) = 6 from rfl,
      show (⟨(2 : Fin 4).val + 5, by omega⟩ : Fin 9) = 7 from rfl,
      show (⟨(3 : Fin 4).val + 5, by omega⟩ : Fin 9) = 8 from rfl]
    ring
  have ht_gt : 0.7135 < squareSum u := by
    have hg1 := hlo_group.1
    have hg2 := hhi_group.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hg2
    linarith only [htb_gt, hsplit_sq, hg1, hg2]
  have hQbHb : 4 * (b1 ^ 4 + 2.7 * b1 ^ 2 * ((1 - 0.88 * (1 + c)) - b1) ^ 2) +
      4 * (b2 ^ 4 + 2.7 * b2 ^ 2 * ((1 - 0.88 * c) - b2) ^ 2) < 0.130 := by
    have hb1_sq : b1 ^ 2 ≤ 0.147 ^ 2 := by nlinarith only [hb1_lo, hb1_hi]
    have hb1_4 : b1 ^ 4 ≤ 0.147 ^ 4 := by nlinarith only [hb1_sq, sq_nonneg b1]
    have hd1_sq : ((1 - 0.88 * (1 + c)) - b1) ^ 2 ≤ 0.250 ^ 2 := by
      nlinarith only [hβ1_lo, hβ1_hi, hb1_lo, hb1_hi]
    have hp1 : b1 ^ 2 * ((1 - 0.88 * (1 + c)) - b1) ^ 2 ≤ 0.147 ^ 2 * 0.250 ^ 2 := by
      nlinarith only [hb1_sq, hd1_sq, sq_nonneg b1, sq_nonneg ((1 - 0.88 * (1 + c)) - b1)]
    have hb2_sq : b2 ^ 2 ≤ 0.397 ^ 2 := by nlinarith only [hb2_lo, hb2_hi]
    have hb2_4 : b2 ^ 4 ≤ 0.397 ^ 4 := by nlinarith only [hb2_sq, sq_nonneg b2]
    have hd2_sq : ((1 - 0.88 * c) - b2) ^ 2 ≤ 0.090 ^ 2 := by
      nlinarith only [hβ2_lo, hβ2_hi, hb2_lo, hb2_hi]
    have hp2 : b2 ^ 2 * ((1 - 0.88 * c) - b2) ^ 2 ≤ 0.397 ^ 2 * 0.090 ^ 2 := by
      nlinarith only [hb2_sq, hd2_sq, sq_nonneg b2, sq_nonneg ((1 - 0.88 * c) - b2)]
    linarith only [hb1_4, hp1, hb2_4, hp2]
  have hrem_tot :
      (∑ i : Fin 9, u i ^ 4) +
        2.7 * ((∑ i : Fin 9, u i ^ 2 * (1 - 0.88 * x i - u i) ^ 2) - (1 - squareSum u) ^ 2 / 9) ≤
      (4 * b1 ^ 4 + 4 * b2 ^ 4) +
        2.7 * ((4 * b1 ^ 2 * ((1 - 0.88 * (1 + c)) - b1) ^ 2 +
                4 * b2 ^ 2 * ((1 - 0.88 * c) - b2) ^ 2) - (1 - squareSum u) ^ 2 / 9) +
        1.6 * (squareSum u - (4 * b1 ^ 2 + 4 * b2 ^ 2)) := by
    have hsplit_q :
        (∑ i : Fin 9, u i ^ 4) + 2.7 * (∑ i : Fin 9, u i ^ 2 * (1 - 0.88 * x i - u i) ^ 2) =
        (∑ i : Fin 5, (u ⟨i.val, by omega⟩ ^ 4 +
          2.7 * u ⟨i.val, by omega⟩ ^ 2 * ((1 - 0.88 * (1 + c)) - u ⟨i.val, by omega⟩) ^ 2)) +
        (∑ i : Fin 4, (u ⟨i.val + 5, by omega⟩ ^ 4 +
          2.7 * u ⟨i.val + 5, by omega⟩ ^ 2 * ((1 - 0.88 * c) - u ⟨i.val + 5, by omega⟩) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, sum_univ_nine,
        Fin.sum_univ_five, Fin.sum_univ_four]
      simp only [
        show (⟨(0 : Fin 5).val, by omega⟩ : Fin 9) = 0 from rfl,
        show (⟨(1 : Fin 5).val, by omega⟩ : Fin 9) = 1 from rfl,
        show (⟨(2 : Fin 5).val, by omega⟩ : Fin 9) = 2 from rfl,
        show (⟨(3 : Fin 5).val, by omega⟩ : Fin 9) = 3 from rfl,
        show (⟨(4 : Fin 5).val, by omega⟩ : Fin 9) = 4 from rfl,
        show (⟨(0 : Fin 4).val + 5, by omega⟩ : Fin 9) = 5 from rfl,
        show (⟨(1 : Fin 4).val + 5, by omega⟩ : Fin 9) = 6 from rfl,
        show (⟨(2 : Fin 4).val + 5, by omega⟩ : Fin 9) = 7 from rfl,
        show (⟨(3 : Fin 4).val + 5, by omega⟩ : Fin 9) = 8 from rfl]
      simp only [hx_eq]
      norm_num
      ring
    have hg1 := hlo_group.2
    have hg2 := hhi_group.2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hg2
    linarith only [hsplit_sq, hsplit_q, hg1, hg2]
  have hphi_lt : 0.130 + 1.6 * (squareSum u - 0.7135) < Phi (squareSum u) := by
    set t := squareSum u
    have h1 : 0.130 < Phi 0.7135 := by unfold Phi; norm_num
    have h2 : 0.130 + 1.6 * (1 - 0.7135) < Phi 1 := by unfold Phi; norm_num
    have ht_hi : t ≤ 1 := hsq
    let θ := (t - 0.7135) / (1 - 0.7135)
    have hθp : 0 < θ := div_pos (by linarith only [ht_gt]) (by norm_num)
    have hθ0 : 0 ≤ θ := hθp.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith only [ht_hi])
      linarith only [this]
    have hteq : t = (1 - θ) * 0.7135 + θ * 1 := by dsimp only [θ]; ring
    have hconc : (1 - θ) * Phi 0.7135 + θ * Phi 1 ≤ Phi t := by
      rw [hteq]
      have hdiff : Phi ((1 - θ) * 0.7135 + θ * 1) -
          ((1 - θ) * Phi 0.7135 + θ * Phi 1) =
          (43 / 90 : ℝ) * θ * (1 - θ) * (1 - 0.7135) ^ 2 := by
        unfold Phi; ring
      have hmul := mul_nonneg hθ0 hθ1
      nlinarith only [hdiff, hmul]
    have hm1 := mul_le_mul_of_nonneg_left h1.le hθ1
    have hm2 := mul_lt_mul_of_pos_left h2 hθp
    linarith only [hm1, hm2, hteq, hconc]
  have hphi : (4 * b1 ^ 4 + 4 * b2 ^ 4) +
      2.7 * (4 * b1 ^ 2 * ((1 - 0.88 * (1 + c)) - b1) ^ 2 +
             4 * b2 ^ 2 * ((1 - 0.88 * c) - b2) ^ 2) +
      1.6 * (squareSum u - (4 * b1 ^ 2 + 4 * b2 ^ 2)) < Phi (squareSum u) := by
    linarith only [hQbHb, htb_gt, hphi_lt]
  exact ⟨ht_gt, exceptional_to_target hw hbal (by linarith only [ht_gt]) hrem_tot hphi⟩

#print axioms remainder_pointwise_id
#print axioms contactPair_Z_eq
#print axioms remainder_group_ordinary
#print axioms remainder_group_adjusted5
#print axioms exceptional_to_target
#print axioms lem_spikes
#print axioms five_gap_cubic_bounds
#print axioms lem_five_gap
end Qutrit.Six
