import ConditionalChecker
import ConditionalBlocks

/-! Complete mathematical soundness proof for `ConditionalChecker.lean` (`a22886` Lemma
`lem:extensions` / `checks/conditional.py`):

1. `checkRow_sound`: Pure real-arithmetic soundness of the fixed-point box checker
   `ConditionalChecker.checkRow` for any scalar tuple `(g, b, s, U0, h, J_K_sq, S_sq, K2)`
   satisfying the inequalities of `lem:blocks` and `lem:physical`.
2. `lem_extensions_of_checkRow`: Full matrix-level theorem turning any verified
   `checkRow gLo gHi e k tree = true` into `frobSq K ≤ (k : ℝ) / 10^8` for every
   trace-one conditional form `K` at a Schmidt top eigenvector `X` such that
   `P_X + e • K` is block positive. -/

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real Kronecker ComplexConjugate BigOperators

namespace Qutrit.ConditionalSoundness
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.ConditionalBlocks
  Qutrit.ConditionalChecker

abbrev SR : ℝ := (S : ℝ)

private theorem SR_pos : (0 : ℝ) < SR := by norm_num [SR, S]
private theorem S_pos : (0 : Int) < S := by decide

/-! ### 1. Exact rounding lemmas for `Int.fdiv`, `d`, `u`, `div`, `qu` -/

private theorem fdiv_mul_le_self (x : Int) {b : Int} (hb : 0 < b) :
    ((Int.fdiv x b : Int) : ℝ) * (b : ℝ) ≤ (x : ℝ) := by
  have h : Int.fdiv x b * b ≤ x := by
    have h1 := Int.mul_fdiv_add_fmod x b
    have h2 : 0 ≤ Int.fmod x b := Int.fmod_nonneg_of_pos x hb
    have h3 : Int.fdiv x b * b = b * Int.fdiv x b := Int.mul_comm _ _
    omega
  exact_mod_cast h

private theorem self_lt_succ_fdiv_mul (x : Int) {b : Int} (hb : 0 < b) :
    (x : ℝ) < (((Int.fdiv x b + 1 : Int) : ℝ)) * (b : ℝ) := by
  have h : x < (Int.fdiv x b + 1) * b := by
    have h1 := Int.mul_fdiv_add_fmod x b
    have h2 : Int.fmod x b < b := Int.fmod_lt_of_pos x hb
    nlinarith
  exact_mod_cast h

private theorem ceil_fdiv_ge (x : Int) {b : Int} (hb : 0 < b) :
    (x : ℝ) ≤ ((Int.fdiv (x + b - 1) b : Int) : ℝ) * (b : ℝ) := by
  have h : x ≤ Int.fdiv (x + b - 1) b * b := by
    have h1 := Int.mul_fdiv_add_fmod (x + b - 1) b
    have h2 : Int.fmod (x + b - 1) b < b := Int.fmod_lt_of_pos (x + b - 1) hb
    nlinarith
  exact_mod_cast h

private theorem d_le (a b : Int) :
    ((d a b : Int) : ℝ) / SR ≤ ((a : ℝ) / SR) * ((b : ℝ) / SR) := by
  have hS := SR_pos
  have h := fdiv_mul_le_self (a * b) S_pos
  push_cast at h
  rw [div_le_iff₀ hS]
  have : ((a : ℝ) / SR) * ((b : ℝ) / SR) * SR = (a : ℝ) * (b : ℝ) / SR := by
    field_simp [hS.ne']
  rw [this, le_div_iff₀ hS]
  exact h

private theorem le_u (a b : Int) :
    ((a : ℝ) / SR) * ((b : ℝ) / SR) ≤ ((u a b : Int) : ℝ) / SR := by
  have hS := SR_pos
  have h := ceil_fdiv_ge (a * b) S_pos
  push_cast at h
  rw [le_div_iff₀ hS]
  have : ((a : ℝ) / SR) * ((b : ℝ) / SR) * SR = (a : ℝ) * (b : ℝ) / SR := by
    field_simp [hS.ne']
  rw [this, div_le_iff₀ hS]
  exact h

private theorem le_div (a : Int) {b : Int} (hb : 0 < b) :
    ((a : ℝ) / SR) / ((b : ℝ) / SR) ≤ ((div a b : Int) : ℝ) / SR := by
  have hS := SR_pos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h := ceil_fdiv_ge (a * S) hb
  push_cast at h
  have h1 : ((a : ℝ) / SR) / ((b : ℝ) / SR) = (a : ℝ) / (b : ℝ) := by
    field_simp [hS.ne', hbr.ne']
  rw [h1, div_le_div_iff₀ hbr hS]
  exact h

private theorem le_qu (a : Int) : ((a : ℝ) / SR) ^ 2 ≤ ((qu a : Int) : ℝ) / SR := by
  rw [sq]; exact le_u a a

private theorem one_add_div_S (x : Int) : ((S + x : Int) : ℝ) / SR = 1 + (x : ℝ) / SR := by
  push_cast; field_simp [SR_pos.ne']

private theorem quad_max_convex (α β γ uLo uHi t : ℝ)
    (h1 : uLo ≤ t) (h2 : t ≤ uHi) :
    (max 0 (α + β * t)) ^ 2 + γ * t ≤
      max ((max 0 (α + β * uLo)) ^ 2 + γ * uLo) ((max 0 (α + β * uHi)) ^ 2 + γ * uHi) := by
  by_cases heq : uLo = uHi
  · have ht : t = uLo := le_antisymm (by linarith) h1
    subst ht; exact le_max_left _ _
  · have hlen : 0 < uHi - uLo := by
      have : uLo ≤ uHi := le_trans h1 h2
      exact lt_of_le_of_ne this heq |> sub_pos.mpr
    let lam : ℝ := (t - uLo) / (uHi - uLo)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hlen.le
    have hlam1 : lam ≤ 1 := (div_le_one hlen).mpr (by linarith)
    have ht_eq : t = (1 - lam) * uLo + lam * uHi := by
      dsimp only [lam]; field_simp [hlen.ne']; ring
    let x0 := max 0 (α + β * uLo)
    let x1 := max 0 (α + β * uHi)
    have hx0 : 0 ≤ x0 := le_max_left _ _
    have hx1 : 0 ≤ x1 := le_max_left _ _
    have hlin : α + β * t = (1 - lam) * (α + β * uLo) + lam * (α + β * uHi) := by
      rw [ht_eq]; ring
    have hmax_le : max 0 (α + β * t) ≤ (1 - lam) * x0 + lam * x1 := by
      refine max_le (add_nonneg (mul_nonneg (by linarith) hx0) (mul_nonneg hlam0 hx1)) ?_
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0)
    have hsq_le : (max 0 (α + β * t)) ^ 2 ≤ ((1 - lam) * x0 + lam * x1) ^ 2 := by
      have := mul_self_le_mul_self (le_max_left _ _) hmax_le
      simpa [sq] using this
    have hconv : ((1 - lam) * x0 + lam * x1) ^ 2 ≤ (1 - lam) * x0 ^ 2 + lam * x1 ^ 2 := by
      have : (1 - lam) * x0 ^ 2 + lam * x1 ^ 2 - ((1 - lam) * x0 + lam * x1) ^ 2 =
          lam * (1 - lam) * (x0 - x1) ^ 2 := by ring
      have hnn : 0 ≤ lam * (1 - lam) * (x0 - x1) ^ 2 :=
        mul_nonneg (mul_nonneg hlam0 (by linarith)) (sq_nonneg _)
      linarith
    have hcomb : (max 0 (α + β * t)) ^ 2 + γ * t ≤
        (1 - lam) * (x0 ^ 2 + γ * uLo) + lam * (x1 ^ 2 + γ * uHi) := by
      have hgt : γ * t = (1 - lam) * (γ * uLo) + lam * (γ * uHi) := by rw [ht_eq]; ring
      linarith [hsq_le, hconv, hgt]
    have hM := max_le_iff.mp (le_refl (max (x0 ^ 2 + γ * uLo) (x1 ^ 2 + γ * uHi)))
    nlinarith [hcomb, hlam0, hlam1, hM.1, hM.2]

/-! ### 2. Scalar soundness of `leafOK` and `checkTree` -/

/-- Exact scalar inequalities from `lem:blocks` + `lem:physical` for a trace-one conditional form
`K` with block-positive extension `P_X + e • K` at top eigenvalue `1`. -/
structure ExtHyp (g e K2 : ℝ) where
  b : ℝ
  s : ℝ
  U0 : ℝ
  h : ℝ
  JK2 : ℝ
  S2 : ℝ
  hb0 : 0 ≤ b
  hb2 : b ≤ 2
  hs_lo : -1 ≤ s
  hs_hi : s ≤ 1
  hs_c : s ≤ 1 - b
  hU0_nn : 0 ≤ U0
  hU0_le : 2 * U0 ≤ b
  hh_nn : 0 ≤ h
  hΔ_nn : 0 ≤ g ^ 2 / (1 + g ^ 2) * (1 - e * s)
  hΔ_le1 : g ^ 2 / (1 + g ^ 2) * (1 - e * s) ≤ 1
  hc'_nn : 0 ≤ (1 - b) + g ^ 2 / (1 + g ^ 2) * (1 - e * s) / e
  h2gh : 2 * g * h ≤ (1 - b) + g ^ 2 * s + 2 * g * U0
  hh_phys : g ^ 2 / (1 + g ^ 2) * (1 - e * s) / g + e * h ≤
    Real.sqrt ((1 - g ^ 2 / (1 + g ^ 2) * (1 - e * s)) *
      (e * ((1 - b) + g ^ 2 / (1 + g ^ 2) * (1 - e * s) / e))) + e * U0
  hJK_blocks : JK2 ≤ b * ((1 - b) + g ^ 2 * s + 2 * g * U0 + 2 * g * h)
  hJK_phys : JK2 ≤ b * (1 + g ^ 2) * ((1 - b) + g ^ 2 / (1 + g ^ 2) * (1 - e * s) / e)
  hJK_comb : (2 + g ^ 2) * JK2 ≤
    b * ((1 - b) + g ^ 2 * s + 2 * g * U0 + 2 * g * h) +
    b * (1 + g ^ 2) * ((1 - b) + g ^ 2 / (1 + g ^ 2) * (1 - e * s) / e)
  hS2 : S2 ≤ ((1 - b) + g ^ 2 * s + 2 * g * U0) ^ 2 -
    2 * g * U0 * (1 + g ^ 2) * s - g ^ 2 * (2 + g ^ 2) * s ^ 2
  hK2 : K2 ≤ b ^ 2 + 2 * (h ^ 2 - U0 ^ 2) + 2 * JK2 + S2

private def jExpr (A P c aa AA T h : Int) : Int :=
  let J1 := T + 2 * u A h
  let J2 := div c (S - P)
  let J3 := div (u c (S + AA) + J1) (2 * S + aa)
  min J1 (min J2 J3)

private def zExpr (A b B s R' aa AA tau z T j : Int) : Int :=
  let H_int := 2 * (if j ≥ 0 then u j (j + B) else u j (j + b))
  let tau0 := max 0 tau
  let rem1 := u T T - min (d z (d (S + aa) s)) (d z (d (S + AA) s))
  let rem2 := if s > 0 then max rem1 (u tau0 tau0) else rem1
  let x := if s * R' ≥ 0 then min (Int.ofNat s.natAbs) (Int.ofNat R'.natAbs) else 0
  let corr := d (d aa (2 * S + aa)) (d x x)
  let rem := rem2 - corr
  if j < 0 then
    let H0 := -2 * d j j
    let z0 := -2 * d A j
    let rem0 := qu (max 0 (tau + z0)) + max 0 (-d z0 (d (S + AA) s)) - corr
    max (H_int + rem) (H0 + rem0)
  else H_int + rem

private theorem leafOK_extract {a A b B s R e k : Int} {r : Nat}
    {R' p AA P C L c ag tt aa tau rad j1 j2 j z T h : Int}
    (h1 : ¬ s > S - b)
    (hR' : R' = min R (S - b))
    (hp : p = Int.fdiv (a * a * S) (S * S + a * a))
    (hAA : AA = u A A)
    (hP : P = div AA (S + AA))
    (hC : C = S - b)
    (hL : L = max 0 (u P (S - d e s)))
    (hc : c = C + div L e)
    (h2 : ¬ c < 0)
    (hag : ag = d p (S - u e R'))
    (htt : tt = d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e R'))
    (haa : aa = d a a)
    (htau : tau = C + max (u aa R') (u AA R'))
    (hrad : rad = u (S - ag) (u c e))
    (hj1 : j1 = div ((r : Int) - tt) e)
    (hj2 : j2 = div tau (2 * (if tau > 0 then a else A)))
    (hj : j = min j1 j2)
    (hz : z = u A B)
    (hT : T = tau + z)
    (hh : h = j + Int.fdiv (B + 1) 2)
    (hok : leafOK a A b B s R e k r = true) :
    (rad * S ≤ (r : Int) * (r : Int)) ∧
    (¬ (h < 0 ∨ T < 0) →
      u B B + 2 * u B (jExpr A P c aa AA T h) + zExpr A b B s R' aa AA tau z T j ≤ k) := by
  subst hR' hp hAA hP hC hL hc hag htt haa htau hrad hj1 hj2 hj hz hT hh
  unfold leafOK at hok
  rw [if_neg h1] at hok
  dsimp only at hok
  rw [if_neg h2] at hok
  by_cases h3 : (min (div ((r : Int) - d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e (min R (S - b)))) e)
      (div (S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))))
        (2 * if S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) > 0 then a else A)) +
      Int.fdiv (B + 1) 2) < 0 ∨
      (S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) + u A B) < 0
  · have h3t : (decide ((min (div ((r : Int) - d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e (min R (S - b)))) e)
        (div (S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))))
          (2 * if S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) > 0 then a else A)) +
        Int.fdiv (B + 1) 2) < 0) ||
        decide ((S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) + u A B) < 0)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h3
    rw [if_pos h3t] at hok
    exact ⟨of_decide_eq_true hok, fun hno => False.elim (hno h3)⟩
  · have h3f : (decide ((min (div ((r : Int) - d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e (min R (S - b)))) e)
        (div (S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))))
          (2 * if S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) > 0 then a else A)) +
        Int.fdiv (B + 1) 2) < 0) ||
        decide ((S - b + max (u (d a a) (min R (S - b))) (u (u A A) (min R (S - b))) + u A B) < 0)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; exact not_or.mp h3
    rw [if_neg (by rw [h3f]; decide)] at hok
    exact ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hok).1,
      fun _ => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hok).2⟩

set_option maxHeartbeats 800000 in
private theorem zExpr_sound {a A b B s R' aa AA tau z T j : Int}
    (ha_pos : 0 < a) (hA_pos : 0 < A) (hsR' : s ≤ R') (hAA_nn : 0 ≤ AA) (hT0_i : 0 ≤ T)
    (haa_def : aa = d a a) (hT_def : T = tau + z)
    {g ev K2 : ℝ} (hH : ExtHyp g ev K2)
    (hg_pos : 0 < g) (hg_hi : g ≤ (A : ℝ) / SR)
    (hb_lo : (b : ℝ) / SR ≤ hH.b) (hb_hi : hH.b ≤ (B : ℝ) / SR)
    (hs_lo : (s : ℝ) / SR ≤ hH.s) (hs_R' : hH.s ≤ (R' : ℝ) / SR)
    (haa_le : (aa : ℝ) / SR ≤ g ^ 2) (hAA_ge : g ^ 2 ≤ (AA : ℝ) / SR)
    (htau_le : (1 - hH.b) + g ^ 2 * hH.s ≤ (tau : ℝ) / SR)
    (hj_ge : hH.h - hH.U0 ≤ (j : ℝ) / SR)
    (hz_le : 2 * g * hH.U0 ≤ (z : ℝ) / SR)
    (hgb_le : g * hH.b ≤ (z : ℝ) / SR)
    (hτ_nn : 0 ≤ ((1 - hH.b) + g ^ 2 * hH.s) + 2 * g * hH.U0) :
    2 * (hH.h ^ 2 - hH.U0 ^ 2) + hH.S2 ≤ (zExpr A b B s R' aa AA tau z T j : ℝ) / SR := by
  have hS := SR_pos
  have h1g2_pos : 0 < 1 + g ^ 2 := by positivity
  let tau_true : ℝ := (1 - hH.b) + g ^ 2 * hH.s
  have hz_nn : 0 ≤ 2 * g * hH.U0 := mul_nonneg (by linarith only [hg_pos]) hH.hU0_nn
  let H_int : Int := 2 * (if j ≥ 0 then u j (j + B) else u j (j + b))
  let tau0 : Int := max 0 tau
  let rem1 : Int := u T T - min (d z (d (S + aa) s)) (d z (d (S + AA) s))
  let rem2 : Int := if s > 0 then max rem1 (u tau0 tau0) else rem1
  let x : Int := if s * R' ≥ 0 then min (Int.ofNat s.natAbs) (Int.ofNat R'.natAbs) else 0
  let corr : Int := d (d aa (2 * S + aa)) (d x x)
  let rem : Int := rem2 - corr
  let Z : Int := zExpr A b B s R' aa AA tau z T j
  have haa_nn_i : 0 ≤ aa := by
    rw [haa_def]; exact Int.fdiv_nonneg (mul_nonneg ha_pos.le ha_pos.le) S_pos.le
  have hcorr_le : (corr : ℝ) / SR ≤ g ^ 2 * (2 + g ^ 2) * hH.s ^ 2 := by
    have haa_nn : 0 ≤ (aa : ℝ) / SR := div_nonneg (by exact_mod_cast haa_nn_i) hS.le
    have h2aa_le : ((2 * S + aa : Int) : ℝ) / SR ≤ 2 + g ^ 2 := by
      have : ((2 * S + aa : Int) : ℝ) / SR = 2 + (aa : ℝ) / SR := by push_cast; field_simp [hS.ne']
      linarith only [haa_le, this]
    have h1' : ((d aa (2 * S + aa) : Int) : ℝ) / SR ≤ g ^ 2 * (2 + g ^ 2) :=
      (d_le aa (2 * S + aa)).trans
        ((mul_le_mul_of_nonneg_right haa_le (by
          have : ((2 * S + aa : Int) : ℝ) / SR = 2 + (aa : ℝ) / SR := by push_cast; field_simp [hS.ne']
          linarith only [haa_nn, this])).trans (mul_le_mul_of_nonneg_left h2aa_le (sq_nonneg g)))
    have hx_le : ((x : Int) : ℝ) / SR ≤ |hH.s| := by
      have hnatAbs_pos (n : Int) (hn : 0 ≤ n) : Int.ofNat n.natAbs = n := by
        cases n with
        | ofNat m => rfl
        | negSucc m => exact absurd hn (Int.not_le.mpr (Int.negSucc_lt_zero m))
      have hnatAbs_neg (n : Int) (hn : n ≤ 0) : Int.ofNat n.natAbs = -n := by
        cases n with
        | ofNat m =>
          cases m with
          | zero => rfl
          | succ k =>
            have hk : (0 : Int) < Int.ofNat (k + 1) := Int.ofNat_lt.mpr (Nat.succ_pos k)
            exact absurd hn (Int.not_le.mpr hk)
        | negSucc m => rfl
      dsimp only [x]
      by_cases hsr : s * R' ≥ 0
      · rw [if_pos hsr]
        by_cases hs0 : 0 ≤ s
        · have hR0 : 0 ≤ R' := le_trans hs0 hsR'
          rw [hnatAbs_pos s hs0, hnatAbs_pos R' hR0, min_eq_left hsR']
          have hs_nn : 0 ≤ hH.s := le_trans (div_nonneg (by exact_mod_cast hs0) hS.le) hs_lo
          rw [abs_of_nonneg hs_nn]; exact hs_lo
        · have hs_neg : s < 0 := lt_of_not_ge hs0
          have hR0 : R' ≤ 0 := by nlinarith only [hsr, hs_neg]
          rw [hnatAbs_neg s hs_neg.le, hnatAbs_neg R' hR0, min_eq_right (by omega)]
          have hs_np : hH.s ≤ 0 := le_trans hs_R' (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hR0) hS.le)
          rw [abs_of_nonpos hs_np]
          have hneg : ((-R' : Int) : ℝ) / SR = -((R' : ℝ) / SR) := by push_cast; ring
          linarith only [hs_R', hneg]
      · rw [if_neg hsr]; simp [abs_nonneg]
    have hx_nn : 0 ≤ ((x : Int) : ℝ) / SR := by
      have : 0 ≤ x := by dsimp [x]; split_ifs <;> omega
      exact div_nonneg (by exact_mod_cast this) hS.le
    have hx2_le : ((d x x : Int) : ℝ) / SR ≤ hH.s ^ 2 := by
      have h1'' := d_le x x
      have h2'' : ((x : ℝ) / SR) * ((x : ℝ) / SR) ≤ |hH.s| * |hH.s| := mul_self_le_mul_self hx_nn hx_le
      rw [← sq, ← sq, sq_abs] at h2''
      exact h1''.trans (by simpa [sq] using h2'')
    have hd1_nn : 0 ≤ ((d aa (2 * S + aa) : Int) : ℝ) / SR := by
      have hS_i := S_pos
      have h2Saa : (0 : Int) ≤ 2 * S + aa := by omega
      have : 0 ≤ d aa (2 * S + aa) := Int.fdiv_nonneg (mul_nonneg haa_nn_i h2Saa) S_pos.le
      exact div_nonneg (by exact_mod_cast this) hS.le
    have hd2_nn : 0 ≤ ((d x x : Int) : ℝ) / SR := by
      have h0 : 0 ≤ x := by dsimp [x]; split_ifs <;> omega
      have : 0 ≤ d x x := Int.fdiv_nonneg (mul_nonneg h0 h0) S_pos.le
      exact div_nonneg (by exact_mod_cast this) hS.le
    exact (d_le (d aa (2 * S + aa)) (d x x)).trans
      ((mul_le_mul_of_nonneg_right h1' hd2_nn).trans
        (mul_le_mul_of_nonneg_left hx2_le (by positivity)))
  let jr : ℝ := (j : ℝ) / SR
  have hh2_le : 2 * (hH.h ^ 2 - hH.U0 ^ 2) ≤ 2 * jr ^ 2 + 4 * jr * hH.U0 := by
    have h1' : hH.h ≤ hH.U0 + jr := by linarith only [hj_ge]
    have h2' : hH.h ^ 2 ≤ (hH.U0 + jr) ^ 2 := by
      have := mul_self_le_mul_self hH.hh_nn h1'; simpa [sq] using this
    linarith only [h2']
  have hS2_le : hH.S2 ≤ (max 0 (tau_true + 2 * g * hH.U0)) ^ 2 -
      2 * g * hH.U0 * (1 + g ^ 2) * hH.s - (corr : ℝ) / SR := by
    rw [max_eq_right hτ_nn]
    have hS2' : hH.S2 ≤ (tau_true + 2 * g * hH.U0) ^ 2 -
        2 * g * hH.U0 * (1 + g ^ 2) * hH.s - g ^ 2 * (2 + g ^ 2) * hH.s ^ 2 := hH.hS2
    linarith only [hS2', hcorr_le]
  let Φ (u0 : ℝ) : ℝ :=
    (max 0 (tau_true + 2 * g * u0)) ^ 2 + (4 * jr - 2 * g * (1 + g ^ 2) * hH.s) * u0
  have hU0_lo : max 0 (-jr) ≤ hH.U0 := max_le hH.hU0_nn (by linarith only [hj_ge, hH.hh_nn])
  have hU0_hi : hH.U0 ≤ hH.b / 2 := by linarith only [hH.hU0_le]
  have hΦ_conv := quad_max_convex tau_true (2 * g) (4 * jr - 2 * g * (1 + g ^ 2) * hH.s)
    (max 0 (-jr)) (hH.b / 2) hH.U0 hU0_lo hU0_hi
  have hrem2_bound (zv : ℝ) (hzv0 : 0 ≤ zv) (hzv_hi : zv ≤ (z : ℝ) / SR) :
      (max 0 (tau_true + zv)) ^ 2 - zv * (1 + g ^ 2) * hH.s ≤ (rem2 : ℝ) / SR := by
    have hconv_z := quad_max_convex tau_true 1 (-(1 + g ^ 2) * hH.s) 0 ((z : ℝ) / SR) zv hzv0 hzv_hi
    have hat_z : (max 0 (tau_true + (z : ℝ) / SR)) ^ 2 - ((z : ℝ) / SR) * (1 + g ^ 2) * hH.s ≤
        (rem1 : ℝ) / SR := by
      have hsq : (max 0 (tau_true + (z : ℝ) / SR)) ^ 2 ≤ ((u T T : Int) : ℝ) / SR := by
        have hT0 : 0 ≤ (T : ℝ) / SR := div_nonneg (by exact_mod_cast hT0_i) hS.le
        have hle : max 0 (tau_true + (z : ℝ) / SR) ≤ (T : ℝ) / SR := by
          refine max_le hT0 ?_
          have : (T : ℝ) / SR = (tau : ℝ) / SR + (z : ℝ) / SR := by rw [hT_def]; push_cast; ring
          linarith only [htau_le, this]
        have := mul_self_le_mul_self (le_max_left _ _) hle
        rw [← sq, ← sq] at this
        exact this.trans (by rw [sq]; exact le_u T T)
      have hlin : ((min (d z (d (S + aa) s)) (d z (d (S + AA) s)) : Int) : ℝ) / SR ≤
          ((z : ℝ) / SR) * (1 + g ^ 2) * hH.s := by
        have hz_rnn : 0 ≤ (z : ℝ) / SR := le_trans hz_nn hz_le
        have h1g2_lo : ((S + aa : Int) : ℝ) / SR ≤ 1 + g ^ 2 := by
          have : ((S + aa : Int) : ℝ) / SR = 1 + (aa : ℝ) / SR := by push_cast; field_simp [hS.ne']
          linarith only [haa_le, this]
        have h1g2_hi : 1 + g ^ 2 ≤ ((S + AA : Int) : ℝ) / SR := by
          have : ((S + AA : Int) : ℝ) / SR = 1 + (AA : ℝ) / SR := by push_cast; field_simp [hS.ne']
          linarith only [hAA_ge, this]
        by_cases hs0 : 0 ≤ hH.s
        · have hd1 : ((d (S + aa) s : Int) : ℝ) / SR ≤ (1 + g ^ 2) * hH.s := by
            have haa_nn : 0 ≤ (aa : ℝ) / SR := div_nonneg (by exact_mod_cast haa_nn_i) hS.le
            have hSaa_nn : 0 ≤ ((S + aa : Int) : ℝ) / SR := by
              have : ((S + aa : Int) : ℝ) / SR = 1 + (aa : ℝ) / SR := by push_cast; field_simp [hS.ne']
              linarith only [haa_nn, this]
            exact (d_le (S + aa) s).trans
              ((mul_le_mul_of_nonneg_left hs_lo hSaa_nn).trans (mul_le_mul_of_nonneg_right h1g2_lo hs0))
          have h2' : ((d z (d (S + aa) s) : Int) : ℝ) / SR ≤ ((z : ℝ) / SR) * (1 + g ^ 2) * hH.s := by
            rw [mul_assoc]
            exact (d_le z (d (S + aa) s)).trans (mul_le_mul_of_nonneg_left hd1 hz_rnn)
          exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) hS.le).trans h2'
        · push Not at hs0
          have hd2 : ((d (S + AA) s : Int) : ℝ) / SR ≤ (1 + g ^ 2) * hH.s := by
            have hSAA_nn : 0 ≤ ((S + AA : Int) : ℝ) / SR := by
              have : ((S + AA : Int) : ℝ) / SR = 1 + (AA : ℝ) / SR := by push_cast; field_simp [hS.ne']
              linarith only [h1g2_pos, h1g2_hi, this]
            exact (d_le (S + AA) s).trans
              ((mul_le_mul_of_nonneg_left hs_lo hSAA_nn).trans (mul_le_mul_of_nonpos_right h1g2_hi hs0.le))
          have h2' : ((d z (d (S + AA) s) : Int) : ℝ) / SR ≤ ((z : ℝ) / SR) * (1 + g ^ 2) * hH.s := by
            rw [mul_assoc]
            exact (d_le z (d (S + AA) s)).trans (mul_le_mul_of_nonneg_left hd2 hz_rnn)
          exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hS.le).trans h2'
      have hsub : (rem1 : ℝ) / SR = ((u T T : Int) : ℝ) / SR -
          ((min (d z (d (S + aa) s)) (d z (d (S + AA) s)) : Int) : ℝ) / SR := by
        dsimp [rem1]; push_cast; ring
      linarith only [hsq, hlin, hsub]
    have hat_0 : (max 0 tau_true) ^ 2 ≤ (rem2 : ℝ) / SR := by
      dsimp only [rem2]
      by_cases hspos : s > 0
      · rw [if_pos hspos]
        have hsq : (max 0 tau_true) ^ 2 ≤ ((u tau0 tau0 : Int) : ℝ) / SR := by
          have hle : max 0 tau_true ≤ (tau0 : ℝ) / SR :=
            max_le (div_nonneg (by exact_mod_cast le_max_left (0 : Int) tau) hS.le)
              (htau_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) tau) hS.le))
          have := mul_self_le_mul_self (le_max_left _ _) hle
          rw [← sq, ← sq] at this
          exact this.trans (by rw [sq]; exact le_u tau0 tau0)
        exact hsq.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)
      · rw [if_neg hspos]
        have hs_le0 : s ≤ 0 := le_of_not_gt hspos
        have hsq : (max 0 tau_true) ^ 2 ≤ ((u T T : Int) : ℝ) / SR := by
          have hT0 : 0 ≤ (T : ℝ) / SR := div_nonneg (by exact_mod_cast hT0_i) hS.le
          have hle : max 0 tau_true ≤ (T : ℝ) / SR := by
            refine max_le hT0 ?_
            have hz0 : 0 ≤ (z : ℝ) / SR := le_trans hz_nn hz_le
            have : (T : ℝ) / SR = (tau : ℝ) / SR + (z : ℝ) / SR := by rw [hT_def]; push_cast; ring
            linarith only [htau_le, hz0, this]
          have := mul_self_le_mul_self (le_max_left _ _) hle
          rw [← sq, ← sq] at this
          exact this.trans (by rw [sq]; exact le_u T T)
        have hmin_le0 : ((min (d z (d (S + aa) s)) (d z (d (S + AA) s)) : Int) : ℝ) / SR ≤ 0 := by
          have hz_nn' : 0 ≤ z := by
            have h0 : (0 : ℝ) ≤ (z : ℝ) / SR := le_trans hz_nn hz_le
            have h1 := mul_nonneg h0 hS.le
            rw [div_mul_cancel₀ _ hS.ne'] at h1
            exact_mod_cast h1
          have hSAA_nn : 0 ≤ S + AA := by have hS_i := S_pos; omega
          have hd1 : d (S + AA) s ≤ 0 := by
            have h : ((d (S + AA) s : Int) : ℝ) * SR ≤ (((S + AA) * s : Int) : ℝ) :=
              fdiv_mul_le_self ((S + AA) * s) S_pos
            have hmul : (S + AA) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSAA_nn hs_le0
            have hmul_r : (((S + AA) * s : Int) : ℝ) ≤ 0 := by exact_mod_cast hmul
            have : ((d (S + AA) s : Int) : ℝ) ≤ 0 := by nlinarith only [h, hmul_r, hS]
            exact_mod_cast this
          have hd2 : d z (d (S + AA) s) ≤ 0 := by
            have h : ((d z (d (S + AA) s) : Int) : ℝ) * SR ≤ ((z * d (S + AA) s : Int) : ℝ) :=
              fdiv_mul_le_self (z * d (S + AA) s) S_pos
            have hmul : z * d (S + AA) s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz_nn' hd1
            have hmul_r : ((z * d (S + AA) s : Int) : ℝ) ≤ 0 := by exact_mod_cast hmul
            have : ((d z (d (S + AA) s) : Int) : ℝ) ≤ 0 := by nlinarith only [h, hmul_r, hS]
            exact_mod_cast this
          have hmin' : min (d z (d (S + aa) s)) (d z (d (S + AA) s)) ≤ 0 :=
            le_trans (min_le_right _ _) hd2
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hmin') hS.le
        have hsub : (rem1 : ℝ) / SR = ((u T T : Int) : ℝ) / SR -
            ((min (d z (d (S + aa) s)) (d z (d (S + AA) s)) : Int) : ℝ) / SR := by
          dsimp [rem1]; push_cast; ring
        linarith only [hsq, hmin_le0, hsub]
    have hrem1_le_rem2 : (rem1 : ℝ) / SR ≤ (rem2 : ℝ) / SR := by
      dsimp only [rem2]; split_ifs
      · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le
      · exact le_rfl
    have hat_z' : (max 0 (tau_true + 1 * ((z : ℝ) / SR))) ^ 2 +
        (-(1 + g ^ 2) * hH.s) * ((z : ℝ) / SR) ≤ (rem2 : ℝ) / SR := by
      have : (max 0 (tau_true + 1 * ((z : ℝ) / SR))) ^ 2 + (-(1 + g ^ 2) * hH.s) * ((z : ℝ) / SR) =
          (max 0 (tau_true + (z : ℝ) / SR)) ^ 2 - ((z : ℝ) / SR) * (1 + g ^ 2) * hH.s := by ring
      rw [this]; exact hat_z.trans hrem1_le_rem2
    have hat_0' : (max 0 (tau_true + 1 * 0)) ^ 2 + (-(1 + g ^ 2) * hH.s) * 0 ≤ (rem2 : ℝ) / SR := by
      simpa using hat_0
    have hfin := hconv_z.trans (max_le hat_0' hat_z')
    linarith only [hfin, show (max 0 (tau_true + 1 * zv)) ^ 2 + (-(1 + g ^ 2) * hH.s) * zv =
      (max 0 (tau_true + zv)) ^ 2 - zv * (1 + g ^ 2) * hH.s by ring]
  have hH_ge : 2 * jr ^ 2 + 4 * jr * (hH.b / 2) ≤ (H_int : ℝ) / SR := by
    have h1' : 2 * jr ^ 2 + 4 * jr * (hH.b / 2) = 2 * (jr * (jr + hH.b)) := by ring
    rw [h1']
    dsimp only [H_int]
    by_cases hj0 : j ≥ 0
    · rw [if_pos hj0]
      have hjr0 : 0 ≤ jr := div_nonneg (by exact_mod_cast hj0) hS.le
      have hmul : jr * (jr + hH.b) ≤ ((j : ℝ) / SR) * (((j + B : Int) : ℝ) / SR) := by
        have hsum : ((j + B : Int) : ℝ) / SR = jr + (B : ℝ) / SR := by push_cast; ring
        rw [hsum]; exact mul_le_mul_of_nonneg_left (by linarith only [hb_hi]) hjr0
      have hu := hmul.trans (le_u j (j + B))
      have : ((2 * u j (j + B) : Int) : ℝ) / SR = 2 * (((u j (j + B) : Int) : ℝ) / SR) := by push_cast; ring
      linarith only [hu, this]
    · rw [if_neg hj0]
      have hjr0 : jr ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hj0) hS.le
      have hmul : jr * (jr + hH.b) ≤ ((j : ℝ) / SR) * (((j + b : Int) : ℝ) / SR) := by
        have hsum : ((j + b : Int) : ℝ) / SR = jr + (b : ℝ) / SR := by push_cast; ring
        rw [hsum]; exact mul_le_mul_of_nonpos_left (by linarith only [hb_lo]) hjr0
      have hu := hmul.trans (le_u j (j + b))
      have : ((2 * u j (j + b) : Int) : ℝ) / SR = 2 * (((u j (j + b) : Int) : ℝ) / SR) := by push_cast; ring
      linarith only [hu, this]
  have hend_hi : 2 * jr ^ 2 + Φ (hH.b / 2) - (corr : ℝ) / SR ≤ ((H_int + rem : Int) : ℝ) / SR := by
    have hrem_b := hrem2_bound (g * hH.b) (mul_nonneg hg_pos.le hH.hb0) hgb_le
    have hsum : ((H_int + rem : Int) : ℝ) / SR = (H_int : ℝ) / SR + (rem2 : ℝ) / SR - (corr : ℝ) / SR := by
      dsimp [rem]; push_cast; ring
    have hΦ_eq : 2 * jr ^ 2 + Φ (hH.b / 2) =
        (2 * jr ^ 2 + 4 * jr * (hH.b / 2)) +
        ((max 0 (tau_true + g * hH.b)) ^ 2 - (g * hH.b) * (1 + g ^ 2) * hH.s) := by
      dsimp only [Φ]; ring_nf
    linarith only [hH_ge, hrem_b, hsum, hΦ_eq]
  have hZ_ge : 2 * jr ^ 2 + Φ hH.U0 - (corr : ℝ) / SR ≤ (Z : ℝ) / SR := by
    by_cases hj_neg : j < 0
    · dsimp only [Z, zExpr]; rw [if_pos hj_neg]
      have hmax0 : max 0 (-jr) = -jr := by
        have : 0 ≤ -jr := by
          have : jr < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hj_neg) hS
          linarith only [this]
        exact max_eq_right this
      rw [hmax0] at hΦ_conv
      let H0 : Int := -2 * d j j
      let z0 : Int := -2 * d A j
      let rem0 : Int := qu (max 0 (tau + z0)) + max 0 (-d z0 (d (S + AA) s)) - corr
      have hend_lo : 2 * jr ^ 2 + Φ (-jr) - (corr : ℝ) / SR ≤ ((H0 + rem0 : Int) : ℝ) / SR := by
        have hH0 : -(2 * jr ^ 2) ≤ (H0 : ℝ) / SR := by
          have h1' := d_le j j
          have : (H0 : ℝ) / SR = -2 * (((d j j : Int) : ℝ) / SR) := by dsimp [H0]; push_cast; ring
          nlinarith only [h1', this]
        have hz0_ge : 2 * g * (-jr) ≤ (z0 : ℝ) / SR := by
          have h1' := d_le A j
          have h2' : (A : ℝ) / SR * jr ≤ g * jr := by
            have : jr < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hj_neg) hS
            nlinarith only [hg_hi, this]
          have : (z0 : ℝ) / SR = -2 * (((d A j : Int) : ℝ) / SR) := by dsimp [z0]; push_cast; ring
          linarith only [h1', h2', this]
        have hsq0 : (max 0 (tau_true + 2 * g * (-jr))) ^ 2 ≤ ((qu (max 0 (tau + z0)) : Int) : ℝ) / SR := by
          have hle : max 0 (tau_true + 2 * g * (-jr)) ≤ ((max 0 (tau + z0) : Int) : ℝ) / SR := by
            refine max_le (div_nonneg (by exact_mod_cast le_max_left (0 : Int) (tau + z0)) hS.le) ?_
            have h1' : tau_true + 2 * g * (-jr) ≤ ((tau + z0 : Int) : ℝ) / SR := by
              have : ((tau + z0 : Int) : ℝ) / SR = (tau : ℝ) / SR + (z0 : ℝ) / SR := by push_cast; ring
              linarith only [htau_le, hz0_ge, this]
            exact h1'.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) (tau + z0)) hS.le)
          have := mul_self_le_mul_self (le_max_left _ _) hle
          rw [← sq, ← sq] at this
          exact this.trans (le_qu (max 0 (tau + z0)))
        have hlin0 : -(2 * g * (-jr)) * (1 + g ^ 2) * hH.s ≤
            ((max 0 (-d z0 (d (S + AA) s)) : Int) : ℝ) / SR := by
          by_cases hs0 : 0 ≤ hH.s
          · have h2g_nn : 0 ≤ 2 * g * (-jr) := by
              have hjr_neg : jr < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hj_neg) hS
              nlinarith only [hg_pos, hjr_neg]
            have hnp : -(2 * g * (-jr)) * (1 + g ^ 2) * hH.s ≤ 0 := by
              have hprod : 0 ≤ (2 * g * (-jr)) * (1 + g ^ 2) * hH.s :=
                mul_nonneg (mul_nonneg h2g_nn h1g2_pos.le) hs0
              linarith only [hprod]
            exact hnp.trans (div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) hS.le)
          · push Not at hs0
            have h1g2_hi : 1 + g ^ 2 ≤ ((S + AA : Int) : ℝ) / SR := by
              have : ((S + AA : Int) : ℝ) / SR = 1 + (AA : ℝ) / SR := by push_cast; field_simp [hS.ne']
              linarith only [hAA_ge, this]
            have hSAA_nn : 0 ≤ ((S + AA : Int) : ℝ) / SR := by linarith only [h1g2_pos, h1g2_hi]
            have hd1 : ((d (S + AA) s : Int) : ℝ) / SR ≤ (1 + g ^ 2) * hH.s :=
              (d_le (S + AA) s).trans
                ((mul_le_mul_of_nonneg_left hs_lo hSAA_nn).trans (mul_le_mul_of_nonpos_right h1g2_hi hs0.le))
            have hz0_nn : 0 ≤ (z0 : ℝ) / SR := by
              have h2g_nn : 0 ≤ 2 * g * (-jr) := by
                have hjr_neg : jr < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hj_neg) hS
                nlinarith only [hg_pos, hjr_neg]
              linarith only [hz0_ge, h2g_nn]
            have hd2 : ((d z0 (d (S + AA) s) : Int) : ℝ) / SR ≤ ((z0 : ℝ) / SR) * ((1 + g ^ 2) * hH.s) :=
              (d_le z0 (d (S + AA) s)).trans (mul_le_mul_of_nonneg_left hd1 hz0_nn)
            have h3' : ((z0 : ℝ) / SR) * ((1 + g ^ 2) * hH.s) ≤ (2 * g * (-jr)) * ((1 + g ^ 2) * hH.s) :=
              mul_le_mul_of_nonpos_right hz0_ge (mul_nonpos_of_nonneg_of_nonpos h1g2_pos.le hs0.le)
            have h4' : -(2 * g * (-jr)) * (1 + g ^ 2) * hH.s ≤ ((-d z0 (d (S + AA) s) : Int) : ℝ) / SR := by
              have hneg : ((-d z0 (d (S + AA) s) : Int) : ℝ) / SR =
                  -(((d z0 (d (S + AA) s) : Int) : ℝ) / SR) := by push_cast; ring
              linarith only [hd2, h3', hneg]
            exact h4'.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) _) hS.le)
        have hsum : ((H0 + rem0 : Int) : ℝ) / SR =
            (H0 : ℝ) / SR + ((qu (max 0 (tau + z0)) : Int) : ℝ) / SR +
            ((max 0 (-d z0 (d (S + AA) s)) : Int) : ℝ) / SR - (corr : ℝ) / SR := by
          dsimp [rem0]; push_cast; ring
        have hΦ_eq : 2 * jr ^ 2 + Φ (-jr) =
            -(2 * jr ^ 2) + (max 0 (tau_true + 2 * g * (-jr))) ^ 2 +
            (-(2 * g * (-jr)) * (1 + g ^ 2) * hH.s) := by
          dsimp only [Φ]; ring
        linarith only [hH0, hsq0, hlin0, hsum, hΦ_eq]
      have hmax_le : max (2 * jr ^ 2 + Φ (-jr) - (corr : ℝ) / SR)
          (2 * jr ^ 2 + Φ (hH.b / 2) - (corr : ℝ) / SR) ≤
          ((max (H_int + rem) (H0 + rem0) : Int) : ℝ) / SR := by
        refine max_le (hend_lo.trans ?_) (hend_hi.trans ?_)
        · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le
        · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le
      have hconv' : 2 * jr ^ 2 + Φ hH.U0 - (corr : ℝ) / SR ≤
          max (2 * jr ^ 2 + Φ (-jr) - (corr : ℝ) / SR)
              (2 * jr ^ 2 + Φ (hH.b / 2) - (corr : ℝ) / SR) := by
        rcases le_total (Φ (-jr)) (Φ (hH.b / 2)) with hle | hle
        · rw [max_eq_right hle] at hΦ_conv
          exact le_trans (by linarith only [hΦ_conv]) (le_max_right _ _)
        · rw [max_eq_left hle] at hΦ_conv
          exact le_trans (by linarith only [hΦ_conv]) (le_max_left _ _)
      exact hconv'.trans hmax_le
    · dsimp only [Z, zExpr]; rw [if_neg hj_neg]
      have hj0 : 0 ≤ jr := div_nonneg (by exact_mod_cast le_of_not_gt hj_neg) hS.le
      have hmax0 : max 0 (-jr) = 0 := max_eq_left (by linarith only [hj0])
      rw [hmax0] at hΦ_conv
      have hend_0 : 2 * jr ^ 2 + Φ 0 - (corr : ℝ) / SR ≤ ((H_int + rem : Int) : ℝ) / SR := by
        have hH0 : 2 * jr ^ 2 ≤ (H_int : ℝ) / SR := by
          have : 0 ≤ 4 * jr * (hH.b / 2) := mul_nonneg (mul_nonneg (by norm_num) hj0) (by linarith only [hH.hb0])
          linarith only [hH_ge, this]
        have hrem0 := hrem2_bound 0 le_rfl (le_trans hz_nn hz_le)
        simp only [add_zero, zero_mul, sub_zero] at hrem0
        have hsum : ((H_int + rem : Int) : ℝ) / SR = (H_int : ℝ) / SR + (rem2 : ℝ) / SR - (corr : ℝ) / SR := by
          dsimp [rem]; push_cast; ring
        have hΦ0 : Φ 0 = (max 0 tau_true) ^ 2 := by simp [Φ]
        linarith only [hH0, hrem0, hsum, hΦ0]
      rcases le_total (Φ 0) (Φ (hH.b / 2)) with hle | hle
      · rw [max_eq_right hle] at hΦ_conv; linarith only [hΦ_conv, hend_hi]
      · rw [max_eq_left hle] at hΦ_conv; linarith only [hΦ_conv, hend_0]
  have h2' : 2 * jr ^ 2 + Φ hH.U0 - (corr : ℝ) / SR =
      (2 * jr ^ 2 + 4 * jr * hH.U0) +
      ((max 0 (tau_true + 2 * g * hH.U0)) ^ 2 - 2 * g * hH.U0 * (1 + g ^ 2) * hH.s - (corr : ℝ) / SR) := by
    dsimp only [Φ]; ring
  linarith only [hh2_le, hS2_le, hZ_ge, h2']

private theorem jzAssembly_sound
    {a A b B s R' P c_hi aa AA tau z T j h_hi k : Int}
    (ha_pos : 0 < a) (hA_pos : 0 < A) (hsR' : s ≤ R') (hAA_nn : 0 ≤ AA)
    (hP_lt_S : P < S) (hT0_i : 0 ≤ T)
    (haa_def : aa = d a a) (hz_def : z = u A B) (hT_def : T = tau + z)
    {g ev K2 : ℝ} (hH : ExtHyp g ev K2)
    (hg_pos : 0 < g) (hg_hi : g ≤ (A : ℝ) / SR)
    (hb_lo : (b : ℝ) / SR ≤ hH.b) (hb_hi : hH.b ≤ (B : ℝ) / SR)
    (hs_lo : (s : ℝ) / SR ≤ hH.s) (hs_R' : hH.s ≤ (R' : ℝ) / SR)
    (haa_le : (aa : ℝ) / SR ≤ g ^ 2) (hAA_ge : g ^ 2 ≤ (AA : ℝ) / SR)
    (hP_ge_q : g ^ 2 / (1 + g ^ 2) ≤ (P : ℝ) / SR)
    (hc'_le : (1 - hH.b) + (g ^ 2 / (1 + g ^ 2) * (1 - ev * hH.s)) / ev ≤ (c_hi : ℝ) / SR)
    (htau_le : (1 - hH.b) + g ^ 2 * hH.s ≤ (tau : ℝ) / SR)
    (hj_ge : hH.h - hH.U0 ≤ (j : ℝ) / SR)
    (hz_le : 2 * g * hH.U0 ≤ (z : ℝ) / SR)
    (hT_ge : (1 - hH.b) + g ^ 2 * hH.s + 2 * g * hH.U0 ≤ (T : ℝ) / SR)
    (hh_le : hH.h ≤ (h_hi : ℝ) / SR)
    (hτ_nn : 0 ≤ (1 - hH.b) + g ^ 2 * hH.s + 2 * g * hH.U0)
    (hans_le : u B B + 2 * u B (jExpr A P c_hi aa AA T h_hi) + zExpr A b B s R' aa AA tau z T j ≤ k) :
    K2 ≤ (k : ℝ) / SR := by
  have hS := SR_pos
  have hS_pos : (0 : Int) < S := S_pos
  have h1g2_pos : 0 < 1 + g ^ 2 := by positivity
  let q : ℝ := g ^ 2 / (1 + g ^ 2)
  let Δ : ℝ := q * (1 - ev * hH.s)
  let c' : ℝ := (1 - hH.b) + Δ / ev
  let τ_K : ℝ := (1 - hH.b) + g ^ 2 * hH.s + 2 * g * hH.U0
  have hc'_nn_c : 0 ≤ c' := hH.hc'_nn
  let J1 : Int := T + 2 * u A h_hi
  let J2 : Int := div c_hi (S - P)
  let J3 : Int := div (u c_hi (S + AA) + J1) (2 * S + aa)
  let J : Int := jExpr A P c_hi aa AA T h_hi
  have hJ1_ge : τ_K + 2 * g * hH.h ≤ (J1 : ℝ) / SR := by
    have hgh : g * hH.h ≤ ((u A h_hi : Int) : ℝ) / SR := by
      have h1' : g * hH.h ≤ ((A : ℝ) / SR) * ((h_hi : ℝ) / SR) :=
        (mul_le_mul_of_nonneg_right hg_hi hH.hh_nn).trans
          (mul_le_mul_of_nonneg_left hh_le (div_nonneg (by exact_mod_cast hA_pos.le) hS.le))
      exact h1'.trans (le_u A h_hi)
    have hsum : (J1 : ℝ) / SR = (T : ℝ) / SR + 2 * (((u A h_hi : Int) : ℝ) / SR) := by
      dsimp [J1]; push_cast; ring
    linarith only [hT_ge, hgh, hsum]
  have hJ2_ge : (1 + g ^ 2) * c' ≤ (J2 : ℝ) / SR := by
    have h1q : 1 + g ^ 2 = (1 - q)⁻¹ := by dsimp [q]; field_simp [h1g2_pos.ne']; ring
    have h1P_pos : (0 : Int) < S - P := by omega
    have h1P_le : ((S - P : Int) : ℝ) / SR ≤ 1 - q := by
      have : ((S - P : Int) : ℝ) / SR = 1 - (P : ℝ) / SR := by push_cast; field_simp [hS.ne']
      linarith [hP_ge_q]
    have h1' : (1 + g ^ 2) * c' = c' / (1 - q) := by rw [h1q, inv_mul_eq_div]
    have h1q_pos : 0 < 1 - q := by dsimp [q]; rw [sub_pos, div_lt_one h1g2_pos]; linarith
    have h2' : c' / (1 - q) ≤ ((c_hi : ℝ) / SR) / (((S - P : Int) : ℝ) / SR) := by
      have hden_pos : (0 : ℝ) < ((S - P : Int) : ℝ) / SR := div_pos (by exact_mod_cast h1P_pos) hS
      rw [div_le_div_iff₀ h1q_pos hden_pos]
      exact (mul_le_mul_of_nonneg_left h1P_le hH.hc'_nn).trans
        (mul_le_mul_of_nonneg_right hc'_le h1q_pos.le)
    rw [h1']
    exact h2'.trans (le_div c_hi h1P_pos)
  have hJK_J : hH.JK2 ≤ hH.b * ((J : ℝ) / SR) := by
    have hJ1 : hH.JK2 ≤ hH.b * ((J1 : ℝ) / SR) :=
      hH.hJK_blocks.trans (mul_le_mul_of_nonneg_left hJ1_ge hH.hb0)
    have hJ2 : hH.JK2 ≤ hH.b * ((J2 : ℝ) / SR) := by
      have := hH.hJK_phys
      rw [mul_assoc] at this
      exact this.trans (mul_le_mul_of_nonneg_left hJ2_ge hH.hb0)
    have hJ3 : hH.JK2 ≤ hH.b * ((J3 : ℝ) / SR) := by
      have haa_nn : 0 ≤ aa := by
        rw [haa_def]; exact Int.fdiv_nonneg (by nlinarith [ha_pos]) S_pos.le
      have hden_pos : (0 : Int) < 2 * S + aa := by omega
      have hnum : (1 + g ^ 2) * c' + (τ_K + 2 * g * hH.h) ≤
          ((u c_hi (S + AA) + J1 : Int) : ℝ) / SR := by
        have h1g2 : 1 + g ^ 2 ≤ ((S + AA : Int) : ℝ) / SR := by
          rw [one_add_div_S AA]; linarith only [hAA_ge]
        have h1' : (1 + g ^ 2) * c' ≤ ((u c_hi (S + AA) : Int) : ℝ) / SR := by
          have hc_hi_nn : 0 ≤ (c_hi : ℝ) / SR := le_trans hH.hc'_nn hc'_le
          have h2' : c' * (1 + g ^ 2) ≤ ((c_hi : ℝ) / SR) * (((S + AA : Int) : ℝ) / SR) :=
            (mul_le_mul_of_nonneg_right hc'_le h1g2_pos.le).trans (mul_le_mul_of_nonneg_left h1g2 hc_hi_nn)
          rw [mul_comm]; exact h2'.trans (le_u c_hi (S + AA))
        have hsum : ((u c_hi (S + AA) + J1 : Int) : ℝ) / SR =
            ((u c_hi (S + AA) : Int) : ℝ) / SR + (J1 : ℝ) / SR := by push_cast; ring
        linarith only [h1', hJ1_ge, hsum]
      have hden_le : ((2 * S + aa : Int) : ℝ) / SR ≤ 2 + g ^ 2 := by
        have : ((2 * S + aa : Int) : ℝ) / SR = 2 + (aa : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith only [haa_le, this]
      have hden_rpos : (0 : ℝ) < ((2 * S + aa : Int) : ℝ) / SR :=
        div_pos (by exact_mod_cast hden_pos) hS
      have h2g2_pos : 0 < 2 + g ^ 2 := by positivity
      have hnum_nn : 0 ≤ ((u c_hi (S + AA) + J1 : Int) : ℝ) / SR := by
        have h1' : 0 ≤ (1 + g ^ 2) * c' := mul_nonneg h1g2_pos.le hc'_nn_c
        have h2' : 0 ≤ τ_K + 2 * g * hH.h := by nlinarith only [hτ_nn, hg_pos, hH.hh_nn]
        linarith only [hnum, h1', h2']
      have hdiv : ((1 + g ^ 2) * c' + (τ_K + 2 * g * hH.h)) / (2 + g ^ 2) ≤ ((J3 : Int) : ℝ) / SR := by
        have h1' : ((1 + g ^ 2) * c' + (τ_K + 2 * g * hH.h)) / (2 + g ^ 2) ≤
            (((u c_hi (S + AA) + J1 : Int) : ℝ) / SR) / (((2 * S + aa : Int) : ℝ) / SR) := by
          rw [div_le_div_iff₀ h2g2_pos hden_rpos]
          exact (mul_le_mul_of_nonneg_left hden_le (by
            have h1'' : 0 ≤ (1 + g ^ 2) * c' := mul_nonneg h1g2_pos.le hc'_nn_c
            have h2'' : 0 ≤ τ_K + 2 * g * hH.h := by nlinarith only [hτ_nn, hg_pos, hH.hh_nn]
            linarith only [h1'', h2''])).trans (mul_le_mul_of_nonneg_right hnum h2g2_pos.le)
        exact h1'.trans (le_div (u c_hi (S + AA) + J1) hden_pos)
      have hcomb := hH.hJK_comb
      have : hH.JK2 ≤ hH.b * (((1 + g ^ 2) * c' + (τ_K + 2 * g * hH.h)) / (2 + g ^ 2)) := by
        rw [← mul_div_assoc, le_div_iff₀ h2g2_pos]
        dsimp only [τ_K, c', Δ, q] at hcomb ⊢
        linarith only [hcomb]
      exact this.trans (mul_le_mul_of_nonneg_left hdiv hH.hb0)
    dsimp only [J, jExpr]
    by_cases h12 : J1 ≤ min J2 J3
    · rw [min_eq_left h12]; exact hJ1
    · rw [min_eq_right (le_of_not_ge h12)]
      by_cases h23 : J2 ≤ J3
      · rw [min_eq_left h23]; exact hJ2
      · rw [min_eq_right (le_of_not_ge h23)]; exact hJ3
  let Z : Int := zExpr A b B s R' aa AA tau z T j
  have hgb_le : g * hH.b ≤ (z : ℝ) / SR := by
    rw [hz_def]
    exact ((mul_le_mul_of_nonneg_right hg_hi hH.hb0).trans
      (mul_le_mul_of_nonneg_left hb_hi (div_nonneg (by exact_mod_cast hA_pos.le) hS.le))).trans
      (le_u A B)
  have hZ_total : 2 * (hH.h ^ 2 - hH.U0 ^ 2) + hH.S2 ≤ (Z : ℝ) / SR :=
    zExpr_sound ha_pos hA_pos hsR' hAA_nn hT0_i
      haa_def hT_def hH hg_pos hg_hi hb_lo hb_hi hs_lo hs_R' haa_le hAA_ge htau_le hj_ge hz_le hgb_le hτ_nn
  have hb2_le : hH.b ^ 2 ≤ ((u B B : Int) : ℝ) / SR := by
    have : hH.b ^ 2 ≤ ((B : ℝ) / SR) ^ 2 := by nlinarith only [hH.hb0, hb_hi]
    exact this.trans (by rw [sq]; exact le_u B B)
  have h2JK_le : 2 * hH.JK2 ≤ 2 * (((u B J : Int) : ℝ) / SR) := by
    have hJ_nn : 0 ≤ (J : ℝ) / SR := by
      have hJ1_nn : 0 ≤ (J1 : ℝ) / SR := by nlinarith only [hJ1_ge, hτ_nn, hg_pos, hH.hh_nn]
      have hJ2_nn : 0 ≤ (J2 : ℝ) / SR := le_trans (mul_nonneg h1g2_pos.le hc'_nn_c) hJ2_ge
      have hJ3_nn : 0 ≤ (J3 : ℝ) / SR := by
        have haa_nn : 0 ≤ aa := by
          rw [haa_def]; exact Int.fdiv_nonneg (mul_nonneg ha_pos.le ha_pos.le) S_pos.le
        have hden_pos : (0 : Int) < 2 * S + aa := by omega
        have h1' : 0 ≤ (1 + g ^ 2) * c' := mul_nonneg h1g2_pos.le hc'_nn_c
        have h1g2 : 1 + g ^ 2 ≤ ((S + AA : Int) : ℝ) / SR := by
          rw [one_add_div_S AA]; linarith only [hAA_ge]
        have hc_hi_nn : 0 ≤ (c_hi : ℝ) / SR := le_trans hc'_nn_c hc'_le
        have h3' : c' * (1 + g ^ 2) ≤ ((u c_hi (S + AA) : Int) : ℝ) / SR :=
          ((mul_le_mul_of_nonneg_right hc'_le h1g2_pos.le).trans
            (mul_le_mul_of_nonneg_left h1g2 hc_hi_nn)).trans (le_u c_hi (S + AA))
        have hnum_nn : 0 ≤ ((u c_hi (S + AA) + J1 : Int) : ℝ) / SR := by
          have : ((u c_hi (S + AA) + J1 : Int) : ℝ) / SR = ((u c_hi (S + AA) : Int) : ℝ) / SR + (J1 : ℝ) / SR := by
            push_cast; ring
          linarith only [h1', h3', hJ1_nn, this]
        exact (div_nonneg hnum_nn (div_nonneg (by exact_mod_cast hden_pos.le) hS.le)).trans
          (le_div (u c_hi (S + AA) + J1) hden_pos)
      dsimp only [J, jExpr]
      by_cases h12 : J1 ≤ min J2 J3
      · rw [min_eq_left h12]; exact hJ1_nn
      · rw [min_eq_right (le_of_not_ge h12)]
        by_cases h23 : J2 ≤ J3
        · rw [min_eq_left h23]; exact hJ2_nn
        · rw [min_eq_right (le_of_not_ge h23)]; exact hJ3_nn
    have hmul : hH.b * ((J : ℝ) / SR) ≤ ((B : ℝ) / SR) * ((J : ℝ) / SR) :=
      mul_le_mul_of_nonneg_right hb_hi hJ_nn
    have hu := (hJK_J.trans hmul).trans (le_u B J)
    linarith only [hu]
  have hK2_sum : K2 ≤ ((u B B + 2 * u B J + Z : Int) : ℝ) / SR := by
    have h1' : ((u B B + 2 * u B J + Z : Int) : ℝ) / SR =
        ((u B B : Int) : ℝ) / SR + 2 * (((u B J : Int) : ℝ) / SR) + (Z : ℝ) / SR := by
      push_cast; ring
    have hre : hH.b ^ 2 + 2 * (hH.h ^ 2 - hH.U0 ^ 2) + 2 * hH.JK2 + hH.S2 =
        (hH.b ^ 2 + 2 * hH.JK2) + (2 * (hH.h ^ 2 - hH.U0 ^ 2) + hH.S2) := by ring
    have h2' : (hH.b ^ 2 + 2 * hH.JK2) + (2 * (hH.h ^ 2 - hH.U0 ^ 2) + hH.S2) ≤
        ((u B B : Int) : ℝ) / SR + 2 * (((u B J : Int) : ℝ) / SR) + (Z : ℝ) / SR :=
      add_le_add (add_le_add hb2_le h2JK_le) hZ_total
    rw [h1']; exact (hH.hK2.trans_eq hre).trans h2'
  have hans_r : ((u B B + 2 * u B J + Z : Int) : ℝ) / SR ≤ (k : ℝ) / SR :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hans_le) hS.le
  exact hK2_sum.trans hans_r

set_option maxHeartbeats 800000 in
theorem leafOK_sound {a A b B s R e k : Int} {r : Nat}
    (ha_pos : 0 < a) (hA_le : A ≤ S) (hb_nn : 0 ≤ b) (hB_le : B ≤ 2 * S)
    (he_pos : 0 < e) (he_le : e ≤ S)
    {g K2 : ℝ} (hH : ExtHyp g ((e : ℝ) / SR) K2)
    (hg_lo : (a : ℝ) / SR ≤ g) (hg_hi : g ≤ (A : ℝ) / SR)
    (hb_lo : (b : ℝ) / SR ≤ hH.b) (hb_hi : hH.b ≤ (B : ℝ) / SR)
    (hs_lo : (s : ℝ) / SR ≤ hH.s) (hs_hi : hH.s ≤ (R : ℝ) / SR)
    (hok : leafOK a A b B s R e k r = true) :
    K2 ≤ (k : ℝ) / SR := by
  have hS := SR_pos
  let ev : ℝ := (e : ℝ) / SR
  have hev_pos : 0 < ev := div_pos (by exact_mod_cast he_pos) hS
  have ha_r : (0 : ℝ) < (a : ℝ) / SR := div_pos (by exact_mod_cast ha_pos) hS
  have hA_r : (A : ℝ) / SR ≤ 1 := by
    rw [div_le_one hS]; exact_mod_cast hA_le
  have hg_pos : 0 < g := lt_of_lt_of_le ha_r hg_lo
  have hg_le1 : g ≤ 1 := le_trans hg_hi hA_r
  have haA : a ≤ A := by
    have : (a : ℝ) / SR ≤ (A : ℝ) / SR := le_trans hg_lo hg_hi
    have : (a : ℝ) ≤ (A : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hA_pos : 0 < A := lt_of_lt_of_le ha_pos haA
  have hbB : b ≤ B := by
    have : (b : ℝ) / SR ≤ (B : ℝ) / SR := le_trans hb_lo hb_hi
    have : (b : ℝ) ≤ (B : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hB_nn : 0 ≤ B := le_trans hb_nn hbB
  -- Branch 1: `s > S - b` (empty box since `s/S ≤ hH.s ≤ 1 - hH.b ≤ 1 - b/S`)!
  by_cases h1 : s > S - b
  · exfalso
    have : (s : ℝ) / SR > 1 - (b : ℝ) / SR := by
      have h1r : (S : ℝ) - (b : ℝ) < (s : ℝ) := by exact_mod_cast h1
      have : (S - b : ℝ) / SR = 1 - (b : ℝ) / SR := by field_simp [hS.ne']
      linarith [div_lt_div_of_pos_right h1r hS]
    linarith [hs_lo, hH.hs_c, hb_lo]
  set R' : Int := min R (S - b)
  set p : Int := Int.fdiv (a * a * S) (S * S + a * a)
  set AA : Int := u A A
  set P : Int := div AA (S + AA)
  set C : Int := S - b
  set L : Int := max 0 (u P (S - d e s))
  set c_hi : Int := C + div L e
  set ag : Int := d p (S - u e R')
  have hs_R' : hH.s ≤ (R' : ℝ) / SR := by
    have h1' : hH.s ≤ (S - b : ℝ) / SR := by
      have : (S - b : ℝ) / SR = 1 - (b : ℝ) / SR := by field_simp [hS.ne']
      linarith [hH.hs_c, hb_lo]
    dsimp only [R']
    by_cases hmin : R ≤ S - b
    · rw [min_eq_left hmin]; exact hs_hi
    · rw [min_eq_right (le_of_not_ge hmin)]; exact_mod_cast h1'
  have hsR' : s ≤ R' := by
    have : (s : ℝ) / SR ≤ (R' : ℝ) / SR := le_trans hs_lo hs_R'
    have : (s : ℝ) ≤ (R' : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  -- Bounds on `q := g^2 / (1 + g^2)`: `p / S ≤ q ≤ P / S`!
  set q : ℝ := g ^ 2 / (1 + g ^ 2)
  have h1g2_pos : 0 < 1 + g ^ 2 := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hp_le_q : (p : ℝ) / SR ≤ q := by
    have hden_pos : (0 : Int) < S * S + a * a := by nlinarith [S_pos]
    have h1' := fdiv_mul_le_self (a * a * S) hden_pos
    push_cast at h1'
    have hden_r : (0 : ℝ) < SR * SR + (a : ℝ) * (a : ℝ) := by positivity
    have h2 : (p : ℝ) / SR ≤ ((a : ℝ) / SR) ^ 2 / (1 + ((a : ℝ) / SR) ^ 2) := by
      rw [div_le_div_iff₀ hS (by positivity)]
      have h3 : (p : ℝ) * (1 + ((a : ℝ) / SR) ^ 2) * SR ^ 2 = (p : ℝ) * (SR * SR + (a : ℝ) * (a : ℝ)) := by
        field_simp [hS.ne']
      have h4 : ((a : ℝ) / SR) ^ 2 * SR * SR ^ 2 = (a : ℝ) * (a : ℝ) * SR := by
        field_simp [hS.ne']
      nlinarith [h1', h3, h4, sq_pos_of_pos hS]
    have hmono : ((a : ℝ) / SR) ^ 2 / (1 + ((a : ℝ) / SR) ^ 2) ≤ g ^ 2 / (1 + g ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) h1g2_pos]
      have ha2 : ((a : ℝ) / SR) ^ 2 ≤ g ^ 2 := by nlinarith [ha_r, hg_lo]
      nlinarith
    exact h2.trans hmono
  have hAA_ge : g ^ 2 ≤ (AA : ℝ) / SR := by
    have h1' : g ^ 2 ≤ ((A : ℝ) / SR) ^ 2 := by nlinarith [hg_pos, hg_hi]
    exact h1'.trans (by rw [sq]; exact le_u A A)
  have hAA_nn : 0 ≤ AA := by
    have h0 : (0 : ℝ) ≤ (AA : ℝ) / SR := le_trans (sq_nonneg g) hAA_ge
    have h1' : (0 : ℝ) ≤ (AA : ℝ) := by
      have := mul_nonneg h0 hS.le
      rwa [div_mul_cancel₀ _ hS.ne'] at this
    exact_mod_cast h1'
  have hAA_leS : AA ≤ S := by
    have h1' : A * A + S - 1 < (S + 1) * S := by nlinarith [S_pos, hA_pos, hA_le]
    have h2 : (AA : ℝ) * SR ≤ ((A * A + S - 1 : Int) : ℝ) := by
      simpa [AA, u, SR] using fdiv_mul_le_self (A * A + S - 1) S_pos
    have h3 : ((A * A + S - 1 : Int) : ℝ) < (((S + 1) * S : Int) : ℝ) := by exact_mod_cast h1'
    push_cast at h2 h3
    have h4 : (AA : ℝ) < (S : ℝ) + 1 := by nlinarith [h2, h3, hS]
    have h5 : AA < S + 1 := by exact_mod_cast (show (AA : ℝ) < ((S + 1 : Int) : ℝ) by push_cast; exact h4)
    omega
  have hP_ge_q : q ≤ (P : ℝ) / SR := by
    have h1' : g ^ 2 / (1 + g ^ 2) ≤ ((AA : ℝ) / SR) / (1 + (AA : ℝ) / SR) := by
      rw [div_le_div_iff₀ h1g2_pos (by linarith [sq_nonneg g, hAA_ge])]
      nlinarith [hAA_ge]
    have h2 : ((AA : ℝ) / SR) / (1 + (AA : ℝ) / SR) =
        ((AA : ℝ) / SR) / (((S + AA : Int) : ℝ) / SR) := by
      push_cast; field_simp [hS.ne']
    rw [h2] at h1'
    exact h1'.trans (le_div AA (by omega))
  have hP_lt_S : P < S := by
    have hS2 : (2 : Int) ≤ S := by decide
    have h1' : AA * S + (S + AA) - 1 < S * (S + AA) := by nlinarith [hS2, hAA_nn, hAA_leS]
    have h2 : (P : ℝ) * ((S + AA : Int) : ℝ) ≤ ((AA * S + (S + AA) - 1 : Int) : ℝ) := by
      simpa [P, div] using fdiv_mul_le_self (AA * S + (S + AA) - 1) (by omega : 0 < S + AA)
    have h3 : (P : ℝ) * ((S + AA : Int) : ℝ) < (S : ℝ) * ((S + AA : Int) : ℝ) := by
      have : ((AA * S + (S + AA) - 1 : Int) : ℝ) < ((S * (S + AA) : Int) : ℝ) := by exact_mod_cast h1'
      push_cast at h2 this ⊢; linarith
    have hpos : (0 : ℝ) < ((S + AA : Int) : ℝ) := by exact_mod_cast (show (0 : Int) < S + AA by omega)
    have h4 : (P : ℝ) < (S : ℝ) := by nlinarith
    exact_mod_cast h4
  -- Bounds on `Δ := q * (1 - ev * s)`: `ag / S ≤ Δ ≤ L / S`, and `c' ≤ c_hi / S`!
  set Δ : ℝ := q * (1 - ev * hH.s)
  set c' : ℝ := (1 - hH.b) + Δ / ev
  have hΔ_le_L : Δ ≤ (L : ℝ) / SR := by
    have h1es : 1 - ev * hH.s ≤ ((S - d e s : Int) : ℝ) / SR := by
      have hd := d_le e s
      have hmul : ev * ((s : ℝ) / SR) ≤ ev * hH.s := mul_le_mul_of_nonneg_left hs_lo hev_pos.le
      have hsub : ((S - d e s : Int) : ℝ) / SR = 1 - ((d e s : Int) : ℝ) / SR := by
        push_cast; field_simp [hS.ne']
      rw [hsub]; linarith
    have hP_nn : 0 ≤ (P : ℝ) / SR := le_trans hq_nn hP_ge_q
    have hprod : Δ ≤ ((P : ℝ) / SR) * (((S - d e s : Int) : ℝ) / SR) := by
      by_cases hneg : 1 - ev * hH.s ≤ 0
      · have hΔ0 : Δ = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hq_nn hneg) hH.hΔ_nn
        have hq_pos : 0 < q := div_pos (sq_pos_of_pos hg_pos) h1g2_pos
        have h1es0 : 1 - ev * hH.s = 0 := (mul_eq_zero.mp hΔ0).resolve_left hq_pos.ne'
        have hSdes_nn : 0 ≤ ((S - d e s : Int) : ℝ) / SR := by linarith only [h1es0, h1es]
        rw [hΔ0]; exact mul_nonneg hP_nn hSdes_nn
      · push Not at hneg
        exact (mul_le_mul_of_nonneg_right hP_ge_q hneg.le).trans
          (mul_le_mul_of_nonneg_left h1es hP_nn)
    have hle_u := hprod.trans (le_u P (S - d e s))
    have hL : ((u P (S - d e s) : Int) : ℝ) / SR ≤ (L : ℝ) / SR := by
      refine div_le_div_of_nonneg_right ?_ hS.le
      exact_mod_cast le_max_right (0 : Int) (u P (S - d e s))
    exact hle_u.trans hL
  have hag_le_Δ : (ag : ℝ) / SR ≤ Δ := by
    have h1es : ((S - u e R' : Int) : ℝ) / SR ≤ 1 - ev * hH.s := by
      have hu := le_u e R'
      have hmul : ev * hH.s ≤ ev * ((R' : ℝ) / SR) := mul_le_mul_of_nonneg_left hs_R' hev_pos.le
      have hsub : ((S - u e R' : Int) : ℝ) / SR = 1 - ((u e R' : Int) : ℝ) / SR := by
        push_cast; field_simp [hS.ne']
      rw [hsub]; linarith
    have hp_nn : 0 ≤ (p : ℝ) / SR := by
      have : 0 ≤ p := Int.fdiv_nonneg (by nlinarith [S_pos, ha_pos]) (by nlinarith [S_pos])
      exact div_nonneg (by exact_mod_cast this) hS.le
    by_cases hpos : 0 ≤ ((S - u e R' : Int) : ℝ) / SR
    · exact (d_le p (S - u e R')).trans
        ((mul_le_mul_of_nonneg_right hp_le_q hpos).trans (mul_le_mul_of_nonneg_left h1es hq_nn))
    · push Not at hpos
      have : (ag : ℝ) / SR ≤ 0 := (d_le p (S - u e R')).trans (mul_nonpos_of_nonneg_of_nonpos hp_nn hpos.le)
      exact this.trans hH.hΔ_nn
  have hc'_le : c' ≤ (c_hi : ℝ) / SR := by
    have hC : 1 - hH.b ≤ (C : ℝ) / SR := by
      have : (C : ℝ) / SR = 1 - (b : ℝ) / SR := by dsimp [C]; push_cast; field_simp [hS.ne']
      linarith [hb_lo]
    have hLdiv : Δ / ev ≤ ((div L e : Int) : ℝ) / SR :=
      (div_le_div_of_nonneg_right hΔ_le_L hev_pos.le).trans (le_div L he_pos)
    have hsum : (c_hi : ℝ) / SR = (C : ℝ) / SR + ((div L e : Int) : ℝ) / SR := by
      dsimp [c_hi]; push_cast; ring
    linarith
  -- Branch 2: `c_hi < 0`!
  by_cases h2 : c_hi < 0
  · exfalso
    have hc'0 : 0 ≤ c' := hH.hc'_nn
    have : (c_hi : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
    linarith only [hc'0, hc'_le, this]
  set tt : Int := d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e R')
  set aa : Int := d a a
  set tau : Int := C + max (u aa R') (u AA R')
  set rad : Int := u (S - ag) (u c_hi e)
  set j1 : Int := div ((r : Int) - tt) e
  set j2 : Int := div tau (2 * (if tau > 0 then a else A))
  set j : Int := min j1 j2
  set z : Int := u A B
  set T : Int := tau + z
  set h_hi : Int := j + Int.fdiv (B + 1) 2
  have hextract := leafOK_extract h1 rfl rfl rfl rfl rfl rfl rfl h2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hok
  have hri : rad * S ≤ (r : Int) * (r : Int) := hextract.1
  -- Extract `rOK : rad * S ≤ r^2` from `hri`!
  have hrOK : (rad : ℝ) / SR ≤ ((r : ℝ) / SR) ^ 2 := by
    have hrr : (rad : ℝ) * SR ≤ (r : ℝ) * (r : ℝ) := by exact_mod_cast hri
    rw [div_le_iff₀ hS]
    have : ((r : ℝ) / SR) ^ 2 * SR = (r : ℝ) * (r : ℝ) / SR := by field_simp [hS.ne']
    rw [this, le_div_iff₀ hS]
    exact hrr
  -- Bound `tt / S ≤ Δ / g`!
  have htt_le : (tt : ℝ) / SR ≤ Δ / g := by
    have hden_pos : (0 : Int) < S * S + a * a := by nlinarith [S_pos]
    set ga_lo : Int := Int.fdiv (a * S * S) (S * S + a * a)
    have hga_nn : 0 ≤ (ga_lo : ℝ) / SR := by
      have : 0 ≤ ga_lo := Int.fdiv_nonneg (by nlinarith [S_pos, ha_pos]) hden_pos.le
      exact div_nonneg (by exact_mod_cast this) hS.le
    have hga_le : (ga_lo : ℝ) / SR ≤ g / (1 + g ^ 2) := by
      have h1' := fdiv_mul_le_self (a * S * S) hden_pos
      push_cast at h1'
      have h2' : (ga_lo : ℝ) / SR ≤ ((a : ℝ) / SR) / (1 + ((a : ℝ) / SR) ^ 2) := by
        rw [div_le_div_iff₀ hS (by positivity)]
        have h3 : (ga_lo : ℝ) * (1 + ((a : ℝ) / SR) ^ 2) * SR ^ 2 =
            (ga_lo : ℝ) * (SR * SR + (a : ℝ) * (a : ℝ)) := by field_simp [hS.ne']
        have h4 : ((a : ℝ) / SR) * SR * SR ^ 2 = (a : ℝ) * SR * SR := by field_simp [hS.ne']
        nlinarith [h1', h3, h4, sq_pos_of_pos hS]
      have hmono : ((a : ℝ) / SR) / (1 + ((a : ℝ) / SR) ^ 2) ≤ g / (1 + g ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) h1g2_pos]
        have hdiff : g * (1 + ((a : ℝ) / SR) ^ 2) - ((a : ℝ) / SR) * (1 + g ^ 2) =
            (g - (a : ℝ) / SR) * (1 - g * ((a : ℝ) / SR)) := by ring
        have h1m : 0 ≤ 1 - g * ((a : ℝ) / SR) := by nlinarith [hg_le1, ha_r, hg_lo]
        nlinarith [hdiff, mul_nonneg (sub_nonneg.mpr hg_lo) h1m]
      exact h2'.trans hmono
    have hΔg : Δ / g = g / (1 + g ^ 2) * (1 - ev * hH.s) := by
      dsimp only [Δ, q]; field_simp [hg_pos.ne']
    have h1es : ((S - u e R' : Int) : ℝ) / SR ≤ 1 - ev * hH.s := by
      have hu := le_u e R'
      have hmul : ev * hH.s ≤ ev * ((R' : ℝ) / SR) := mul_le_mul_of_nonneg_left hs_R' hev_pos.le
      have hsub : ((S - u e R' : Int) : ℝ) / SR = 1 - ((u e R' : Int) : ℝ) / SR := by
        push_cast; field_simp [hS.ne']
      rw [hsub]; linarith
    by_cases hpos : 0 ≤ ((S - u e R' : Int) : ℝ) / SR
    · rw [hΔg]
      exact (d_le ga_lo (S - u e R')).trans
        ((mul_le_mul_of_nonneg_right hga_le hpos).trans
          (mul_le_mul_of_nonneg_left h1es (by positivity)))
    · push Not at hpos
      have : (tt : ℝ) / SR ≤ 0 :=
        (d_le ga_lo (S - u e R')).trans (mul_nonpos_of_nonneg_of_nonpos hga_nn hpos.le)
      exact this.trans (div_nonneg hH.hΔ_nn hg_pos.le)
  -- Bound `tau_true := (1 - b) + g^2 * s ≤ tau / S`!
  set tau_true : ℝ := (1 - hH.b) + g ^ 2 * hH.s
  have haa_le : (aa : ℝ) / SR ≤ g ^ 2 := by
    have h1' : (aa : ℝ) / SR ≤ ((a : ℝ) / SR) ^ 2 := by rw [sq]; exact d_le a a
    exact h1'.trans (by nlinarith [ha_r, hg_lo])
  have htau_le : tau_true ≤ (tau : ℝ) / SR := by
    have hC : 1 - hH.b ≤ (C : ℝ) / SR := by
      have : (C : ℝ) / SR = 1 - (b : ℝ) / SR := by dsimp [C]; push_cast; field_simp [hS.ne']
      linarith [hb_lo]
    have hg2s : g ^ 2 * hH.s ≤ ((max (u aa R') (u AA R') : Int) : ℝ) / SR := by
      by_cases hRpos : 0 ≤ (R' : ℝ) / SR
      · have h1' : g ^ 2 * hH.s ≤ ((AA : ℝ) / SR) * ((R' : ℝ) / SR) := by
          by_cases hs0 : 0 ≤ hH.s
          · exact (mul_le_mul_of_nonneg_right hAA_ge hs0).trans
              (mul_le_mul_of_nonneg_left hs_R' (div_nonneg (by exact_mod_cast hAA_nn : (0 : ℝ) ≤ AA) hS.le))
          · push Not at hs0
            exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) hs0.le).trans
              (mul_nonneg (div_nonneg (by exact_mod_cast hAA_nn) hS.le) hRpos)
        exact h1'.trans ((le_u AA R').trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le))
      · push Not at hRpos
        have hs_neg : hH.s ≤ 0 := le_trans hs_R' hRpos.le
        have h1' : g ^ 2 * hH.s ≤ ((aa : ℝ) / SR) * ((R' : ℝ) / SR) := by
          have haa_nn : 0 ≤ (aa : ℝ) / SR := by
            have : 0 ≤ aa := Int.fdiv_nonneg (by nlinarith [ha_pos]) S_pos.le
            exact div_nonneg (by exact_mod_cast this) hS.le
          exact (mul_le_mul_of_nonpos_right haa_le hs_neg).trans
            (mul_le_mul_of_nonneg_left hs_R' haa_nn)
        exact h1'.trans ((le_u aa R').trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le))
    have hsum : (tau : ℝ) / SR = (C : ℝ) / SR + ((max (u aa R') (u AA R') : Int) : ℝ) / SR := by
      dsimp [tau]; push_cast; ring
    linarith
  -- Bound `h - U0 ≤ j / S`!
  have hj1_ge : hH.h - hH.U0 ≤ (j1 : ℝ) / SR := by
    have hrad_ge : (1 - Δ) * (ev * c') ≤ (rad : ℝ) / SR := by
      have h1Δ : 1 - Δ ≤ ((S - ag : Int) : ℝ) / SR := by
        have : ((S - ag : Int) : ℝ) / SR = 1 - (ag : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith [hag_le_Δ]
      have hec' : ev * c' ≤ ((u c_hi e : Int) : ℝ) / SR := by
        have h1' : ev * c' ≤ ((c_hi : ℝ) / SR) * ((e : ℝ) / SR) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc'_le hev_pos.le
        exact h1'.trans (le_u c_hi e)
      have h1Δ_nn : 0 ≤ 1 - Δ := by
        have hΔ1 : Δ ≤ 1 := hH.hΔ_le1
        linarith only [hΔ1]
      have hec'_nn : 0 ≤ ev * c' := mul_nonneg hev_pos.le hH.hc'_nn
      exact ((mul_le_mul_of_nonneg_right h1Δ hec'_nn).trans
        (mul_le_mul_of_nonneg_left hec' (le_trans h1Δ_nn h1Δ))).trans (le_u (S - ag) (u c_hi e))
    have hsqrt_le : Real.sqrt ((1 - Δ) * (ev * c')) ≤ (r : ℝ) / SR := by
      rw [Real.sqrt_le_iff]
      exact ⟨div_nonneg (Nat.cast_nonneg r) hS.le, hrad_ge.trans hrOK⟩
    have hphys : ev * (hH.h - hH.U0) ≤ (r : ℝ) / SR - (tt : ℝ) / SR := by
      have hp : Δ / g + ev * hH.h ≤ Real.sqrt ((1 - Δ) * (ev * c')) + ev * hH.U0 := hH.hh_phys
      linarith only [hp, hsqrt_le, htt_le]
    have hdiv : hH.h - hH.U0 ≤ (((r : Int) - tt : Int) : ℝ) / SR / ev := by
      rw [le_div_iff₀ hev_pos]
      have : (((r : Int) - tt : Int) : ℝ) / SR = (r : ℝ) / SR - (tt : ℝ) / SR := by push_cast; ring
      linarith
    exact hdiv.trans (le_div ((r : Int) - tt) he_pos)
  have hj2_ge : hH.h - hH.U0 ≤ (j2 : ℝ) / SR := by
    have h1' : 2 * g * (hH.h - hH.U0) ≤ tau_true := by linarith [hH.h2gh]
    have hden_pos : (0 : Int) < 2 * (if tau > 0 then a else A) := by
      split_ifs <;> omega
    have h2' : hH.h - hH.U0 ≤ ((tau : ℝ) / SR) / (((2 * (if tau > 0 then a else A) : Int) : ℝ) / SR) := by
      have hd_pos : (0 : ℝ) < ((2 * (if tau > 0 then a else A) : Int) : ℝ) / SR :=
        div_pos (by exact_mod_cast hden_pos) hS
      rw [le_div_iff₀ hd_pos]
      by_cases htpos : tau > 0
      · rw [if_pos htpos]
        have htaur : 0 ≤ (tau : ℝ) / SR := div_nonneg (by exact_mod_cast htpos.le) hS.le
        have h2a : ((2 * a : Int) : ℝ) / SR = 2 * ((a : ℝ) / SR) := by push_cast; ring
        rw [h2a]
        by_cases hhu : 0 ≤ hH.h - hH.U0
        · have : (hH.h - hH.U0) * (2 * ((a : ℝ) / SR)) ≤ 2 * g * (hH.h - hH.U0) := by nlinarith [hg_lo, hhu]
          linarith [this, h1', htau_le]
        · push Not at hhu
          exact (mul_nonpos_of_nonpos_of_nonneg hhu.le (by positivity)).trans htaur
      · rw [if_neg htpos]
        have htaur : (tau : ℝ) / SR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt htpos) hS.le
        have hhu_neg : hH.h - hH.U0 ≤ 0 := by nlinarith [h1', htau_le, htaur, hg_pos]
        have h2A : ((2 * A : Int) : ℝ) / SR = 2 * ((A : ℝ) / SR) := by push_cast; ring
        rw [h2A]
        nlinarith [h1', htau_le, hg_hi, hhu_neg]
    exact h2'.trans (le_div tau hden_pos)
  have hj_ge : hH.h - hH.U0 ≤ (j : ℝ) / SR := by
    dsimp only [j]
    by_cases hmin : j1 ≤ j2
    · rw [min_eq_left hmin]; exact hj1_ge
    · rw [min_eq_right (le_of_not_ge hmin)]; exact hj2_ge
  -- Bound `2 * g * U0 ≤ z / S`, `τ_K ≤ T / S`, `h ≤ h_hi / S`!
  set z_true : ℝ := 2 * g * hH.U0
  set τ_K : ℝ := tau_true + z_true
  have hz_nn : 0 ≤ z_true := by
    dsimp only [z_true]; exact mul_nonneg (by linarith only [hg_pos]) hH.hU0_nn
  have hz_le : z_true ≤ (z : ℝ) / SR := by
    have h1' : z_true ≤ g * hH.b := by
      dsimp only [z_true]; nlinarith only [hH.hU0_le, hg_pos]
    have h2' : g * hH.b ≤ ((A : ℝ) / SR) * ((B : ℝ) / SR) :=
      (mul_le_mul_of_nonneg_right hg_hi hH.hb0).trans
        (mul_le_mul_of_nonneg_left hb_hi (div_nonneg (by exact_mod_cast hA_pos.le) hS.le))
    exact (h1'.trans h2').trans (le_u A B)
  have hT_ge : τ_K ≤ (T : ℝ) / SR := by
    have : (T : ℝ) / SR = (tau : ℝ) / SR + (z : ℝ) / SR := by dsimp [T]; push_cast; ring
    linarith only [htau_le, hz_le, this]
  have hh_le : hH.h ≤ (h_hi : ℝ) / SR := by
    have hB2 : hH.b / 2 ≤ ((Int.fdiv (B + 1) 2 : Int) : ℝ) / SR := by
      have h2' : (B : ℝ) ≤ ((Int.fdiv (B + 1) 2 : Int) : ℝ) * 2 := by
        simpa [show B + 2 - 1 = B + 1 by omega] using ceil_fdiv_ge B (by decide : (0 : Int) < 2)
      have h3 : (B : ℝ) / SR / 2 ≤ ((Int.fdiv (B + 1) 2 : Int) : ℝ) / SR := by
        rw [div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith only [h2', hS]
      linarith only [hb_hi, h3]
    have hsum : (h_hi : ℝ) / SR = (j : ℝ) / SR + ((Int.fdiv (B + 1) 2 : Int) : ℝ) / SR := by
      dsimp [h_hi]; push_cast; ring
    linarith only [hj_ge, hH.hU0_le, hB2, hsum]
  -- Branch 3: `h_hi < 0 || T < 0`!
  have h2g_τ : 2 * g * hH.h ≤ τ_K := by
    have := hH.h2gh
    dsimp only [τ_K, tau_true, z_true]; linarith only [this]
  have hτ_nn : 0 ≤ τ_K := by nlinarith only [h2g_τ, hg_pos, hH.hh_nn]
  have hc'_nn_c : 0 ≤ c' := hH.hc'_nn
  by_cases h3 : h_hi < 0 ∨ T < 0
  · exfalso
    rcases h3 with hhneg | hTneg
    · have : (h_hi : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hhneg) hS
      linarith only [hH.hh_nn, hh_le, this]
    · have : (T : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hTneg) hS
      linarith only [hτ_nn, hT_ge, this]
  -- Hand off Stage 2 + final assembly to standalone `jzAssembly_sound`!
  exact jzAssembly_sound ha_pos hA_pos hsR' hAA_nn hP_lt_S
    (not_lt.mp (fun ht => h3 (Or.inr ht))) rfl rfl rfl hH
    hg_pos hg_hi hb_lo hb_hi hs_lo hs_R' haa_le hAA_ge hP_ge_q hc'_le
    htau_le hj_ge hz_le hT_ge hh_le hτ_nn (hextract.2 h3)

theorem checkTree_sound {e k : Int} (he_pos : 0 < e) (he_le : e ≤ S)
    {g K2 : ℝ} (hH : ExtHyp g ((e : ℝ) / SR) K2) :
    ∀ (t : SplitTree) (a A b B s R : Int),
      0 < a → A ≤ S → 0 ≤ b → B ≤ 2 * S →
      (a : ℝ) / SR ≤ g → g ≤ (A : ℝ) / SR →
      (b : ℝ) / SR ≤ hH.b → hH.b ≤ (B : ℝ) / SR →
      (s : ℝ) / SR ≤ hH.s → hH.s ≤ (R : ℝ) / SR →
      checkTree e k a A b B s R t = true →
      K2 ≤ (k : ℝ) / SR
  | .leaf r, a, A, b, B, s, R, ha, hA, hb, hB, hg1, hg2, hb1, hb2, hs1, hs2, hok =>
      leafOK_sound ha hA hb hB he_pos he_le hH hg1 hg2 hb1 hb2 hs1 hs2 hok
  | .g t1 t2, a, A, b, B, s, R, ha, hA, hb, hB, hg1, hg2, hb1, hb2, hs1, hs2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      set m := Int.fdiv (a + A) 2
      have ham : a ≤ m := by
        have haA : a ≤ A := by
          have : (a : ℝ) / SR ≤ (A : ℝ) / SR := le_trans hg1 hg2
          exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
        have h1 : 2 * a ≤ a + A := by omega
        have h2 := Int.mul_fdiv_add_fmod (a + A) 2
        have h3 : Int.fmod (a + A) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
        omega
      have hmA : m ≤ A := by
        have haA : a ≤ A := by
          have : (a : ℝ) / SR ≤ (A : ℝ) / SR := le_trans hg1 hg2
          exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
        have h2 := Int.mul_fdiv_add_fmod (a + A) 2
        have h3 : 0 ≤ Int.fmod (a + A) 2 := Int.fmod_nonneg_of_pos _ (by decide)
        omega
      by_cases hgm : g ≤ (m : ℝ) / SR
      · exact checkTree_sound he_pos he_le hH t1 a m b B s R ha (le_trans hmA hA) hb hB
          hg1 hgm hb1 hb2 hs1 hs2 hok.1
      · exact checkTree_sound he_pos he_le hH t2 m A b B s R (lt_of_lt_of_le ha ham) hA hb hB
          (le_of_not_ge hgm) hg2 hb1 hb2 hs1 hs2 hok.2
  | .b t1 t2, a, A, b, B, s, R, ha, hA, hb, hB, hg1, hg2, hb1, hb2, hs1, hs2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      set m := Int.fdiv (b + B) 2
      have hbm : b ≤ m := by
        have hbB : b ≤ B := by
          have : (b : ℝ) / SR ≤ (B : ℝ) / SR := le_trans hb1 hb2
          exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
        have h2 := Int.mul_fdiv_add_fmod (b + B) 2
        have h3 : Int.fmod (b + B) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
        omega
      have hmB : m ≤ B := by
        have hbB : b ≤ B := by
          have : (b : ℝ) / SR ≤ (B : ℝ) / SR := le_trans hb1 hb2
          exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
        have h2 := Int.mul_fdiv_add_fmod (b + B) 2
        have h3 : 0 ≤ Int.fmod (b + B) 2 := Int.fmod_nonneg_of_pos _ (by decide)
        omega
      by_cases hbm' : hH.b ≤ (m : ℝ) / SR
      · exact checkTree_sound he_pos he_le hH t1 a A b m s R ha hA hb (le_trans hmB hB)
          hg1 hg2 hb1 hbm' hs1 hs2 hok.1
      · exact checkTree_sound he_pos he_le hH t2 a A m B s R ha hA (le_trans hb hbm) hB
          hg1 hg2 (le_of_not_ge hbm') hb2 hs1 hs2 hok.2
  | .s t1 t2, a, A, b, B, s, R, ha, hA, hb, hB, hg1, hg2, hb1, hb2, hs1, hs2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      set m := Int.fdiv (s + R) 2
      by_cases hsm : hH.s ≤ (m : ℝ) / SR
      · exact checkTree_sound he_pos he_le hH t1 a A b B s m ha hA hb hB
          hg1 hg2 hb1 hb2 hs1 hsm hok.1
      · exact checkTree_sound he_pos he_le hH t2 a A b B m R ha hA hb hB
          hg1 hg2 hb1 hb2 (le_of_not_ge hsm) hs2 hok.2

theorem checkRow_sound {gLo gHi e k : Int} {t : SplitTree}
    (hgLo : 0 < gLo) (hgHi : gHi ≤ S) (he_pos : 0 < e) (he_le : e ≤ S)
    (hok : checkRow gLo gHi e k t = true)
    {g K2 : ℝ} (hg1 : (gLo : ℝ) / SR ≤ g) (hg2 : g ≤ (gHi : ℝ) / SR)
    (hH : ExtHyp g ((e : ℝ) / SR) K2) :
    K2 ≤ (k : ℝ) / SR := by
  have hS := SR_pos
  have h0 : ((0 : Int) : ℝ) / SR ≤ hH.b := by simpa using hH.hb0
  have h2 : hH.b ≤ ((2 * S : Int) : ℝ) / SR := by
    have : ((2 * S : Int) : ℝ) / SR = 2 := by push_cast; field_simp [hS.ne']
    linarith [hH.hb2]
  have hs1 : ((-S : Int) : ℝ) / SR ≤ hH.s := by
    have : ((-S : Int) : ℝ) / SR = -1 := by push_cast; field_simp [hS.ne']
    linarith [hH.hs_lo]
  have hs2 : hH.s ≤ (S : ℝ) / SR := by
    have : (S : ℝ) / SR = 1 := by field_simp [hS.ne']
    linarith [hH.hs_hi]
  exact checkTree_sound he_pos he_le hH t gLo gHi 0 (2 * S) (-S) S
    hgLo hgHi le_rfl le_rfl hg1 hg2 h0 h2 hs1 hs2 hok

#print axioms checkRow_sound

end Qutrit.ConditionalSoundness
