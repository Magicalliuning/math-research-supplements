import TiltChecker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Complete real-arithmetic soundness proof for `TiltChecker.lean` (`a22886` Lemma
`lem:tilt-test` / `checks/tilts.py`):

For any of the 5 rows of `thm:comparison`, if `TiltChecker.checkTiltRow row eLo eHi t = true`
then every parameter tuple satisfying `TiltHyp row` with `eLo / 1000 ≤ ε ≤ eHi / 1000`
admits a tilt `r ∈ [0, 1]` satisfying the strict comparison inequality `eq:tilt`:
  `z^2 + 2 z J_* + S_*^2 - 1/8 + 2 L_r (z + L_r) < (A1 + (A0 - A1) r)^2`. -/

noncomputable section
open scoped Real

namespace Qutrit.TiltSoundness
open Qutrit.TiltChecker

abbrev SR : ℝ := (S : ℝ)

private theorem S_pos : (0 : Int) < S := by decide
private theorem SR_pos : (0 : ℝ) < SR := by norm_num [SR, S]

/-! ### 1. Exact fixed-point rounding lemmas at scale `S = 10^12` -/

private theorem fdiv_mul_le_self (x : Int) {b : Int} (hb : 0 < b) :
    ((Int.fdiv x b : Int) : ℝ) * (b : ℝ) ≤ (x : ℝ) := by
  have h : Int.fdiv x b * b ≤ x := by
    have h1 := Int.mul_fdiv_add_fmod x b
    have h2 : 0 ≤ Int.fmod x b := Int.fmod_nonneg_of_pos x hb
    have h3 : Int.fdiv x b * b = b * Int.fdiv x b := Int.mul_comm _ _
    omega
  exact_mod_cast h

private theorem ceil_fdiv_ge (x : Int) {b : Int} (hb : 0 < b) :
    (x : ℝ) ≤ ((Int.fdiv (x + b - 1) b : Int) : ℝ) * (b : ℝ) := by
  have h : x ≤ Int.fdiv (x + b - 1) b * b := by
    have h1 := Int.mul_fdiv_add_fmod (x + b - 1) b
    have h2 : Int.fmod (x + b - 1) b < b := Int.fmod_lt_of_pos (x + b - 1) hb
    have h3 : Int.fdiv (x + b - 1) b * b = b * Int.fdiv (x + b - 1) b := Int.mul_comm _ _
    omega
  exact_mod_cast h

private theorem d_le (a b : Int) :
    ((d a b : Int) : ℝ) / SR ≤ ((a : ℝ) / SR) * ((b : ℝ) / SR) := by
  have hS := SR_pos
  have h := fdiv_mul_le_self (a * b) S_pos
  push_cast at h
  rw [div_le_iff₀ hS]
  have hmul : ((a : ℝ) / SR) * ((b : ℝ) / SR) * SR = (a : ℝ) * (b : ℝ) / SR := by
    field_simp [hS.ne']
  rw [hmul, le_div_iff₀ hS]
  exact h

private theorem le_u (a b : Int) :
    ((a : ℝ) / SR) * ((b : ℝ) / SR) ≤ ((u a b : Int) : ℝ) / SR := by
  have hS := SR_pos
  have h := ceil_fdiv_ge (a * b) S_pos
  push_cast at h
  rw [le_div_iff₀ hS]
  have hmul : ((a : ℝ) / SR) * ((b : ℝ) / SR) * SR = (a : ℝ) * (b : ℝ) / SR := by
    field_simp [hS.ne']
  rw [hmul, div_le_iff₀ hS]
  exact h

private theorem divD_le (a : Int) {b : Int} (hb : 0 < b) :
    ((divD a b : Int) : ℝ) / SR ≤ ((a : ℝ) / SR) / ((b : ℝ) / SR) := by
  have hS := SR_pos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h := fdiv_mul_le_self (a * S) hb
  push_cast at h
  have h1 : ((a : ℝ) / SR) / ((b : ℝ) / SR) = (a : ℝ) / (b : ℝ) := by
    field_simp [hS.ne', hbr.ne']
  rw [h1, div_le_div_iff₀ hS hbr]
  exact h

private theorem le_divU (a : Int) {b : Int} (hb : 0 < b) :
    ((a : ℝ) / SR) / ((b : ℝ) / SR) ≤ ((divU a b : Int) : ℝ) / SR := by
  have hS := SR_pos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h := ceil_fdiv_ge (a * S) hb
  push_cast at h
  have h1 : ((a : ℝ) / SR) / ((b : ℝ) / SR) = (a : ℝ) / (b : ℝ) := by
    field_simp [hS.ne', hbr.ne']
  rw [h1, div_le_div_iff₀ hbr hS]
  exact h

private theorem div_const_le_ceil (x : Int) {k : Int} (hk : 0 < k) :
    ((x : ℝ) / SR) / (k : ℝ) ≤ ((Int.fdiv (x + k - 1) k : Int) : ℝ) / SR := by
  have hS := SR_pos
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := ceil_fdiv_ge x hk
  rw [div_div, div_le_div_iff₀ (mul_pos hS hkr) hS]
  nlinarith [h, hS]

private theorem div2_le_ceil (x : Int) :
    ((x : ℝ) / SR) / 2 ≤ ((Int.fdiv (x + 1) 2 : Int) : ℝ) / SR := by
  simpa [show x + 2 - 1 = x + 1 by omega] using div_const_le_ceil x (by decide : (0 : Int) < 2)

private theorem div4_le_ceil (x : Int) :
    ((x : ℝ) / SR) / 4 ≤ ((Int.fdiv (x + 3) 4 : Int) : ℝ) / SR := by
  simpa [show x + 4 - 1 = x + 3 by omega] using div_const_le_ceil x (by decide : (0 : Int) < 4)

private theorem d_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ d a b :=
  Int.fdiv_nonneg (mul_nonneg ha hb) S_pos.le

private theorem u_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ u a b := by
  unfold u
  exact Int.fdiv_nonneg (by nlinarith [S_pos, ha, hb]) S_pos.le

private theorem divU_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ divU a b := by
  unfold divU
  exact Int.fdiv_nonneg (by nlinarith [S_pos, ha, hb]) hb.le

/-- Monotonicity of `w ↦ r * w / (1 + √(1 - r + r * w^2))` for `r, w ∈ [0, 1]`. -/
private theorem tilt_Lr_mono {r w wHi : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ wHi) :
    r * w / (1 + Real.sqrt (1 - r + r * w ^ 2)) ≤
    r * wHi / (1 + Real.sqrt (1 - r + r * wHi ^ 2)) := by
  have harg1 : 0 ≤ 1 - r + r * w ^ 2 := by nlinarith [sq_nonneg w]
  have harg2 : 0 ≤ 1 - r + r * wHi ^ 2 := by nlinarith [sq_nonneg wHi]
  have hd1 : 0 < 1 + Real.sqrt (1 - r + r * w ^ 2) := by positivity
  have hd2 : 0 < 1 + Real.sqrt (1 - r + r * wHi ^ 2) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hcross : w * Real.sqrt (1 - r + r * wHi ^ 2) ≤ wHi * Real.sqrt (1 - r + r * w ^ 2) := by
    have hlhs_nn : 0 ≤ w * Real.sqrt (1 - r + r * wHi ^ 2) := mul_nonneg hw0 (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ wHi * Real.sqrt (1 - r + r * w ^ 2) := mul_nonneg (hw0.trans hw) (Real.sqrt_nonneg _)
    have hsq : (w * Real.sqrt (1 - r + r * wHi ^ 2)) ^ 2 ≤
        (wHi * Real.sqrt (1 - r + r * w ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt harg2, Real.sq_sqrt harg1]
      have hdiff : wHi ^ 2 * (1 - r + r * w ^ 2) - w ^ 2 * (1 - r + r * wHi ^ 2) =
          (1 - r) * (wHi - w) * (wHi + w) := by ring
      have hnn : 0 ≤ (1 - r) * (wHi - w) * (wHi + w) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    nlinarith [hsq, hlhs_nn, hrhs_nn]
  nlinarith [hcross, hr0, hw]

/-- Algebraic identity for `L_r`: `x * (1 - √γ) / T = r * w / (√ε * (1 + √γ))`. -/
private theorem Lr_eq {ε w r : ℝ} (hε : 0 < ε) (hw1 : w < 1) (hw0 : 0 < w)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let x := w * Real.sqrt ε
    let T := ε * (1 - w ^ 2)
    let γ := 1 - r * T / ε
    x * (1 - Real.sqrt γ) / T = r * w / (Real.sqrt ε * (1 + Real.sqrt γ)) := by
  intro x T γ
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hT_pos : 0 < T := mul_pos hε h1w2
  have hγ_eq : γ = 1 - r + r * w ^ 2 := by
    dsimp only [γ, T]; field_simp [hε.ne']; ring
  have hγ_nn : 0 ≤ γ := by rw [hγ_eq]; nlinarith [sq_nonneg w]
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hd_pos : 0 < 1 + Real.sqrt γ := by positivity
  have h1mγ : 1 - γ = r * (1 - w ^ 2) := by rw [hγ_eq]; ring
  have hsq : (1 - Real.sqrt γ) * (1 + Real.sqrt γ) = r * (1 - w ^ 2) := by
    have : (1 - Real.sqrt γ) * (1 + Real.sqrt γ) = 1 - (Real.sqrt γ) ^ 2 := by ring
    rw [this, Real.sq_sqrt hγ_nn, h1mγ]
  rw [div_eq_div_iff hT_pos.ne' (mul_pos hsqrt_pos hd_pos).ne']
  dsimp only [x, T]
  have hε_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  calc
    w * Real.sqrt ε * (1 - Real.sqrt γ) * (Real.sqrt ε * (1 + Real.sqrt γ))
        = w * (Real.sqrt ε * Real.sqrt ε) * ((1 - Real.sqrt γ) * (1 + Real.sqrt γ)) := by ring
    _ = w * ε * (r * (1 - w ^ 2)) := by rw [hε_sq, hsq]
    _ = r * w * (ε * (1 - w ^ 2)) := by ring

/-! ### 2. Scalar hypothesis structure for `lem:tilt-test` -/

def rowA1 (row : TiltRow) : ℝ := (row.a1 : ℝ) / 1000

def rowA0 (row : TiltRow) (ε : ℝ) : ℝ :=
  max ((row.a0 : ℝ) / 1000)
    (if row.isRow0 then Real.sqrt (2 / (3 * ε))
     else (row.a1 : ℝ) / 1000 + ((row.curve : ℝ) / 1000) / ε)

/-- Exact scalar inequalities from `lem:excess`, `lem:corner`, and `lem:coupling`. -/
structure TiltHyp (row : TiltRow) where
  ε : ℝ
  w : ℝ
  z : ℝ
  g : ℝ
  a : ℝ
  c : ℝ
  d : ℝ
  h : ℝ
  J_star : ℝ
  hε_pos : 0 < ε
  hε_lt1 : ε < 1
  hw_pos : 0 < w
  hw_lt1 : w < 1
  hz_nn : 0 ≤ z
  hz_le1 : z ≤ 1
  hg_nn : 0 ≤ g
  hg_max : g ≤ (row.gMax : ℝ) / 1000
  hc_nn : 0 ≤ c
  hd_nn : 0 ≤ d
  ha_lo : 1 - (g ^ 2 / (1 + g ^ 2)) * (1 + ε) ≤ a
  hc_hi : c ≤ ε * (1 - z * (1 - w ^ 2)) + (g ^ 2 / (1 + g ^ 2)) * (1 + ε)
  hd_hi : d ≤ Real.sqrt c - w * Real.sqrt ε
  hd_lo : (1 - ε) * g / (1 + g ^ 2) ≤ d
  h2ud : 2 * (w * Real.sqrt ε / (ε * (1 - w ^ 2))) * d ≤ 1 - z
  hh_lo : w * Real.sqrt ε ≤ h
  hh_hi : h ≤ w * Real.sqrt ε + ε * (1 - w ^ 2) * z / 2
  hJ_phys : J_star ≤ c / ((1 / (1 + g ^ 2)) * (ε * (1 - w ^ 2)))
  hJ_blocks : J_star ≤ (1 + g ^ 2) * ((1 - z) + w ^ 2 / (1 - w ^ 2)) +
    2 * g * (w * Real.sqrt ε / (ε * (1 - w ^ 2)) + z)
  hJ_case_h : g * max d h < a → d ≤ h →
    J_star ≤ ((1 - z) + (ε * (1 - w ^ 2)) * z ^ 2 / 4 + d ^ 2 / (ε * (1 - w ^ 2)) +
      2 * (w * Real.sqrt ε / (ε * (1 - w ^ 2))) * d + d * z) /
      (a * (1 / (1 + g ^ 2)) * (1 - g * h / a) ^ 2)
  hJ_case_d : g * max d h < a → h < d →
    J_star ≤ ((1 - z) + w ^ 2 / (1 - w ^ 2) +
      2 * (w * Real.sqrt ε / (ε * (1 - w ^ 2))) * d + 2 * d * z) /
      (a * (1 / (1 + g ^ 2)) * (1 - g * d / a) ^ 2)

/-- The residual comparison inequality `eq:tilt` at tilt `r ∈ [0, 1]`. -/
def tiltSStar {row : TiltRow} (hH : TiltHyp row) : ℝ :=
  let x := hH.w * Real.sqrt hH.ε
  let T := hH.ε * (1 - hH.w ^ 2)
  let B := 1 - hH.z
  let q := hH.g ^ 2 / (1 + hH.g ^ 2)
  let m_star := x ^ 2 / T
  (1 + hH.g ^ 2) * B + (1 + (2 + hH.g ^ 2) * hH.ε) * q * m_star / hH.a +
    (2 + hH.g ^ 2) * (hH.d + x / 4) * hH.z / hH.a

def tiltLr {row : TiltRow} (hH : TiltHyp row) (r : ℝ) : ℝ :=
  let x := hH.w * Real.sqrt hH.ε
  let T := hH.ε * (1 - hH.w ^ 2)
  x * (1 - Real.sqrt (1 - r * T / hH.ε)) / T

def tiltIneq {row : TiltRow} (hH : TiltHyp row) (r : ℝ) : Prop :=
  let A1 := rowA1 row
  let A0 := rowA0 row hH.ε
  let S_star := tiltSStar hH
  let Lr := tiltLr hH r
  hH.z ^ 2 + 2 * hH.z * hH.J_star + S_star ^ 2 - 1 / 8 + 2 * Lr * (hH.z + Lr) <
    (A1 + (A0 - A1) * r) ^ 2

/-! ### 3. Zero-zeta extraction of `leafOK` conditions via opaque stage helpers -/

private def stepGFn (l E R gv : Int) : Int :=
  if l > 0 then min gv (divU (u R (S + u gv gv)) (S - E)) else gv

private def RFn (l y Q1I : Int) : Int :=
  if l > 0 then divU (u (S - y) (u Q1I (S - d l l))) (2 * l) else 0

private def gHiFn (row : TiltRow) (l y E Q1I : Int) : Int :=
  let R := RFn l y Q1I
  stepGFn l E R (stepGFn l E R (stepGFn l E R (row.gMax * 1000000000)))

private def pHiFn (g : Int) : Int := divU (u g g) (S + u g g)
private def aLoFn (g E : Int) : Int := S - u (pHiFn g) (S + E)
private def cHiFn (y r E g : Int) : Int := u E (S - d y (S - u r r)) + u (pHiFn g) (S + E)

private def tHiFn (l y qI Q1I rtCI : Int) : Int :=
  let t0 := rtCI - d qI l
  if l > 0 then min t0 (RFn l y Q1I) else t0

private def nomFn (row : TiltRow) (l r y Y e E qI Q1I rtCI : Int) : Int :=
  let B := S - y
  let x0 := d qI l
  let x := u Q1I r
  let oneMR2 := S - u r r
  let oneML2 := S - d l l
  let T0 := d e oneMR2
  let T := u E oneML2
  let g := gHiFn row l y E Q1I
  let gg := u g g
  let p := pHiFn g
  let a := aLoFn g E
  let c := cHiFn y r E g
  let t := tHiFn l y qI Q1I rtCI
  let h := x + Int.fdiv (u Y T + 1) 2
  let ghA := divU (u g h) a
  let gtA := divU (u g t) a
  let t1 := min t h
  let U1_0 := Int.fdiv (B + 1) 2
  let U2_0 := U1_0
  let denBeta := 4 * d (S - E) (S - E)
  let beta0 := divU (u T (u (u B B) (S + gg))) denBeta
  let hasM := decide (r < S) && decide (oneMR2 > 0)
  let m := if hasM then divU (u r r) oneMR2 else 0
  let U2 := if hasM then min U2_0 m else U2_0
  let beta := if hasM then min beta0 (u p m) else beta0
  let qMR := d qI oneMR2
  let hasV := decide (T0 > 0) && decide (qMR > 0)
  let v := if hasV then divU r qMR else 0
  let U1 := if hasV then min U1_0 (u v t) else U1_0
  let U3_0 := U1 + Int.fdiv (u t1 Y + 1) 2
  let U3_1 := if T0 > 0 then min U3_0 (divU (u t1 t1) T0) else U3_0
  let l2 := d l l
  let U3 := if l > 0 && l2 > 0 then min U3_1 (divU (u (u B B) oneML2) (4 * l2)) else U3_1
  let H := u (S + gg) B + divU (u (S + u E (2 * S + gg)) beta) a +
           divU (u (2 * S + gg) (u (t + Int.fdiv (x + 3) 4) Y)) a
  let denH := d (d a (S - p)) (d (S - ghA) (S - ghA))
  let denT := d (d a (S - p)) (d (S - gtA) (S - gtA))
  let jH := divU (B + Int.fdiv (u T (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y) denH
  let jD := if t ≥ x0 then divU (B + U2 + 2 * U1 + 2 * u t Y) denT else 0
  let j0 := max jH jD
  let denJ1 := d T0 (S - p)
  let j1 := if T0 > 0 && denJ1 > 0 then min j0 (divU c denJ1) else j0
  let j := if T0 > 0 && hasM && hasV then
             min j1 (u (S + gg) (B + m) + 2 * u g (v + Y))
           else j1
  u Y Y + 2 * u Y j + u H H - 125000000000

private theorem leafOK_extract {row : TiltRow} {l r y Y e E : Int} {w : LeafWit}
    (hok : leafOK row l r y Y e E w = true) :
    let B := S - y
    let qI : Int := w.q
    let Q1I : Int := w.Q1
    let rtCI : Int := w.rtC
    let cRtI : Int := w.cRt
    let dzI : Int := w.dz
    let x0 := d qI l
    let x := u Q1I r
    let oneMR2 := S - u r r
    let oneML2 := S - d l l
    let T0 := d e oneMR2
    let T := u E oneML2
    let g := gHiFn row l y E Q1I
    let gg := u g g
    let p := pHiFn g
    let a := aLoFn g E
    let c := cHiFn y r E g
    let t := tHiFn l y qI Q1I rtCI
    qI * qI ≤ e * S ∧ E * S ≤ Q1I * Q1I ∧ E < S ∧
    0 < a ∧ p < S ∧ c * S ≤ rtCI * rtCI ∧
    (t < 0 ∨
      (let h := x + Int.fdiv (u Y T + 1) 2
       let ghA := divU (u g h) a
       let gtA := divU (u g t) a
       let t1 := min t h
       let U1_0 := Int.fdiv (B + 1) 2
       let U2_0 := U1_0
       let denBeta := 4 * d (S - E) (S - E)
       let beta0 := divU (u T (u (u B B) (S + gg))) denBeta
       let hasM := decide (r < S) && decide (oneMR2 > 0)
       let m := if hasM then divU (u r r) oneMR2 else 0
       let U2 := if hasM then min U2_0 m else U2_0
       let beta := if hasM then min beta0 (u p m) else beta0
       let qMR := d qI oneMR2
       let hasV := decide (T0 > 0) && decide (qMR > 0)
       let v := if hasV then divU r qMR else 0
       let U1 := if hasV then min U1_0 (u v t) else U1_0
       let U3_0 := U1 + Int.fdiv (u t1 Y + 1) 2
       let U3_1 := if T0 > 0 then min U3_0 (divU (u t1 t1) T0) else U3_0
       let l2 := d l l
       let U3 := if l > 0 && l2 > 0 then min U3_1 (divU (u (u B B) oneML2) (4 * l2)) else U3_1
       let H := u (S + gg) B + divU (u (S + u E (2 * S + gg)) beta) a +
                divU (u (2 * S + gg) (u (t + Int.fdiv (x + 3) 4) Y)) a
       let denH := d (d a (S - p)) (d (S - ghA) (S - ghA))
       let denT := d (d a (S - p)) (d (S - gtA) (S - gtA))
       let jH := divU (B + Int.fdiv (u T (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y) denH
       let jD := if t ≥ x0 then divU (B + U2 + 2 * U1 + 2 * u t Y) denT else 0
       let j0 := max jH jD
       let denJ1 := d T0 (S - p)
       let j1 := if T0 > 0 && denJ1 > 0 then min j0 (divU c denJ1) else j0
       let j := if T0 > 0 && hasM && hasV then
                  min j1 (u (S + gg) (B + m) + 2 * u g (v + Y))
                else j1
       let nom := nomFn row l r y Y e E qI Q1I rtCI
       ghA < S ∧ gtA < S ∧ 0 < denBeta ∧ 0 < denH ∧ 0 < denT ∧
       ((row.isRow0 = true ∧ u E (max 0 nom) + u Y Q1I + 500000000000 < 666666666666) ∨
        (0 < qI ∧ 0 ≤ w.zi ∧ w.zi ≤ 100 ∧ 0 < E ∧
         (row.isRow0 = true → cRtI * cRtI ≤ divD (2 * S) (3 * E) * S) ∧
         (let A1 := row.a1 * 1000000000
          let curve := if row.isRow0 then cRtI else A1 + divD (row.curve * 1000000000) E
          let A0 := max (row.a0 * 1000000000) curve
          let z := w.zi * 10000000000
          let arg := S - u z (S - d r r)
          let denL := d qI (S + dzI)
          let L := divU (u z r) denL
          let lhs := nom + 2 * u L (Y + L)
          let rhsLin := A1 + d (A0 - A1) z
          let rhs := d rhsLin rhsLin
          dzI * dzI ≤ max 0 arg * S ∧ 0 < denL ∧ 0 ≤ rhsLin ∧ lhs < rhs))))) := by
  unfold leafOK at hok
  intro B qI Q1I rtCI cRtI dzI
  change (let wBasic := decide (qI * qI ≤ e * S) && decide (E * S ≤ Q1I * Q1I)
    if (!wBasic) = true then false else _) = true at hok
  have hwBasic : (decide (qI * qI ≤ e * S) && decide (E * S ≤ Q1I * Q1I)) = true := by
    by_contra hb
    have hnb : (! (decide (qI * qI ≤ e * S) && decide (E * S ≤ Q1I * Q1I))) = true := by
      cases h : (decide (qI * qI ≤ e * S) && decide (E * S ≤ Q1I * Q1I))
      · rfl
      · exact False.elim (hb h)
    rw [if_pos hnb] at hok; exact Bool.false_ne_true hok
  have hqI : qI * qI ≤ e * S := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hwBasic).1
  have hQ1I : E * S ≤ Q1I * Q1I := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hwBasic).2
  rw [if_neg (by rw [hwBasic]; decide)] at hok
  have hES : E < S := by
    by_contra hge
    rw [if_pos (not_lt.mp hge)] at hok; exact Bool.false_ne_true hok
  rw [if_neg (not_le.mpr hES)] at hok
  intro x0 x oneMR2 oneML2 T0 T g gg p a c t
  change (if (decide (a ≤ 0) || decide (p ≥ S)) = true then false else _) = true at hok
  have hap : 0 < a ∧ p < S := by
    by_contra hbad
    have htr : (decide (a ≤ 0) || decide (p ≥ S)) = true := by
      by_cases ha : a ≤ 0
      · simp [ha]
      · have hp : p ≥ S := by omega
        simp [hp]
    rw [if_pos htr] at hok; exact Bool.false_ne_true hok
  rw [if_neg (by simp [not_le.mpr hap.1, not_le.mpr hap.2])] at hok
  change (if (!decide (c * S ≤ rtCI * rtCI)) = true then false else _) = true at hok
  have hrtC : c * S ≤ rtCI * rtCI := by
    by_contra hbad
    rw [if_pos (by simp [hbad])] at hok; exact Bool.false_ne_true hok
  rw [if_neg (by simp [hrtC])] at hok
  refine ⟨hqI, hQ1I, hES, hap.1, hap.2, hrtC, ?_⟩
  let t0 := rtCI - x0
  change (if (w.mode == 0) = true then decide (t0 < 0) else _) = true at hok
  by_cases hm0 : (w.mode == 0) = true
  · rw [if_pos hm0] at hok
    have ht0 : t0 < 0 := of_decide_eq_true hok
    left
    dsimp only [t, tHiFn, t0]
    split_ifs
    · exact lt_of_le_of_lt (min_le_left _ _) ht0
    · exact ht0
  rw [if_neg hm0] at hok
  change (if t < 0 then true else _) = true at hok
  by_cases htneg : t < 0
  · exact Or.inl htneg
  right
  rw [if_neg htneg] at hok
  intro h ghA gtA
  change (if (decide (ghA ≥ S) || decide (gtA ≥ S)) = true then false else _) = true at hok
  have hgh : ghA < S ∧ gtA < S := by
    by_contra hbad
    have htr : (decide (ghA ≥ S) || decide (gtA ≥ S)) = true := by
      by_cases h1 : ghA ≥ S
      · simp [h1]
      · have h2 : gtA ≥ S := by omega
        simp [h2]
    rw [if_pos htr] at hok; exact Bool.false_ne_true hok
  rw [if_neg (by simp [not_le.mpr hgh.1, not_le.mpr hgh.2])] at hok
  intro t1 U1_0 U2_0 denBeta
  change (if denBeta ≤ 0 then false else _) = true at hok
  have hdenB : 0 < denBeta := by
    by_contra hbad
    rw [if_pos (not_lt.mp hbad)] at hok; exact Bool.false_ne_true hok
  rw [if_neg (not_le.mpr hdenB)] at hok
  intro beta0 hasM m U2 beta qMR hasV v U1 U3_0 U3_1 l2 U3 H denH denT
  change (if (decide (denH ≤ 0) || decide (denT ≤ 0)) = true then false else _) = true at hok
  have hdenHT : 0 < denH ∧ 0 < denT := by
    by_contra hbad
    have htr : (decide (denH ≤ 0) || decide (denT ≤ 0)) = true := by
      by_cases h1 : denH ≤ 0
      · simp [h1]
      · have h2 : denT ≤ 0 := by omega
        simp [h2]
    rw [if_pos htr] at hok; exact Bool.false_ne_true hok
  rw [if_neg (by simp [not_le.mpr hdenHT.1, not_le.mpr hdenHT.2])] at hok
  intro jH jD j0 denJ1 j1 j nom
  refine ⟨hgh.1, hgh.2, hdenB, hdenHT.1, hdenHT.2, ?_⟩
  change (if (w.mode == 1) = true then
      row.isRow0 && decide (u E (max 0 nom) + u Y Q1I + 500000000000 < 666666666666)
    else if (w.mode == 2) = true then _ else false) = true at hok
  by_cases hm1 : (w.mode == 1) = true
  · rw [if_pos hm1] at hok
    left
    have hpair := Bool.and_eq_true _ _ |>.mp hok
    exact ⟨hpair.1, of_decide_eq_true hpair.2⟩
  rw [if_neg hm1] at hok
  by_cases hm2 : (w.mode == 2) = true
  · rw [if_pos hm2] at hok
    right
    change (if (decide (qI ≤ 0) || decide (w.zi < 0) || decide (w.zi > 100)) = true then false else _) = true at hok
    have hqzi : 0 < qI ∧ 0 ≤ w.zi ∧ w.zi ≤ 100 := by
      by_contra hbad
      have htr : (decide (qI ≤ 0) || decide (w.zi < 0) || decide (w.zi > 100)) = true := by
        by_cases h1 : qI ≤ 0
        · simp [h1]
        · by_cases h2 : w.zi < 0
          · simp [h2]
          · have h3 : w.zi > 100 := by omega
            simp [h3]
      rw [if_pos htr] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by simp [not_le.mpr hqzi.1, not_lt.mpr hqzi.2.1, not_lt.mpr hqzi.2.2])] at hok
    change (let A1 := row.a1 * 1000000000
      let curveOK :=
        if row.isRow0 = true then decide (E > 0) && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S)
        else decide (E > 0)
      if (!curveOK) = true then false else _) = true at hok
    have hcurve : 0 < E ∧ (row.isRow0 = true → cRtI * cRtI ≤ divD (2 * S) (3 * E) * S) := by
      by_cases hr0 : row.isRow0 = true
      · simp only [hr0, ↓reduceIte] at hok
        have hokc : (decide (E > 0) && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S)) = true := by
          by_contra hbad
          have hnb : (!(decide (E > 0) && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S))) = true := by
            cases hc : (decide (E > 0) && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S))
            · rfl
            · exact False.elim (hbad hc)
          rw [if_pos hnb] at hok; exact Bool.false_ne_true hok
        have hp := Bool.and_eq_true _ _ |>.mp hokc
        exact ⟨of_decide_eq_true hp.1, fun _ => of_decide_eq_true hp.2⟩
      · simp only [hr0, ↓reduceIte] at hok
        have hEpos : 0 < E := by
          by_contra hbad
          rw [if_pos (by simp [not_lt.mpr (not_lt.mp hbad)])] at hok
          exact Bool.false_ne_true hok
        exact ⟨hEpos, fun h => False.elim (hr0 h)⟩
    have hcurve_true : (if row.isRow0 = true then
        decide (E > 0) && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S)
        else decide (E > 0)) = true := by
      by_cases hr0 : row.isRow0 = true
      · simp [hr0, hcurve.1, hcurve.2 hr0]
      · simp [hr0, hcurve.1]
    rw [if_neg (by rw [hcurve_true]; decide)] at hok
    refine ⟨hqzi.1, hqzi.2.1, hqzi.2.2, hcurve.1, hcurve.2, ?_⟩
    intro A1 curve A0 z arg denL
    change (let dzOK := decide (dzI * dzI ≤ max 0 arg * S)
      if ((!dzOK) || decide (denL ≤ 0)) = true then false else _) = true at hok
    have hdz : dzI * dzI ≤ max 0 arg * S ∧ 0 < denL := by
      by_contra hbad
      have htr : ((!decide (dzI * dzI ≤ max 0 arg * S)) || decide (denL ≤ 0)) = true := by
        by_cases h1 : dzI * dzI ≤ max 0 arg * S
        · have h2 : denL ≤ 0 := by omega
          simp [h2]
        · simp [h1]
      rw [if_pos htr] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by simp [hdz.1, not_le.mpr hdz.2])] at hok
    intro L lhs rhsLin rhs
    change (decide (rhsLin ≥ 0) && decide (lhs < rhs)) = true at hok
    have hfin := Bool.and_eq_true _ _ |>.mp hok
    exact ⟨hdz.1, hdz.2, of_decide_eq_true hfin.1, of_decide_eq_true hfin.2⟩
  · rw [if_neg hm2] at hok; exact False.elim (Bool.false_ne_true hok)

/-! ### 4. Main leaf soundness proof -/

private theorem tiltModes_sound {row : TiltRow} (hrow_c : 0 ≤ row.curve)
    {r Y E qI Q1I cRtI dzI zi nom : Int}
    (hr0 : 0 ≤ r) (hY0 : 0 ≤ Y) (hqI_nn : 0 ≤ qI) (hQ1I_nn : 0 ≤ Q1I)
    (hcRtI_nn : 0 ≤ cRtI) (hdzI_nn : 0 ≤ dzI)
    (hH : TiltHyp row)
    (hw_hi : hH.w ≤ (r : ℝ) / SR) (hz_hi : hH.z ≤ (Y : ℝ) / SR) (he_hi : hH.ε ≤ (E : ℝ) / SR)
    (hqI_le_sqrt : (qI : ℝ) / SR ≤ Real.sqrt hH.ε)
    (hsqrt_le_Q1 : Real.sqrt hH.ε ≤ (Q1I : ℝ) / SR)
    (hP_le_nom : hH.z ^ 2 + 2 * hH.z * hH.J_star + (tiltSStar hH) ^ 2 - 1 / 8 ≤ (nom : ℝ) / SR)
    (hmodes :
      (row.isRow0 = true ∧ u E (max 0 nom) + u Y Q1I + 500000000000 < 666666666666) ∨
      (0 < qI ∧ 0 ≤ zi ∧ zi ≤ 100 ∧ 0 < E ∧
       (row.isRow0 = true → cRtI * cRtI ≤ divD (2 * S) (3 * E) * S) ∧
       let A1 := row.a1 * 1000000000
       let curve := if row.isRow0 then cRtI else A1 + divD (row.curve * 1000000000) E
       let A0 := max (row.a0 * 1000000000) curve
       let z := zi * 10000000000
       let arg := S - u z (S - d r r)
       let denL := d qI (S + dzI)
       let L := divU (u z r) denL
       let lhs := nom + 2 * u L (Y + L)
       let rhsLin := A1 + d (A0 - A1) z
       let rhs := d rhsLin rhsLin
       dzI * dzI ≤ max 0 arg * S ∧ 0 < denL ∧ 0 ≤ rhsLin ∧ lhs < rhs)) :
    ∃ r_tilt : ℝ, 0 ≤ r_tilt ∧ r_tilt ≤ 1 ∧ tiltIneq hH r_tilt := by
  have hS := SR_pos
  have hS_pos : (0 : Int) < S := S_pos
  have hε_p : 0 < hH.ε := hH.hε_pos
  have hw_p : 0 < hH.w := hH.hw_pos
  have h1w2_pos : 0 < 1 - hH.w ^ 2 := by nlinarith only [hH.hw_pos, hH.hw_lt1]
  have hsqrt_pos : 0 < Real.sqrt hH.ε := Real.sqrt_pos.mpr hH.hε_pos
  let P_star : ℝ := hH.z ^ 2 + 2 * hH.z * hH.J_star + (tiltSStar hH) ^ 2 - 1 / 8
  rcases hmodes with ⟨hisRow0, hzero_lt⟩ | ⟨hqI_pos, hzi0, hzi100, hE_pos, hcRt_sq, hmode2⟩
  · -- Mode 1: `r_tilt = 1` works!
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    dsimp only [tiltIneq]
    have hA0_ge : Real.sqrt (2 / (3 * hH.ε)) ≤ rowA0 row hH.ε := by
      dsimp [rowA0]; rw [if_pos hisRow0]; exact le_max_right _ _
    have hA0_sq : 2 / (3 * hH.ε) ≤ (rowA0 row hH.ε) ^ 2 := by
      have hnn : 0 ≤ 2 / (3 * hH.ε) := by positivity
      have hsq : (Real.sqrt (2 / (3 * hH.ε))) ^ 2 ≤ (rowA0 row hH.ε) ^ 2 := by
        nlinarith only [hA0_ge, Real.sqrt_nonneg (2 / (3 * hH.ε))]
      rwa [Real.sq_sqrt hnn] at hsq
    have hLr1 : tiltLr hH 1 = hH.w / (Real.sqrt hH.ε * (1 + hH.w)) := by
      have h1 := Lr_eq hH.hε_pos hH.hw_lt1 hH.hw_pos (by norm_num : (0:ℝ) ≤ 1) le_rfl
      have hγ : 1 - 1 * (hH.ε * (1 - hH.w ^ 2)) / hH.ε = hH.w ^ 2 := by
        field_simp [hH.hε_pos.ne']; ring
      have hsq : Real.sqrt (1 - 1 * (hH.ε * (1 - hH.w ^ 2)) / hH.ε) = hH.w := by
        rw [hγ, Real.sqrt_sq hH.hw_pos.le]
      dsimp [tiltLr]; rw [h1, hsq, one_mul]
    have hsqrt_Lr1 : Real.sqrt hH.ε * tiltLr hH 1 ≤ 1 / 2 := by
      rw [hLr1]
      have : Real.sqrt hH.ε * (hH.w / (Real.sqrt hH.ε * (1 + hH.w))) = hH.w / (1 + hH.w) := by
        field_simp [hsqrt_pos.ne']
      rw [this, div_le_iff₀ (by linarith only [hH.hw_pos])]
      linarith only [hH.hw_lt1]
    have hLr1_nn : 0 ≤ tiltLr hH 1 := by
      rw [hLr1]; positivity
    have hε_L : hH.ε * (2 * tiltLr hH 1 * (hH.z + tiltLr hH 1)) ≤ hH.z * Real.sqrt hH.ε + 1 / 2 := by
      have hid : hH.ε * (2 * tiltLr hH 1 * (hH.z + tiltLr hH 1)) =
          2 * (Real.sqrt hH.ε * tiltLr hH 1) * (hH.z * Real.sqrt hH.ε + Real.sqrt hH.ε * tiltLr hH 1) := by
        have hε_sq : Real.sqrt hH.ε * Real.sqrt hH.ε = hH.ε := Real.mul_self_sqrt hH.hε_pos.le
        calc hH.ε * (2 * tiltLr hH 1 * (hH.z + tiltLr hH 1))
            = (Real.sqrt hH.ε * Real.sqrt hH.ε) * (2 * tiltLr hH 1 * (hH.z + tiltLr hH 1)) := by rw [hε_sq]
          _ = 2 * (Real.sqrt hH.ε * tiltLr hH 1) * (hH.z * Real.sqrt hH.ε + Real.sqrt hH.ε * tiltLr hH 1) := by ring
      rw [hid]
      have h1 : 0 ≤ Real.sqrt hH.ε * tiltLr hH 1 := mul_nonneg hsqrt_pos.le hLr1_nn
      have h2 : 0 ≤ hH.z * Real.sqrt hH.ε := mul_nonneg hH.hz_nn hsqrt_pos.le
      nlinarith only [hsqrt_Lr1, h1, h2]
    have hεP : hH.ε * P_star ≤ ((u E (max 0 nom) : Int) : ℝ) / SR := by
      have hPmax : P_star ≤ ((max 0 nom : Int) : ℝ) / SR := by
        have h1 : (nom : ℝ) / SR ≤ ((max 0 nom : Int) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0:Int) nom) hS.le
        exact hP_le_nom.trans h1
      have hmax_nn : 0 ≤ ((max 0 nom : Int) : ℝ) / SR :=
        div_nonneg (by exact_mod_cast le_max_left (0:Int) nom) hS.le
      have h1 : hH.ε * P_star ≤ ((E : ℝ) / SR) * (((max 0 nom : Int) : ℝ) / SR) :=
        (mul_le_mul_of_nonneg_left hPmax hH.hε_pos.le).trans
          (mul_le_mul_of_nonneg_right he_hi hmax_nn)
      exact h1.trans (le_u E (max 0 nom))
    have hzsq : hH.z * Real.sqrt hH.ε ≤ ((u Y Q1I : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hz_hi hsqrt_pos.le).trans
        (mul_le_mul_of_nonneg_left hsqrt_le_Q1 (div_nonneg (by exact_mod_cast hY0) hS.le))).trans
        (le_u Y Q1I)
    have hlt_r : ((u E (max 0 nom) : Int) : ℝ) / SR + ((u Y Q1I : Int) : ℝ) / SR + 1 / 2 < 2 / 3 := by
      have h1 : ((u E (max 0 nom) + u Y Q1I + 500000000000 : Int) : ℝ) < (666666666666 : ℝ) := by
        exact_mod_cast hzero_lt
      have h2 : ((u E (max 0 nom) + u Y Q1I + 500000000000 : Int) : ℝ) / SR < (666666666666 : ℝ) / SR :=
        div_lt_div_of_pos_right h1 hS
      have h3 : (666666666666 : ℝ) / SR < 2 / 3 := by norm_num [SR, S]
      have h4 : ((u E (max 0 nom) + u Y Q1I + 500000000000 : Int) : ℝ) / SR =
          ((u E (max 0 nom) : Int) : ℝ) / SR + ((u Y Q1I : Int) : ℝ) / SR + 1 / 2 := by
        dsimp [SR, S]; push_cast; ring
      linarith
    have hε_total : hH.ε * (P_star + 2 * tiltLr hH 1 * (hH.z + tiltLr hH 1)) < hH.ε * (rowA0 row hH.ε) ^ 2 := by
      have h23 : (2 : ℝ) / 3 ≤ hH.ε * (rowA0 row hH.ε) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hA0_sq hH.hε_pos.le
        have hsimp : hH.ε * (2 / (3 * hH.ε)) = 2 / 3 := by field_simp [hH.hε_pos.ne']
        linarith
      linarith [hεP, hε_L, hzsq, hlt_r, h23]
    have hfin : P_star + 2 * tiltLr hH 1 * (hH.z + tiltLr hH 1) < (rowA0 row hH.ε) ^ 2 :=
      lt_of_mul_lt_mul_left hε_total hH.hε_pos.le
    have hrhs_eq : rowA1 row + (rowA0 row hH.ε - rowA1 row) * 1 = rowA0 row hH.ε := by ring
    rw [hrhs_eq]
    simpa [P_star] using hfin
  · -- Mode 2: `r_tilt = zi / 100` works!
    let A1_i : Int := row.a1 * 1000000000
    let curve_i : Int := if row.isRow0 then cRtI else A1_i + divD (row.curve * 1000000000) E
    let A0_i : Int := max (row.a0 * 1000000000) curve_i
    let z_i : Int := zi * 10000000000
    let arg : Int := S - u z_i (S - d r r)
    let denL : Int := d qI (S + dzI)
    let L_i : Int := divU (u z_i r) denL
    let lhs_i : Int := nom + 2 * u L_i (Y + L_i)
    let rhsLin_i : Int := A1_i + d (A0_i - A1_i) z_i
    let rhs_i : Int := d rhsLin_i rhsLin_i
    obtain ⟨hdz_sq, hdenL_pos, hrhsLin_nn, hlhs_lt_rhs⟩ := hmode2
    let r_tilt : ℝ := (z_i : ℝ) / SR
    have hr_tilt_0 : 0 ≤ r_tilt := by
      dsimp [r_tilt, z_i]; positivity
    have hr_tilt_1 : r_tilt ≤ 1 := by
      dsimp [r_tilt, z_i, SR, S]
      have : (zi : ℝ) ≤ 100 := by exact_mod_cast hzi100
      push_cast; linarith
    refine ⟨r_tilt, hr_tilt_0, hr_tilt_1, ?_⟩
    dsimp only [tiltIneq]
    have hLr_le : tiltLr hH r_tilt ≤ (L_i : ℝ) / SR := by
      have h1 := Lr_eq hH.hε_pos hH.hw_lt1 hH.hw_pos hr_tilt_0 hr_tilt_1
      have hmono := tilt_Lr_mono hr_tilt_0 hr_tilt_1 hH.hw_pos.le hw_hi
      have hLr_step1 : tiltLr hH r_tilt ≤
          r_tilt * ((r : ℝ) / SR) / (Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2))) := by
        dsimp [tiltLr]; rw [h1]
        have h2 : r_tilt * hH.w / (Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt * (hH.ε * (1 - hH.w ^ 2)) / hH.ε))) =
            (r_tilt * hH.w / (1 + Real.sqrt (1 - r_tilt + r_tilt * hH.w ^ 2))) / Real.sqrt hH.ε := by
          have hγ : 1 - r_tilt * (hH.ε * (1 - hH.w ^ 2)) / hH.ε = 1 - r_tilt + r_tilt * hH.w ^ 2 := by
            field_simp [hH.hε_pos.ne']; ring
          rw [hγ, div_div, mul_comm (1 + _)]
        have h3 : r_tilt * ((r : ℝ) / SR) / (Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2))) =
            (r_tilt * ((r : ℝ) / SR) / (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2))) / Real.sqrt hH.ε := by
          rw [div_div, mul_comm (1 + _)]
        rw [h2, h3]
        exact div_le_div_of_nonneg_right hmono hsqrt_pos.le
      have hdz_le : (dzI : ℝ) / SR ≤ Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2) := by
        have harg_le : (arg : ℝ) / SR ≤ 1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2 := by
          have hdrr : ((d r r : Int) : ℝ) / SR ≤ ((r : ℝ) / SR) ^ 2 := by
            rw [sq]; exact d_le r r
          have h1mr : 1 - ((r : ℝ) / SR) ^ 2 ≤ ((S - d r r : Int) : ℝ) / SR := by
            have : ((S - d r r : Int) : ℝ) / SR = 1 - ((d r r : Int) : ℝ) / SR := by
              push_cast; field_simp [hS.ne']
            linarith
          have huz : r_tilt * (1 - ((r : ℝ) / SR) ^ 2) ≤ ((u z_i (S - d r r) : Int) : ℝ) / SR :=
            (mul_le_mul_of_nonneg_left h1mr hr_tilt_0).trans (le_u z_i (S - d r r))
          have hargeq : (arg : ℝ) / SR = 1 - ((u z_i (S - d r r) : Int) : ℝ) / SR := by
            dsimp [arg]; push_cast; field_simp [hS.ne']
          linarith
        have harg_nn : 0 ≤ 1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2 := by
          nlinarith only [hr_tilt_0, hr_tilt_1, sq_nonneg ((r : ℝ) / SR)]
        have hmax_le : ((max 0 arg : Int) : ℝ) / SR ≤ 1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2 := by
          by_cases h0 : 0 ≤ arg
          · rw [max_eq_right h0]; exact harg_le
          · rw [max_eq_left (le_of_not_ge h0)]; simpa using harg_nn
        rw [Real.le_sqrt (div_nonneg (by exact_mod_cast hdzI_nn) hS.le) harg_nn]
        have h1' : (dzI : ℝ) * (dzI : ℝ) ≤ ((max 0 arg : Int) : ℝ) * SR := by exact_mod_cast hdz_sq
        have h2' : ((dzI : ℝ) / SR) ^ 2 ≤ ((max 0 arg : Int) : ℝ) / SR := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]; nlinarith only [h1', hS]
        exact h2'.trans hmax_le
      have hden_le : (denL : ℝ) / SR ≤ Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2)) := by
        have h1dz : ((S + dzI : Int) : ℝ) / SR ≤ 1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2) := by
          have : ((S + dzI : Int) : ℝ) / SR = 1 + (dzI : ℝ) / SR := by push_cast; field_simp [hS.ne']
          linarith
        exact (d_le qI (S + dzI)).trans
          ((mul_le_mul_of_nonneg_right hqI_le_sqrt (div_nonneg (by exact_mod_cast (show (0:Int) ≤ S + dzI by omega)) hS.le)).trans
            (mul_le_mul_of_nonneg_left h1dz hsqrt_pos.le))
      have hnum_le : r_tilt * ((r : ℝ) / SR) ≤ ((u z_i r : Int) : ℝ) / SR := le_u z_i r
      have hdiv : r_tilt * ((r : ℝ) / SR) /
          (Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2))) ≤
          (((u z_i r : Int) : ℝ) / SR) / ((denL : ℝ) / SR) := by
        have hd_tpos : 0 < Real.sqrt hH.ε * (1 + Real.sqrt (1 - r_tilt + r_tilt * ((r : ℝ) / SR) ^ 2)) := by positivity
        rw [div_le_div_iff₀ hd_tpos (div_pos (by exact_mod_cast hdenL_pos) hS)]
        exact (mul_le_mul_of_nonneg_left hden_le (mul_nonneg hr_tilt_0 (div_nonneg (by exact_mod_cast hr0) hS.le))).trans
          (mul_le_mul_of_nonneg_right hnum_le hd_tpos.le)
      exact (hLr_step1.trans hdiv).trans (le_divU _ hdenL_pos)
    have hLr_nn : 0 ≤ tiltLr hH r_tilt := by
      have h1 := Lr_eq hH.hε_pos hH.hw_lt1 hH.hw_pos hr_tilt_0 hr_tilt_1
      dsimp [tiltLr]; rw [h1]; positivity
    have hL_i_nn : 0 ≤ (L_i : ℝ) / SR := le_trans hLr_nn hLr_le
    have h2L : 2 * tiltLr hH r_tilt * (hH.z + tiltLr hH r_tilt) ≤ 2 * (((u L_i (Y + L_i) : Int) : ℝ) / SR) := by
      have hzL : hH.z + tiltLr hH r_tilt ≤ ((Y + L_i : Int) : ℝ) / SR := by
        have : ((Y + L_i : Int) : ℝ) / SR = (Y : ℝ) / SR + (L_i : ℝ) / SR := by push_cast; ring
        linarith [hz_hi, hLr_le]
      have hprod : tiltLr hH r_tilt * (hH.z + tiltLr hH r_tilt) ≤ ((u L_i (Y + L_i) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hLr_le (add_nonneg hH.hz_nn hLr_nn)).trans
          (mul_le_mul_of_nonneg_left hzL hL_i_nn)).trans (le_u L_i (Y + L_i))
      linarith
    have hlhs_le : P_star + 2 * tiltLr hH r_tilt * (hH.z + tiltLr hH r_tilt) ≤ (lhs_i : ℝ) / SR := by
      have : (lhs_i : ℝ) / SR = (nom : ℝ) / SR + 2 * (((u L_i (Y + L_i) : Int) : ℝ) / SR) := by
        dsimp [lhs_i]; push_cast; ring
      dsimp only [P_star]; linarith [hP_le_nom, h2L]
    have hA1_eq : (A1_i : ℝ) / SR = rowA1 row := by
      dsimp [A1_i, rowA1, SR, S]; push_cast; ring
    have hA0_le : (A0_i : ℝ) / SR ≤ rowA0 row hH.ε := by
      have hcurve_le : (curve_i : ℝ) / SR ≤
          (if row.isRow0 then Real.sqrt (2 / (3 * hH.ε))
           else (row.a1 : ℝ) / 1000 + ((row.curve : ℝ) / 1000) / hH.ε) := by
        by_cases hr0 : row.isRow0 = true
        · simp only [curve_i, hr0, ↓reduceIte]
          have hsq := hcRt_sq hr0
          have h3E_pos : (0 : Int) < 3 * E := by omega
          have hdiv_le : ((divD (2 * S) (3 * E) : Int) : ℝ) / SR ≤ 2 / (3 * hH.ε) := by
            have h1 := divD_le (2 * S) h3E_pos
            have h2 : (((2 * S : Int) : ℝ) / SR) / (((3 * E : Int) : ℝ) / SR) = 2 / (3 * ((E : ℝ) / SR)) := by
              push_cast; field_simp [hS.ne', (show (E : ℝ) ≠ 0 by exact_mod_cast hE_pos.ne')]
            have h3 : 2 / (3 * ((E : ℝ) / SR)) ≤ 2 / (3 * hH.ε) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [he_hi])
            linarith
          rw [Real.le_sqrt (div_nonneg (by exact_mod_cast hcRtI_nn) hS.le) (by positivity)]
          have h1' : (cRtI : ℝ) * (cRtI : ℝ) ≤ ((divD (2 * S) (3 * E) : Int) : ℝ) * SR := by exact_mod_cast hsq
          have h2' : ((cRtI : ℝ) / SR) ^ 2 ≤ ((divD (2 * S) (3 * E) : Int) : ℝ) / SR := by
            rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]; nlinarith only [h1', hS]
          exact h2'.trans hdiv_le
        · simp only [curve_i, hr0, Bool.false_eq_true, ↓reduceIte]
          have h1 := divD_le (row.curve * 1000000000) hE_pos
          have h2 : (((row.curve * 1000000000 : Int) : ℝ) / SR) / ((E : ℝ) / SR) =
              ((row.curve : ℝ) / 1000) / ((E : ℝ) / SR) := by
            dsimp [SR, S]; push_cast; ring
          have h3 : ((row.curve : ℝ) / 1000) / ((E : ℝ) / SR) ≤ ((row.curve : ℝ) / 1000) / hH.ε :=
            div_le_div_of_nonneg_left (by positivity) hH.hε_pos he_hi
          have h4 : ((A1_i + divD (row.curve * 1000000000) E : Int) : ℝ) / SR =
              (row.a1 : ℝ) / 1000 + ((divD (row.curve * 1000000000) E : Int) : ℝ) / SR := by
            dsimp [A1_i, SR, S]; push_cast; ring
          linarith
      have ha0_eq : ((row.a0 * 1000000000 : Int) : ℝ) / SR = (row.a0 : ℝ) / 1000 := by
        dsimp [SR, S]; push_cast; ring
      dsimp [A0_i, rowA0]
      by_cases hmax : row.a0 * 1000000000 ≤ curve_i
      · rw [max_eq_right hmax]; exact hcurve_le.trans (le_max_right _ _)
      · rw [max_eq_left (le_of_not_ge hmax), ha0_eq]; exact le_max_left _ _
    have hrhsLin_le : (rhsLin_i : ℝ) / SR ≤ rowA1 row + (rowA0 row hH.ε - rowA1 row) * r_tilt := by
      have hd_step : ((d (A0_i - A1_i) z_i : Int) : ℝ) / SR ≤ ((A0_i : ℝ) / SR - (A1_i : ℝ) / SR) * r_tilt := by
        have h1 := d_le (A0_i - A1_i) z_i
        have h2 : (((A0_i - A1_i : Int) : ℝ) / SR) = (A0_i : ℝ) / SR - (A1_i : ℝ) / SR := by
          push_cast; ring
        rwa [h2] at h1
      have hmul : ((A0_i : ℝ) / SR - (A1_i : ℝ) / SR) * r_tilt ≤ (rowA0 row hH.ε - rowA1 row) * r_tilt :=
        mul_le_mul_of_nonneg_right (by linarith [hA0_le, hA1_eq]) hr_tilt_0
      have hsum : (rhsLin_i : ℝ) / SR = (A1_i : ℝ) / SR + ((d (A0_i - A1_i) z_i : Int) : ℝ) / SR := by
        dsimp [rhsLin_i]; push_cast; ring
      linarith
    have hrhs_le : (rhs_i : ℝ) / SR ≤ (rowA1 row + (rowA0 row hH.ε - rowA1 row) * r_tilt) ^ 2 := by
      have hnn : 0 ≤ (rhsLin_i : ℝ) / SR := div_nonneg (by exact_mod_cast hrhsLin_nn) hS.le
      exact (d_le rhsLin_i rhsLin_i).trans (by nlinarith only [hrhsLin_le, hnn])
    have hlt_r : (lhs_i : ℝ) / SR < (rhs_i : ℝ) / SR :=
      div_lt_div_of_pos_right (by exact_mod_cast hlhs_lt_rhs) hS
    have hfin := lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hlt_r hrhs_le)
    simpa [P_star] using hfin

set_option maxHeartbeats 1200000 in
theorem leafOK_sound {row : TiltRow} (hrow_g : 0 ≤ row.gMax) (hrow_c : 0 ≤ row.curve)
    {l r y Y e E : Int} {w : LeafWit}
    (hl0 : 0 ≤ l) (hrS : r ≤ S) (hy0 : 0 ≤ y) (hYS : Y ≤ S) (he0 : 0 ≤ e)
    (hH : TiltHyp row)
    (hw_lo : (l : ℝ) / SR ≤ hH.w) (hw_hi : hH.w ≤ (r : ℝ) / SR)
    (hz_lo : (y : ℝ) / SR ≤ hH.z) (hz_hi : hH.z ≤ (Y : ℝ) / SR)
    (he_lo : (e : ℝ) / SR ≤ hH.ε) (he_hi : hH.ε ≤ (E : ℝ) / SR)
    (hok : leafOK row l r y Y e E w = true) :
    ∃ r_tilt : ℝ, 0 ≤ r_tilt ∧ r_tilt ≤ 1 ∧ tiltIneq hH r_tilt := by
  have hS := SR_pos
  have hex := leafOK_extract hok
  clear hok
  let B : Int := S - y
  let qI : Int := w.q
  let Q1I : Int := w.Q1
  let rtCI : Int := w.rtC
  let cRtI : Int := w.cRt
  let dzI : Int := w.dz
  let x0 : Int := d qI l
  let x_hi : Int := u Q1I r
  let oneMR2 : Int := S - u r r
  let oneML2 : Int := S - d l l
  let T0 : Int := d e oneMR2
  let T_hi : Int := u E oneML2
  let g0 : Int := row.gMax * 1000000000
  let R : Int := RFn l y Q1I
  let stepG (gv : Int) : Int := stepGFn l E R gv
  let g_hi : Int := gHiFn row l y E Q1I
  let gg : Int := u g_hi g_hi
  let p_hi : Int := pHiFn g_hi
  let a_lo : Int := aLoFn g_hi E
  let c_hi : Int := cHiFn y r E g_hi
  let t0 : Int := rtCI - x0
  let t_hi : Int := tHiFn l y qI Q1I rtCI
  obtain ⟨hqI_sq, hQ1I_sq, hE_lt_S, ha_lo_pos', hp_lt_S', hrtC_sq, hrest⟩ := hex
  have ha_lo_pos : 0 < a_lo := ha_lo_pos'
  have hp_lt_S : p_hi < S := hp_lt_S'
  have hε_p := hH.hε_pos
  have hw_p := hH.hw_pos
  have hz_0 := hH.hz_nn
  have hg_0 := hH.hg_nn
  have hd_0 := hH.hd_nn
  have hc_0 := hH.hc_nn
  -- Basic integer order facts from real box bounds
  have hlr : l ≤ r := by
    have : (l : ℝ) / SR ≤ (r : ℝ) / SR := le_trans hw_lo hw_hi
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
  have hyY : y ≤ Y := by
    have : (y : ℝ) / SR ≤ (Y : ℝ) / SR := le_trans hz_lo hz_hi
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
  have heE : e ≤ E := by
    have : (e : ℝ) / SR ≤ (E : ℝ) / SR := le_trans he_lo he_hi
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
  have hr0 : 0 ≤ r := le_trans hl0 hlr
  have hY0 : 0 ≤ Y := le_trans hy0 hyY
  have hE0 : 0 ≤ E := le_trans he0 heE
  have hyS : y ≤ S := le_trans hyY hYS
  have hlS : l ≤ S := le_trans hlr hrS
  have hB_nn : 0 ≤ B := by dsimp [B]; omega
  have hqI_nn : (0 : Int) ≤ qI := Int.natCast_nonneg w.q
  have hQ1I_nn : (0 : Int) ≤ Q1I := Int.natCast_nonneg w.Q1
  have hrtCI_nn : (0 : Int) ≤ rtCI := Int.natCast_nonneg w.rtC
  have hcRtI_nn : (0 : Int) ≤ cRtI := Int.natCast_nonneg w.cRt
  have hdzI_nn : (0 : Int) ≤ dzI := Int.natCast_nonneg w.dz
  -- Real abbreviations
  let x_t : ℝ := hH.w * Real.sqrt hH.ε
  let T_t : ℝ := hH.ε * (1 - hH.w ^ 2)
  let B_t : ℝ := 1 - hH.z
  let u_t : ℝ := x_t / T_t
  let m_t : ℝ := x_t ^ 2 / T_t
  let q_t : ℝ := hH.g ^ 2 / (1 + hH.g ^ 2)
  let p_t : ℝ := 1 / (1 + hH.g ^ 2)
  have h1w2_pos : 0 < 1 - hH.w ^ 2 := by nlinarith [hH.hw_pos, hH.hw_lt1]
  have hT_pos : 0 < T_t := mul_pos hH.hε_pos h1w2_pos
  have hsqrt_pos : 0 < Real.sqrt hH.ε := Real.sqrt_pos.mpr hH.hε_pos
  have hx_pos : 0 < x_t := mul_pos hH.hw_pos hsqrt_pos
  have hB_t_nn : 0 ≤ B_t := by dsimp [B_t]; linarith [hH.hz_le1]
  have hu_pos : 0 < u_t := div_pos hx_pos hT_pos
  have hm_pos : 0 < m_t := div_pos (sq_pos_of_pos hx_pos) hT_pos
  have h1g2_pos : 0 < 1 + hH.g ^ 2 := by positivity
  have hq_nn : 0 ≤ q_t := by positivity
  have hp_pos : 0 < p_t := by positivity
  have hpq1 : p_t + q_t = 1 := by dsimp [p_t, q_t]; field_simp [h1g2_pos.ne']
  have hm_eq : m_t = hH.w ^ 2 / (1 - hH.w ^ 2) := by
    dsimp [m_t, x_t, T_t]
    rw [mul_pow, Real.sq_sqrt hH.hε_pos.le]
    field_simp [hH.hε_pos.ne', h1w2_pos.ne']
  have hu_eq : u_t = hH.w / (Real.sqrt hH.ε * (1 - hH.w ^ 2)) := by
    rw [div_eq_div_iff hT_pos.ne' (mul_pos hsqrt_pos h1w2_pos).ne']
    dsimp [x_t, T_t]
    have hε_sq : Real.sqrt hH.ε * Real.sqrt hH.ε = hH.ε := Real.mul_self_sqrt hH.hε_pos.le
    calc hH.w * Real.sqrt hH.ε * (Real.sqrt hH.ε * (1 - hH.w ^ 2))
        = hH.w * (Real.sqrt hH.ε * Real.sqrt hH.ε) * (1 - hH.w ^ 2) := by ring
      _ = hH.w * hH.ε * (1 - hH.w ^ 2) := by rw [hε_sq]
      _ = hH.w * (hH.ε * (1 - hH.w ^ 2)) := by ring
  -- Step 1: √ε, x, 1 - w^2, T, B enclosures
  have hqI_le_sqrt : (qI : ℝ) / SR ≤ Real.sqrt hH.ε := by
    rw [Real.le_sqrt (div_nonneg (by exact_mod_cast hqI_nn) hS.le) hH.hε_pos.le]
    have h1 : (qI : ℝ) * (qI : ℝ) ≤ (e : ℝ) * SR := by exact_mod_cast hqI_sq
    have h2 : ((qI : ℝ) / SR) ^ 2 ≤ (e : ℝ) / SR := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]
      nlinarith [h1, hS]
    exact h2.trans he_lo
  have hsqrt_le_Q1 : Real.sqrt hH.ε ≤ (Q1I : ℝ) / SR := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by exact_mod_cast hQ1I_nn) hS.le, ?_⟩
    have h1 : (E : ℝ) * SR ≤ (Q1I : ℝ) * (Q1I : ℝ) := by exact_mod_cast hQ1I_sq
    have h2 : (E : ℝ) / SR ≤ ((Q1I : ℝ) / SR) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
      nlinarith [h1, hS]
    exact he_hi.trans h2
  have hB_ge : B_t ≤ (B : ℝ) / SR := by
    have : (B : ℝ) / SR = 1 - (y : ℝ) / SR := by dsimp [B]; push_cast; field_simp [hS.ne']
    dsimp [B_t]; linarith [hz_lo]
  have hx0_le : (x0 : ℝ) / SR ≤ x_t := by
    have h1 : ((qI : ℝ) / SR) * ((l : ℝ) / SR) ≤ Real.sqrt hH.ε * hH.w :=
      (mul_le_mul_of_nonneg_right hqI_le_sqrt (div_nonneg (by exact_mod_cast hl0) hS.le)).trans
        (mul_le_mul_of_nonneg_left hw_lo hsqrt_pos.le)
    exact (d_le qI l).trans (by dsimp [x_t]; linarith)
  have hx_le : x_t ≤ (x_hi : ℝ) / SR := by
    have h1 : hH.w * Real.sqrt hH.ε ≤ ((r : ℝ) / SR) * ((Q1I : ℝ) / SR) :=
      (mul_le_mul_of_nonneg_right hw_hi hsqrt_pos.le).trans
        (mul_le_mul_of_nonneg_left hsqrt_le_Q1 (div_nonneg (by exact_mod_cast hr0) hS.le))
    exact (by dsimp [x_t]; linarith : x_t ≤ ((Q1I : ℝ) / SR) * ((r : ℝ) / SR)).trans (le_u Q1I r)
  have honeMR2_le : (oneMR2 : ℝ) / SR ≤ 1 - hH.w ^ 2 := by
    have h1 : hH.w ^ 2 ≤ ((u r r : Int) : ℝ) / SR :=
      (by nlinarith only [hH.hw_pos, hw_hi] : hH.w ^ 2 ≤ ((r : ℝ) / SR) ^ 2).trans
        (by rw [sq]; exact le_u r r)
    have h2 : (oneMR2 : ℝ) / SR = 1 - ((u r r : Int) : ℝ) / SR := by
      dsimp [oneMR2]; push_cast; field_simp [hS.ne']
    linarith
  have honeML2_ge : 1 - hH.w ^ 2 ≤ (oneML2 : ℝ) / SR := by
    have h1 : ((d l l : Int) : ℝ) / SR ≤ hH.w ^ 2 :=
      (d_le l l).trans (by nlinarith [hw_lo, div_nonneg (by exact_mod_cast hl0 : (0:ℝ) ≤ l) hS.le])
    have h2 : (oneML2 : ℝ) / SR = 1 - ((d l l : Int) : ℝ) / SR := by
      dsimp [oneML2]; push_cast; field_simp [hS.ne']
    linarith
  have honeML2_nn : 0 ≤ oneML2 := by
    have : (0 : ℝ) ≤ (oneML2 : ℝ) / SR := le_trans h1w2_pos.le honeML2_ge
    have h1 : (0 : ℝ) ≤ (oneML2 : ℝ) := by
      have := mul_nonneg this hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
    exact_mod_cast h1
  have hT0_le : (T0 : ℝ) / SR ≤ T_t := by
    by_cases hmr : 0 ≤ oneMR2
    · have h1 : ((e : ℝ) / SR) * ((oneMR2 : ℝ) / SR) ≤ hH.ε * (1 - hH.w ^ 2) :=
        (mul_le_mul_of_nonneg_right he_lo (div_nonneg (by exact_mod_cast hmr) hS.le)).trans
          (mul_le_mul_of_nonneg_left honeMR2_le hH.hε_pos.le)
      exact (d_le e oneMR2).trans h1
    · have h1 : ((e : ℝ) / SR) * ((oneMR2 : ℝ) / SR) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by exact_mod_cast he0) hS.le)
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hmr)) hS.le)
      exact ((d_le e oneMR2).trans h1).trans hT_pos.le
  have hT_le : T_t ≤ (T_hi : ℝ) / SR := by
    have h1 : hH.ε * (1 - hH.w ^ 2) ≤ ((E : ℝ) / SR) * ((oneML2 : ℝ) / SR) :=
      (mul_le_mul_of_nonneg_right he_hi h1w2_pos.le).trans
        (mul_le_mul_of_nonneg_left honeML2_ge (div_nonneg (by exact_mod_cast hE0) hS.le))
    exact h1.trans (le_u E oneML2)
  -- Step 2: `d ≤ R / SR` (when `l > 0`) and 3-step tightening of `g ≤ g_hi / SR`
  have hd_le_R : l > 0 → hH.d ≤ (R : ℝ) / SR := by
    intro hlpos
    have h2l_pos : (0 : Int) < 2 * l := by omega
    have h1 : hH.d ≤ B_t * (Real.sqrt hH.ε * (1 - hH.w ^ 2)) / (2 * hH.w) := by
      have h2ud' := hH.h2ud
      change 2 * u_t * hH.d ≤ B_t at h2ud'
      rw [hu_eq] at h2ud'
      rw [le_div_iff₀ (by positivity)]
      have hden : 0 < Real.sqrt hH.ε * (1 - hH.w ^ 2) := mul_pos hsqrt_pos h1w2_pos
      have := mul_le_mul_of_nonneg_right h2ud' hden.le
      have hsimp : 2 * (hH.w / (Real.sqrt hH.ε * (1 - hH.w ^ 2))) * hH.d *
          (Real.sqrt hH.ε * (1 - hH.w ^ 2)) = hH.d * (2 * hH.w) := by
        field_simp [hden.ne']
      linarith
    have hQone : Real.sqrt hH.ε * (1 - hH.w ^ 2) ≤ ((u Q1I oneML2 : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hsqrt_le_Q1 h1w2_pos.le).trans
        (mul_le_mul_of_nonneg_left honeML2_ge (div_nonneg (by exact_mod_cast hQ1I_nn) hS.le))).trans
        (le_u Q1I oneML2)
    have hnum : B_t * (Real.sqrt hH.ε * (1 - hH.w ^ 2)) ≤ ((u B (u Q1I oneML2) : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hB_ge (mul_nonneg hsqrt_pos.le h1w2_pos.le)).trans
        (mul_le_mul_of_nonneg_left hQone (div_nonneg (by exact_mod_cast hB_nn) hS.le))).trans
        (le_u B (u Q1I oneML2))
    have hden_le : ((2 * l : Int) : ℝ) / SR ≤ 2 * hH.w := by
      have : ((2 * l : Int) : ℝ) / SR = 2 * ((l : ℝ) / SR) := by push_cast; ring
      linarith [hw_lo]
    have h2lr_pos : (0 : ℝ) < ((2 * l : Int) : ℝ) / SR := div_pos (by exact_mod_cast h2l_pos) hS
    have hdiv : B_t * (Real.sqrt hH.ε * (1 - hH.w ^ 2)) / (2 * hH.w) ≤
        (((u B (u Q1I oneML2) : Int) : ℝ) / SR) / (((2 * l : Int) : ℝ) / SR) := by
      rw [div_le_div_iff₀ (by positivity) h2lr_pos]
      exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hnum (by positivity))
    have hR_eq : R = divU (u B (u Q1I oneML2)) (2 * l) := by dsimp [R, RFn]; rw [if_pos hlpos]
    rw [hR_eq]
    exact (h1.trans hdiv).trans (le_divU _ h2l_pos)
  have hstepG : ∀ gv : Int, hH.g ≤ (gv : ℝ) / SR → hH.g ≤ (stepG gv : ℝ) / SR := by
    intro gv hgv
    dsimp [stepG, stepGFn]
    by_cases hlpos : l > 0
    · rw [if_pos hlpos]
      have hgv_nn : 0 ≤ (gv : ℝ) / SR := le_trans hH.hg_nn hgv
      have hgv_i : 0 ≤ gv := by
        have := mul_nonneg hgv_nn hS.le; rw [div_mul_cancel₀ _ hS.ne'] at this; exact_mod_cast this
      have h1g2_le : 1 + hH.g ^ 2 ≤ ((S + u gv gv : Int) : ℝ) / SR := by
        have hsq : hH.g ^ 2 ≤ ((u gv gv : Int) : ℝ) / SR :=
          (by nlinarith [hH.hg_nn, hgv] : hH.g ^ 2 ≤ ((gv : ℝ) / SR) ^ 2).trans
            (by rw [sq]; exact le_u gv gv)
        have : ((S + u gv gv : Int) : ℝ) / SR = 1 + ((u gv gv : Int) : ℝ) / SR := by
          push_cast; field_simp [hS.ne']
        linarith
      have hR_ge := hd_le_R hlpos
      have hR_nn : 0 ≤ (R : ℝ) / SR := le_trans hH.hd_nn hR_ge
      have hSE_pos : (0 : Int) < S - E := by omega
      have hSE_le : ((S - E : Int) : ℝ) / SR ≤ 1 - hH.ε := by
        have : ((S - E : Int) : ℝ) / SR = 1 - (E : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith [he_hi]
      have h1e_pos : 0 < 1 - hH.ε := by linarith [hH.hε_lt1]
      have hSE_rpos : (0 : ℝ) < ((S - E : Int) : ℝ) / SR := div_pos (by exact_mod_cast hSE_pos) hS
      have hg_le_quot : hH.g ≤ hH.d * (1 + hH.g ^ 2) / (1 - hH.ε) := by
        rw [le_div_iff₀ h1e_pos]
        have := (div_le_iff₀ h1g2_pos).mp hH.hd_lo
        linarith
      have hnum_le : hH.d * (1 + hH.g ^ 2) ≤ ((u R (S + u gv gv) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hR_ge h1g2_pos.le).trans
          (mul_le_mul_of_nonneg_left h1g2_le hR_nn)).trans (le_u R (S + u gv gv))
      have hq_le : hH.d * (1 + hH.g ^ 2) / (1 - hH.ε) ≤
          ((divU (u R (S + u gv gv)) (S - E) : Int) : ℝ) / SR := by
        have h1 : hH.d * (1 + hH.g ^ 2) / (1 - hH.ε) ≤
            (((u R (S + u gv gv) : Int) : ℝ) / SR) / (((S - E : Int) : ℝ) / SR) := by
          rw [div_le_div_iff₀ h1e_pos hSE_rpos]
          exact (mul_le_mul_of_nonneg_left hSE_le (by positivity)).trans
            (mul_le_mul_of_nonneg_right hnum_le h1e_pos.le)
        exact h1.trans (le_divU _ hSE_pos)
      by_cases hmin : gv ≤ divU (u R (S + u gv gv)) (S - E)
      · rw [min_eq_left hmin]; exact hgv
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hg_le_quot.trans hq_le
    · rw [if_neg hlpos]; exact hgv
  have hg0_ge : hH.g ≤ (g0 : ℝ) / SR := by
    have : (g0 : ℝ) / SR = (row.gMax : ℝ) / 1000 := by
      dsimp [g0, SR, S]; push_cast; ring
    linarith [hH.hg_max]
  have hg_le : hH.g ≤ (g_hi : ℝ) / SR := by
    change hH.g ≤ (stepG (stepG (stepG g0)) : ℝ) / SR
    exact hstepG _ (hstepG _ (hstepG _ hg0_ge))
  have hg_hi_nn : 0 ≤ g_hi := by
    have h0 : 0 ≤ (g_hi : ℝ) / SR := le_trans hH.hg_nn hg_le
    have h1 := mul_nonneg h0 hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1; exact_mod_cast h1
  -- Step 3: `gg`, `p_hi` (upper bound on `q_t`), `a_lo`, `c_hi`, `rtCI`, `t_hi`
  have hgg_ge : hH.g ^ 2 ≤ (gg : ℝ) / SR :=
    (by nlinarith [hH.hg_nn, hg_le] : hH.g ^ 2 ≤ ((g_hi : ℝ) / SR) ^ 2).trans
      (by rw [sq]; exact le_u g_hi g_hi)
  have hgg_nn : 0 ≤ gg := u_nonneg hg_hi_nn hg_hi_nn
  have hq_le_p : q_t ≤ (p_hi : ℝ) / SR := by
    dsimp only [p_hi, pHiFn]
    have h1 : q_t ≤ ((gg : ℝ) / SR) / (1 + (gg : ℝ) / SR) := by
      dsimp [q_t]
      rw [div_le_div_iff₀ h1g2_pos (by linarith [sq_nonneg hH.g, hgg_ge])]
      nlinarith [hgg_ge]
    have h2 : ((gg : ℝ) / SR) / (1 + (gg : ℝ) / SR) =
        ((gg : ℝ) / SR) / (((S + gg : Int) : ℝ) / SR) := by
      push_cast; field_simp [hS.ne']
    rw [h2] at h1
    exact h1.trans (le_divU gg (by omega))
  have hp_hi_nn : 0 ≤ p_hi := divU_nonneg hgg_nn (by omega)
  have hSp_le_p : ((S - p_hi : Int) : ℝ) / SR ≤ p_t := by
    have : ((S - p_hi : Int) : ℝ) / SR = 1 - (p_hi : ℝ) / SR := by push_cast; field_simp [hS.ne']
    linarith [hpq1, hq_le_p]
  have hq1e_le : q_t * (1 + hH.ε) ≤ ((u p_hi (S + E) : Int) : ℝ) / SR := by
    have h1e : 1 + hH.ε ≤ ((S + E : Int) : ℝ) / SR := by
      have : ((S + E : Int) : ℝ) / SR = 1 + (E : ℝ) / SR := by push_cast; field_simp [hS.ne']
      linarith [he_hi]
    have h1 : q_t * (1 + hH.ε) ≤ ((p_hi : ℝ) / SR) * (((S + E : Int) : ℝ) / SR) :=
      (mul_le_mul_of_nonneg_right hq_le_p (by linarith [hH.hε_pos])).trans
        (mul_le_mul_of_nonneg_left h1e (div_nonneg (by exact_mod_cast hp_hi_nn) hS.le))
    exact h1.trans (le_u p_hi (S + E))
  have ha_lo_le : (a_lo : ℝ) / SR ≤ hH.a := by
    have : (a_lo : ℝ) / SR = 1 - ((u p_hi (S + E) : Int) : ℝ) / SR := by
      dsimp [a_lo, aLoFn, p_hi]; push_cast; field_simp [hS.ne']
    linarith only [hH.ha_lo, hq1e_le, this]
  have ha_pos : 0 < hH.a := lt_of_lt_of_le (div_pos (by exact_mod_cast ha_lo_pos) hS) ha_lo_le
  have hc_le : hH.c ≤ (c_hi : ℝ) / SR := by
    have hdy_le : ((d y oneMR2 : Int) : ℝ) / SR ≤ hH.z * (1 - hH.w ^ 2) := by
      by_cases hmr : 0 ≤ oneMR2
      · exact (d_le y oneMR2).trans
          ((mul_le_mul_of_nonneg_right hz_lo (div_nonneg (by exact_mod_cast hmr) hS.le)).trans
            (mul_le_mul_of_nonneg_left honeMR2_le hH.hz_nn))
      · have h1 : ((y : ℝ) / SR) * ((oneMR2 : ℝ) / SR) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by exact_mod_cast hy0) hS.le)
            (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hmr)) hS.le)
        exact ((d_le y oneMR2).trans h1).trans (mul_nonneg hH.hz_nn h1w2_pos.le)
    have h1zm : 1 - hH.z * (1 - hH.w ^ 2) ≤ ((S - d y oneMR2 : Int) : ℝ) / SR := by
      have : ((S - d y oneMR2 : Int) : ℝ) / SR = 1 - ((d y oneMR2 : Int) : ℝ) / SR := by
        push_cast; field_simp [hS.ne']
      linarith
    have h1zm_nn : 0 ≤ 1 - hH.z * (1 - hH.w ^ 2) := by
      nlinarith [hH.hz_le1, hH.hz_nn, hH.hw_pos, hH.hw_lt1]
    have hEterm : hH.ε * (1 - hH.z * (1 - hH.w ^ 2)) ≤ ((u E (S - d y oneMR2) : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right he_hi h1zm_nn).trans
        (mul_le_mul_of_nonneg_left h1zm (div_nonneg (by exact_mod_cast hE0) hS.le))).trans
        (le_u E (S - d y oneMR2))
    have hcsum : (c_hi : ℝ) / SR = ((u E (S - d y oneMR2) : Int) : ℝ) / SR +
        ((u p_hi (S + E) : Int) : ℝ) / SR := by
      dsimp [c_hi, cHiFn, p_hi]; push_cast; ring
    linarith only [hH.hc_hi, hEterm, hq1e_le, hcsum]
  have hsqrtC_le : Real.sqrt hH.c ≤ (rtCI : ℝ) / SR := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by exact_mod_cast hrtCI_nn) hS.le, ?_⟩
    have h1 : (c_hi : ℝ) * SR ≤ (rtCI : ℝ) * (rtCI : ℝ) := by exact_mod_cast hrtC_sq
    have h2 : (c_hi : ℝ) / SR ≤ ((rtCI : ℝ) / SR) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
      nlinarith [h1, hS]
    exact hc_le.trans h2
  have hd_le_t0 : hH.d ≤ (t0 : ℝ) / SR := by
    have : (t0 : ℝ) / SR = (rtCI : ℝ) / SR - (x0 : ℝ) / SR := by dsimp [t0]; push_cast; ring
    linarith [hH.hd_hi, hsqrtC_le, hx0_le]
  have hd_le_t : hH.d ≤ (t_hi : ℝ) / SR := by
    dsimp [t_hi, tHiFn]
    split_ifs with hlpos
    · by_cases hmin : t0 ≤ R
      · rw [min_eq_left hmin]; exact hd_le_t0
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hd_le_R hlpos
    · exact hd_le_t0
  -- Branch: `t_hi < 0` gives immediate contradiction with `0 ≤ hH.d`!
  rcases hrest with ht_neg | hmain
  · exfalso
    have : (t_hi : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast ht_neg) hS
    linarith [hH.hd_nn, hd_le_t]
  have ht_hi_nn : 0 ≤ t_hi := by
    have h0 : 0 ≤ (t_hi : ℝ) / SR := le_trans hH.hd_nn hd_le_t
    have h1 := mul_nonneg h0 hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1; exact_mod_cast h1
  -- Unpack main branch variables
  let h_hi : Int := x_hi + Int.fdiv (u Y T_hi + 1) 2
  let ghA : Int := divU (u g_hi h_hi) a_lo
  let gtA : Int := divU (u g_hi t_hi) a_lo
  let t1 : Int := min t_hi h_hi
  let U1_0 : Int := Int.fdiv (B + 1) 2
  let U2_0 : Int := U1_0
  let denBeta : Int := 4 * d (S - E) (S - E)
  let beta0 : Int := divU (u T_hi (u (u B B) (S + gg))) denBeta
  let hasM : Bool := decide (r < S) && decide (oneMR2 > 0)
  let m_hi : Int := if hasM then divU (u r r) oneMR2 else 0
  let U2 : Int := if hasM then min U2_0 m_hi else U2_0
  let beta : Int := if hasM then min beta0 (u p_hi m_hi) else beta0
  let qMR : Int := d qI oneMR2
  let hasV : Bool := decide (T0 > 0) && decide (qMR > 0)
  let v_hi : Int := if hasV then divU r qMR else 0
  let U1 : Int := if hasV then min U1_0 (u v_hi t_hi) else U1_0
  let U3_0 : Int := U1 + Int.fdiv (u t1 Y + 1) 2
  let U3_1 : Int := if T0 > 0 then min U3_0 (divU (u t1 t1) T0) else U3_0
  let l2 : Int := d l l
  let U3 : Int := if l > 0 && l2 > 0 then min U3_1 (divU (u (u B B) oneML2) (4 * l2)) else U3_1
  let H_hi : Int := u (S + gg) B + divU (u (S + u E (2 * S + gg)) beta) a_lo +
                    divU (u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y)) a_lo
  let denH : Int := d (d a_lo (S - p_hi)) (d (S - ghA) (S - ghA))
  let denT : Int := d (d a_lo (S - p_hi)) (d (S - gtA) (S - gtA))
  let jH : Int := divU (B + Int.fdiv (u T_hi (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y) denH
  let jD : Int := if t_hi ≥ x0 then divU (B + U2 + 2 * U1 + 2 * u t_hi Y) denT else 0
  let j0 : Int := max jH jD
  let denJ1 : Int := d T0 (S - p_hi)
  let j1 : Int := if T0 > 0 && denJ1 > 0 then min j0 (divU c_hi denJ1) else j0
  let j_hi : Int := if T0 > 0 && hasM && hasV then
                      min j1 (u (S + gg) (B + m_hi) + 2 * u g_hi (v_hi + Y))
                    else j1
  let nom : Int := nomFn row l r y Y e E qI Q1I rtCI
  obtain ⟨hghA_lt', hgtA_lt', hdenB_pos', hdenH_pos', hdenT_pos', hmodes⟩ := hmain
  have hghA_lt : ghA < S := hghA_lt'
  have hgtA_lt : gtA < S := hgtA_lt'
  have hdenB_pos : 0 < denBeta := hdenB_pos'
  have hdenH_pos : 0 < denH := hdenH_pos'
  have hdenT_pos : 0 < denT := hdenT_pos'
  -- Step 4: `h ≤ h_hi / SR`, `g * h / a ≤ ghA / SR < 1`, `g * d / a ≤ gtA / SR < 1`
  have hh_le : hH.h ≤ (h_hi : ℝ) / SR := by
    have hYT : hH.z * T_t ≤ ((u Y T_hi : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hz_hi hT_pos.le).trans
        (mul_le_mul_of_nonneg_left hT_le (div_nonneg (by exact_mod_cast hY0) hS.le))).trans
        (le_u Y T_hi)
    have hhalf : T_t * hH.z / 2 ≤ ((Int.fdiv (u Y T_hi + 1) 2 : Int) : ℝ) / SR := by
      have h1 : T_t * hH.z / 2 ≤ (((u Y T_hi : Int) : ℝ) / SR) / (2 : ℝ) := by linarith
      exact h1.trans (div2_le_ceil (u Y T_hi))
    have hsum : (h_hi : ℝ) / SR = (x_hi : ℝ) / SR + ((Int.fdiv (u Y T_hi + 1) 2 : Int) : ℝ) / SR := by
      dsimp [h_hi]; push_cast; ring
    linarith [hH.hh_hi, hx_le, hhalf]
  have hh_nn : 0 ≤ hH.h := le_trans hx_pos.le hH.hh_lo
  have hh_hi_nn : 0 ≤ h_hi := by
    have h0 : 0 ≤ (h_hi : ℝ) / SR := le_trans hh_nn hh_le
    have h1 := mul_nonneg h0 hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1; exact_mod_cast h1
  have hghA_ge : hH.g * hH.h / hH.a ≤ (ghA : ℝ) / SR := by
    have hnum : hH.g * hH.h ≤ ((u g_hi h_hi : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hg_le hh_nn).trans
        (mul_le_mul_of_nonneg_left hh_le (div_nonneg (by exact_mod_cast hg_hi_nn) hS.le))).trans
        (le_u g_hi h_hi)
    have h1 : hH.g * hH.h / hH.a ≤ (((u g_hi h_hi : Int) : ℝ) / SR) / ((a_lo : ℝ) / SR) := by
      rw [div_le_div_iff₀ ha_pos (div_pos (by exact_mod_cast ha_lo_pos) hS)]
      exact (mul_le_mul_of_nonneg_left ha_lo_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hnum ha_pos.le)
    exact h1.trans (le_divU _ ha_lo_pos)
  have hgtA_ge : hH.g * hH.d / hH.a ≤ (gtA : ℝ) / SR := by
    have hnum : hH.g * hH.d ≤ ((u g_hi t_hi : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right hg_le hH.hd_nn).trans
        (mul_le_mul_of_nonneg_left hd_le_t (div_nonneg (by exact_mod_cast hg_hi_nn) hS.le))).trans
        (le_u g_hi t_hi)
    have h1 : hH.g * hH.d / hH.a ≤ (((u g_hi t_hi : Int) : ℝ) / SR) / ((a_lo : ℝ) / SR) := by
      rw [div_le_div_iff₀ ha_pos (div_pos (by exact_mod_cast ha_lo_pos) hS)]
      exact (mul_le_mul_of_nonneg_left ha_lo_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hnum ha_pos.le)
    exact h1.trans (le_divU _ ha_lo_pos)
  have hgmax_lt_a : hH.g * max hH.d hH.h < hH.a := by
    rw [← div_lt_one ha_pos]
    rcases le_total hH.d hH.h with hdh | hdh
    · rw [max_eq_right hdh]
      exact lt_of_le_of_lt hghA_ge ((div_lt_one hS).mpr (by exact_mod_cast hghA_lt))
    · rw [max_eq_left hdh]
      exact lt_of_le_of_lt hgtA_ge ((div_lt_one hS).mpr (by exact_mod_cast hgtA_lt))
  -- Step 5: `m_t`, `u_t`, `beta`, `U1`, `U2`, `U3` enclosures
  have hm_le_mhi : hasM = true → m_t ≤ (m_hi : ℝ) / SR := by
    intro hM
    have hM' := Bool.and_eq_true _ _ |>.mp hM
    have hmr_pos : 0 < oneMR2 := of_decide_eq_true hM'.2
    have hmr_rpos : (0 : ℝ) < (oneMR2 : ℝ) / SR := div_pos (by exact_mod_cast hmr_pos) hS
    have hnum : hH.w ^ 2 ≤ ((u r r : Int) : ℝ) / SR :=
      (by nlinarith only [hH.hw_pos, hw_hi] : hH.w ^ 2 ≤ ((r : ℝ) / SR) ^ 2).trans
        (by rw [sq]; exact le_u r r)
    have h1 : m_t ≤ (((u r r : Int) : ℝ) / SR) / ((oneMR2 : ℝ) / SR) := by
      rw [hm_eq, div_le_div_iff₀ h1w2_pos hmr_rpos]
      exact (mul_le_mul_of_nonneg_left honeMR2_le (sq_nonneg hH.w)).trans
        (mul_le_mul_of_nonneg_right hnum h1w2_pos.le)
    have hm_def : m_hi = divU (u r r) oneMR2 := by dsimp [m_hi]; rw [if_pos hM]
    rw [hm_def]; exact h1.trans (le_divU _ hmr_pos)
  have hu_le_vhi : hasV = true → u_t ≤ (v_hi : ℝ) / SR := by
    intro hV
    have hV' := Bool.and_eq_true _ _ |>.mp hV
    have hqMR_pos : 0 < qMR := of_decide_eq_true hV'.2
    have hqMR_rpos : (0 : ℝ) < (qMR : ℝ) / SR := div_pos (by exact_mod_cast hqMR_pos) hS
    have honeMR2_nn : 0 ≤ (oneMR2 : ℝ) / SR := by
      by_contra hneg; push Not at hneg
      have hle : ((qI : ℝ) / SR) * ((oneMR2 : ℝ) / SR) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by exact_mod_cast hqI_nn) hS.le) hneg.le
      linarith [d_le qI oneMR2, hqMR_rpos]
    have hden_le : (qMR : ℝ) / SR ≤ Real.sqrt hH.ε * (1 - hH.w ^ 2) :=
      (d_le qI oneMR2).trans
        ((mul_le_mul_of_nonneg_right hqI_le_sqrt honeMR2_nn).trans
          (mul_le_mul_of_nonneg_left honeMR2_le hsqrt_pos.le))
    have h1 : u_t ≤ ((r : ℝ) / SR) / ((qMR : ℝ) / SR) := by
      rw [hu_eq, div_le_div_iff₀ (mul_pos hsqrt_pos h1w2_pos) hqMR_rpos]
      exact (mul_le_mul_of_nonneg_left hden_le hH.hw_pos.le).trans
        (mul_le_mul_of_nonneg_right hw_hi (mul_nonneg hsqrt_pos.le h1w2_pos.le))
    have hv_def : v_hi = divU r qMR := by dsimp [v_hi]; rw [if_pos hV]
    rw [hv_def]; exact h1.trans (le_divU r hqMR_pos)
  have hqm_le_beta : q_t * m_t ≤ (beta : ℝ) / SR := by
    have hqm_beta0 : q_t * m_t ≤ (beta0 : ℝ) / SR := by
      -- From `2 * u_t * d ≤ B_t` and `(1 - ε) * g / (1 + g^2) ≤ d`:
      -- `q_t * m_t ≤ T_t * B_t^2 * (1 + g^2) / (4 * (1 - ε)^2)`!
      have h1e_pos : 0 < 1 - hH.ε := by linarith [hH.hε_lt1]
      have hlin : 2 * u_t * ((1 - hH.ε) * hH.g / (1 + hH.g ^ 2)) ≤ B_t := by
        have h2ud' : 2 * u_t * hH.d ≤ B_t := hH.h2ud
        have hmul := mul_le_mul_of_nonneg_left hH.hd_lo (by positivity : 0 ≤ 2 * u_t)
        linarith
      have hsq : (2 * u_t * ((1 - hH.ε) * hH.g / (1 + hH.g ^ 2))) ^ 2 ≤ B_t ^ 2 := by
        have hnn : 0 ≤ 2 * u_t * ((1 - hH.ε) * hH.g / (1 + hH.g ^ 2)) := by positivity
        nlinarith only [hlin, hnn, hB_t_nn]
      have hkey : q_t * m_t ≤ T_t * B_t ^ 2 * (1 + hH.g ^ 2) / (4 * (1 - hH.ε) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hid : q_t * m_t * (4 * (1 - hH.ε) ^ 2) =
            T_t * (1 + hH.g ^ 2) * (2 * u_t * ((1 - hH.ε) * hH.g / (1 + hH.g ^ 2))) ^ 2 := by
          dsimp [q_t, m_t, u_t]
          field_simp [hT_pos.ne', h1g2_pos.ne']
          ring
        rw [hid]
        have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hT_pos.le h1g2_pos.le)
        linarith only [hmul]
      have hB2 : B_t ^ 2 ≤ ((u B B : Int) : ℝ) / SR :=
        (by nlinarith only [hB_t_nn, hB_ge] : B_t ^ 2 ≤ ((B : ℝ) / SR) ^ 2).trans
          (by rw [sq]; exact le_u B B)
      have h1g2 : 1 + hH.g ^ 2 ≤ ((S + gg : Int) : ℝ) / SR := by
        have : ((S + gg : Int) : ℝ) / SR = 1 + (gg : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith only [hgg_ge, this]
      have hB2g : B_t ^ 2 * (1 + hH.g ^ 2) ≤ ((u (u B B) (S + gg) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hB2 h1g2_pos.le).trans
          (mul_le_mul_of_nonneg_left h1g2 (div_nonneg (by exact_mod_cast u_nonneg hB_nn hB_nn) hS.le))).trans
          (le_u (u B B) (S + gg))
      have hnum : T_t * (B_t ^ 2 * (1 + hH.g ^ 2)) ≤ ((u T_hi (u (u B B) (S + gg)) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hT_le (by positivity)).trans
          (mul_le_mul_of_nonneg_left hB2g (div_nonneg (by exact_mod_cast u_nonneg hE0 honeML2_nn) hS.le))).trans
          (le_u T_hi (u (u B B) (S + gg)))
      have hSE_le : ((S - E : Int) : ℝ) / SR ≤ 1 - hH.ε := by
        have : ((S - E : Int) : ℝ) / SR = 1 - (E : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith only [he_hi, this]
      have hSE_nn : 0 ≤ ((S - E : Int) : ℝ) / SR := div_nonneg (by exact_mod_cast (show (0:Int) ≤ S - E by omega)) hS.le
      have hden_le : (denBeta : ℝ) / SR ≤ 4 * (1 - hH.ε) ^ 2 := by
        have hd1 : ((d (S - E) (S - E) : Int) : ℝ) / SR ≤ (1 - hH.ε) ^ 2 :=
          (d_le (S - E) (S - E)).trans (by nlinarith only [hSE_le, hSE_nn])
        have h4 : (denBeta : ℝ) / SR = 4 * (((d (S - E) (S - E) : Int) : ℝ) / SR) := by
          dsimp [denBeta]; push_cast; ring
        linarith
      have hden_rpos : (0 : ℝ) < (denBeta : ℝ) / SR := div_pos (by exact_mod_cast hdenB_pos) hS
      have hdiv : T_t * B_t ^ 2 * (1 + hH.g ^ 2) / (4 * (1 - hH.ε) ^ 2) ≤
          (((u T_hi (u (u B B) (S + gg)) : Int) : ℝ) / SR) / ((denBeta : ℝ) / SR) := by
        rw [div_le_div_iff₀ (by positivity) hden_rpos]
        have hnum' : T_t * B_t ^ 2 * (1 + hH.g ^ 2) ≤ ((u T_hi (u (u B B) (S + gg)) : Int) : ℝ) / SR := by
          linarith
        exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hnum' (by positivity))
      exact (hkey.trans hdiv).trans (le_divU _ hdenB_pos)
    dsimp [beta]
    by_cases hM : hasM = true
    · rw [if_pos hM]
      have hpm : q_t * m_t ≤ ((u p_hi m_hi : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hq_le_p hm_pos.le).trans
          (mul_le_mul_of_nonneg_left (hm_le_mhi hM) (div_nonneg (by exact_mod_cast hp_hi_nn) hS.le))).trans
          (le_u p_hi m_hi)
      by_cases hmin : beta0 ≤ u p_hi m_hi
      · rw [min_eq_left hmin]; exact hqm_beta0
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hpm
    · rw [if_neg hM]; exact hqm_beta0
  have hud_le_U1 : u_t * hH.d ≤ (U1 : ℝ) / SR := by
    have hud_0 : u_t * hH.d ≤ (U1_0 : ℝ) / SR := by
      have h2ud' : 2 * u_t * hH.d ≤ B_t := hH.h2ud
      have h1 : u_t * hH.d ≤ ((B : ℝ) / SR) / (2 : ℝ) := by linarith [hB_ge]
      exact h1.trans (by simpa [U1_0] using div2_le_ceil B)
    dsimp [U1]
    by_cases hV : hasV = true
    · rw [if_pos hV]
      have hv_nn : 0 ≤ (v_hi : ℝ) / SR := le_trans hu_pos.le (hu_le_vhi hV)
      have hvt : u_t * hH.d ≤ ((u v_hi t_hi : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right (hu_le_vhi hV) hH.hd_nn).trans
          (mul_le_mul_of_nonneg_left hd_le_t hv_nn)).trans (le_u v_hi t_hi)
      by_cases hmin : U1_0 ≤ u v_hi t_hi
      · rw [min_eq_left hmin]; exact hud_0
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hvt
    · rw [if_neg hV]; exact hud_0
  -- Step 6: `S_star ≤ H_hi / SR`!
  have hS_star_nn : 0 ≤ tiltSStar hH := by
    dsimp [tiltSStar]
    have h1 : 0 ≤ (1 + hH.g ^ 2) * (1 - hH.z) := mul_nonneg h1g2_pos.le hB_t_nn
    have h2 : 0 ≤ (1 + (2 + hH.g ^ 2) * hH.ε) * (hH.g ^ 2 / (1 + hH.g ^ 2)) *
        ((hH.w * Real.sqrt hH.ε) ^ 2 / (hH.ε * (1 - hH.w ^ 2))) / hH.a := by
      have hnum : 0 ≤ (1 + (2 + hH.g ^ 2) * hH.ε) * q_t * m_t :=
        mul_nonneg (mul_nonneg (by nlinarith only [hH.hε_pos, sq_nonneg hH.g]) hq_nn) hm_pos.le
      exact div_nonneg hnum ha_pos.le
    have h3 : 0 ≤ (2 + hH.g ^ 2) * (hH.d + hH.w * Real.sqrt hH.ε / 4) * hH.z / hH.a :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith [hH.hd_nn, hx_pos])) hH.hz_nn) ha_pos.le
    linarith
  have hS_star_le : tiltSStar hH ≤ (H_hi : ℝ) / SR := by
    have h1g2 : 1 + hH.g ^ 2 ≤ ((S + gg : Int) : ℝ) / SR := by
      have : ((S + gg : Int) : ℝ) / SR = 1 + (gg : ℝ) / SR := by push_cast; field_simp [hS.ne']
      linarith [hgg_ge]
    have h2g2 : 2 + hH.g ^ 2 ≤ ((2 * S + gg : Int) : ℝ) / SR := by
      have : ((2 * S + gg : Int) : ℝ) / SR = 2 + (gg : ℝ) / SR := by push_cast; field_simp [hS.ne']
      linarith [hgg_ge]
    have hterm1 : (1 + hH.g ^ 2) * B_t ≤ ((u (S + gg) B : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_right h1g2 hB_t_nn).trans
        (mul_le_mul_of_nonneg_left hB_ge (div_nonneg (by exact_mod_cast (show (0:Int) ≤ S + gg by omega)) hS.le))).trans
        (le_u (S + gg) B)
    have hterm2 : (1 + (2 + hH.g ^ 2) * hH.ε) * (q_t * m_t) / hH.a ≤
        ((divU (u (S + u E (2 * S + gg)) beta) a_lo : Int) : ℝ) / SR := by
      have hfac : 1 + (2 + hH.g ^ 2) * hH.ε ≤ ((S + u E (2 * S + gg) : Int) : ℝ) / SR := by
        have hE2g : hH.ε * (2 + hH.g ^ 2) ≤ ((u E (2 * S + gg) : Int) : ℝ) / SR :=
          ((mul_le_mul_of_nonneg_right he_hi (by positivity)).trans
            (mul_le_mul_of_nonneg_left h2g2 (div_nonneg (by exact_mod_cast hE0) hS.le))).trans
            (le_u E (2 * S + gg))
        have : ((S + u E (2 * S + gg) : Int) : ℝ) / SR = 1 + ((u E (2 * S + gg) : Int) : ℝ) / SR := by
          push_cast; field_simp [hS.ne']
        linarith
      have hfac_nn : 0 ≤ ((S + u E (2 * S + gg) : Int) : ℝ) / SR :=
        le_trans (by nlinarith only [hH.hε_pos, sq_nonneg hH.g]) hfac
      have hnum : (1 + (2 + hH.g ^ 2) * hH.ε) * (q_t * m_t) ≤
          ((u (S + u E (2 * S + gg)) beta : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hfac (mul_nonneg hq_nn hm_pos.le)).trans
          (mul_le_mul_of_nonneg_left hqm_le_beta hfac_nn)).trans
          (le_u (S + u E (2 * S + gg)) beta)
      have hdiv : (1 + (2 + hH.g ^ 2) * hH.ε) * (q_t * m_t) / hH.a ≤
          (((u (S + u E (2 * S + gg)) beta : Int) : ℝ) / SR) / ((a_lo : ℝ) / SR) := by
        rw [div_le_div_iff₀ ha_pos (div_pos (by exact_mod_cast ha_lo_pos) hS)]
        exact (mul_le_mul_of_nonneg_left ha_lo_le
            (mul_nonneg (by nlinarith only [hH.hε_pos, sq_nonneg hH.g]) (mul_nonneg hq_nn hm_pos.le))).trans
          (mul_le_mul_of_nonneg_right hnum ha_pos.le)
      exact hdiv.trans (le_divU _ ha_lo_pos)
    have hterm3 : (2 + hH.g ^ 2) * (hH.d + x_t / 4) * hH.z / hH.a ≤
        ((divU (u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y)) a_lo : Int) : ℝ) / SR := by
      have hdx4 : hH.d + x_t / 4 ≤ ((t_hi + Int.fdiv (x_hi + 3) 4 : Int) : ℝ) / SR := by
        have hx4 : x_t / 4 ≤ ((Int.fdiv (x_hi + 3) 4 : Int) : ℝ) / SR :=
          (by linarith [hx_le] : x_t / 4 ≤ ((x_hi : ℝ) / SR) / (4 : ℝ)).trans
            (div4_le_ceil x_hi)
        have : ((t_hi + Int.fdiv (x_hi + 3) 4 : Int) : ℝ) / SR =
            (t_hi : ℝ) / SR + ((Int.fdiv (x_hi + 3) 4 : Int) : ℝ) / SR := by push_cast; ring
        linarith [hd_le_t, hx4]
      have hdx4_nn : 0 ≤ ((t_hi + Int.fdiv (x_hi + 3) 4 : Int) : ℝ) / SR :=
        le_trans (by linarith [hH.hd_nn, hx_pos]) hdx4
      have hdxz : (hH.d + x_t / 4) * hH.z ≤
          ((u (t_hi + Int.fdiv (x_hi + 3) 4) Y : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hdx4 hH.hz_nn).trans
          (mul_le_mul_of_nonneg_left hz_hi hdx4_nn)).trans
          (le_u (t_hi + Int.fdiv (x_hi + 3) 4) Y)
      have hnum : (2 + hH.g ^ 2) * ((hH.d + x_t / 4) * hH.z) ≤
          ((u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right h2g2 (mul_nonneg (by linarith [hH.hd_nn, hx_pos]) hH.hz_nn)).trans
          (mul_le_mul_of_nonneg_left hdxz (div_nonneg (by exact_mod_cast (show (0:Int) ≤ 2 * S + gg by omega)) hS.le))).trans
          (le_u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y))
      have hdiv : (2 + hH.g ^ 2) * (hH.d + x_t / 4) * hH.z / hH.a ≤
          (((u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y) : Int) : ℝ) / SR) / ((a_lo : ℝ) / SR) := by
        rw [div_le_div_iff₀ ha_pos (div_pos (by exact_mod_cast ha_lo_pos) hS)]
        have hnum' : (2 + hH.g ^ 2) * (hH.d + x_t / 4) * hH.z ≤
            ((u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y) : Int) : ℝ) / SR := by linarith
        exact (mul_le_mul_of_nonneg_left ha_lo_le
            (mul_nonneg (mul_nonneg (by positivity) (by linarith [hH.hd_nn, hx_pos])) hH.hz_nn)).trans
          (mul_le_mul_of_nonneg_right hnum' ha_pos.le)
      exact hdiv.trans (le_divU _ ha_lo_pos)
    have hHsum : (H_hi : ℝ) / SR = ((u (S + gg) B : Int) : ℝ) / SR +
        ((divU (u (S + u E (2 * S + gg)) beta) a_lo : Int) : ℝ) / SR +
        ((divU (u (2 * S + gg) (u (t_hi + Int.fdiv (x_hi + 3) 4) Y)) a_lo : Int) : ℝ) / SR := by
      dsimp [H_hi]; push_cast; ring
    have hSeq : tiltSStar hH = (1 + hH.g ^ 2) * B_t +
        (1 + (2 + hH.g ^ 2) * hH.ε) * (q_t * m_t) / hH.a +
        (2 + hH.g ^ 2) * (hH.d + x_t / 4) * hH.z / hH.a := by
      dsimp [tiltSStar, B_t, q_t, m_t, x_t, T_t]; ring
    linarith [hterm1, hterm2, hterm3, hHsum, hSeq]
  -- Step 7: `J_star ≤ j_hi / SR`!
  have hJ_le_j0 : hH.J_star ≤ (j0 : ℝ) / SR := by
    have hap_le : ((d a_lo (S - p_hi) : Int) : ℝ) / SR ≤ hH.a * p_t :=
      (d_le a_lo (S - p_hi)).trans
        ((mul_le_mul_of_nonneg_right ha_lo_le (div_nonneg (by exact_mod_cast (show (0:Int) ≤ S - p_hi by omega)) hS.le)).trans
          (mul_le_mul_of_nonneg_left hSp_le_p ha_pos.le))
    have hap_nn : 0 ≤ ((d a_lo (S - p_hi) : Int) : ℝ) / SR :=
      div_nonneg (by exact_mod_cast d_nonneg ha_lo_pos.le (by omega)) hS.le
    rcases le_or_gt hH.d hH.h with hdh | hhd
    · -- Case `d ≤ h`: use `jH ≤ j0`!
      have hd_le_t1 : hH.d ≤ (t1 : ℝ) / SR := by
        dsimp [t1]
        by_cases hmin : t_hi ≤ h_hi
        · rw [min_eq_left hmin]; exact hd_le_t
        · rw [min_eq_right (le_of_not_ge hmin)]; exact hdh.trans hh_le
      have ht1_nn : 0 ≤ t1 := by
        have h0 : 0 ≤ (t1 : ℝ) / SR := le_trans hH.hd_nn hd_le_t1
        have h1 := mul_nonneg h0 hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1; exact_mod_cast h1
      have hd2T_le_U3 : hH.d ^ 2 / T_t ≤ (U3 : ℝ) / SR := by
        have hU3_0 : hH.d ^ 2 / T_t ≤ (U3_0 : ℝ) / SR := by
          have h1 : hH.d ^ 2 / T_t ≤ hH.d * (x_t + T_t * hH.z / 2) / T_t :=
            div_le_div_of_nonneg_right
              (by rw [sq]; exact mul_le_mul_of_nonneg_left (hdh.trans hH.hh_hi) hH.hd_nn) hT_pos.le
          have h2 : hH.d * (x_t + T_t * hH.z / 2) / T_t = u_t * hH.d + hH.d * hH.z / 2 := by
            dsimp [u_t]; field_simp [hT_pos.ne']
          have hdz : hH.d * hH.z ≤ ((u t1 Y : Int) : ℝ) / SR :=
            ((mul_le_mul_of_nonneg_right hd_le_t1 hH.hz_nn).trans
              (mul_le_mul_of_nonneg_left hz_hi (div_nonneg (by exact_mod_cast ht1_nn) hS.le))).trans
              (le_u t1 Y)
          have hdz2 : hH.d * hH.z / 2 ≤ ((Int.fdiv (u t1 Y + 1) 2 : Int) : ℝ) / SR :=
            (by linarith : hH.d * hH.z / 2 ≤ (((u t1 Y : Int) : ℝ) / SR) / (2 : ℝ)).trans
              (div2_le_ceil (u t1 Y))
          have hsum : (U3_0 : ℝ) / SR = (U1 : ℝ) / SR + ((Int.fdiv (u t1 Y + 1) 2 : Int) : ℝ) / SR := by
            dsimp [U3_0]; push_cast; ring
          linarith [h1, h2, hud_le_U1, hdz2]
        have hU3_1 : hH.d ^ 2 / T_t ≤ (U3_1 : ℝ) / SR := by
          dsimp [U3_1]
          by_cases hT0p : T0 > 0
          · rw [if_pos hT0p]
            have hnum : hH.d ^ 2 ≤ ((u t1 t1 : Int) : ℝ) / SR :=
              (by nlinarith only [hH.hd_nn, hd_le_t1] : hH.d ^ 2 ≤ ((t1 : ℝ) / SR) ^ 2).trans
                (by rw [sq]; exact le_u t1 t1)
            have hT0r : (0 : ℝ) < (T0 : ℝ) / SR := div_pos (by exact_mod_cast hT0p) hS
            have hdiv : hH.d ^ 2 / T_t ≤ ((divU (u t1 t1) T0 : Int) : ℝ) / SR := by
              have h1 : hH.d ^ 2 / T_t ≤ (((u t1 t1 : Int) : ℝ) / SR) / ((T0 : ℝ) / SR) := by
                rw [div_le_div_iff₀ hT_pos hT0r]
                exact (mul_le_mul_of_nonneg_left hT0_le (sq_nonneg hH.d)).trans
                  (mul_le_mul_of_nonneg_right hnum hT_pos.le)
              exact h1.trans (le_divU _ hT0p)
            by_cases hmin : U3_0 ≤ divU (u t1 t1) T0
            · rw [min_eq_left hmin]; exact hU3_0
            · rw [min_eq_right (le_of_not_ge hmin)]; exact hdiv
          · rw [if_neg hT0p]; exact hU3_0
        dsimp [U3]
        by_cases hll : (decide (l > 0) && decide (l2 > 0)) = true
        · rw [if_pos hll]
          have hll' := Bool.and_eq_true _ _ |>.mp hll
          have hl2_pos : 0 < l2 := of_decide_eq_true hll'.2
          -- `d^2 / T_t ≤ B_t^2 * (1 - w^2) / (4 * w^2)` from `2 * u_t * d ≤ B_t`!
          have h2ud' : 2 * u_t * hH.d ≤ B_t := hH.h2ud
          have hsq : (2 * u_t * hH.d) ^ 2 ≤ B_t ^ 2 := by
            nlinarith only [h2ud', mul_nonneg (by positivity : 0 ≤ 2 * u_t) hH.hd_nn, hB_t_nn]
          have hkey : hH.d ^ 2 / T_t ≤ B_t ^ 2 * (1 - hH.w ^ 2) / (4 * hH.w ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have hid : hH.d ^ 2 / T_t * (4 * hH.w ^ 2) = (2 * u_t * hH.d) ^ 2 * (1 - hH.w ^ 2) := by
              dsimp [u_t, x_t, T_t]
              have hε_sq : (Real.sqrt hH.ε) ^ 2 = hH.ε := Real.sq_sqrt hH.hε_pos.le
              field_simp [hH.hε_pos.ne', h1w2_pos.ne']
              rw [hε_sq]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right hsq h1w2_pos.le
          have hB2 : B_t ^ 2 ≤ ((u B B : Int) : ℝ) / SR :=
            (by nlinarith only [hB_t_nn, hB_ge] : B_t ^ 2 ≤ ((B : ℝ) / SR) ^ 2).trans
              (by rw [sq]; exact le_u B B)
          have hnum : B_t ^ 2 * (1 - hH.w ^ 2) ≤ ((u (u B B) oneML2 : Int) : ℝ) / SR :=
            ((mul_le_mul_of_nonneg_right hB2 h1w2_pos.le).trans
              (mul_le_mul_of_nonneg_left honeML2_ge (div_nonneg (by exact_mod_cast u_nonneg hB_nn hB_nn) hS.le))).trans
              (le_u (u B B) oneML2)
          have hden_le : ((4 * l2 : Int) : ℝ) / SR ≤ 4 * hH.w ^ 2 := by
            have hl2_le : (l2 : ℝ) / SR ≤ hH.w ^ 2 :=
              (d_le l l).trans (by nlinarith only [hw_lo, div_nonneg (by exact_mod_cast hl0 : (0:ℝ) ≤ l) hS.le])
            have : ((4 * l2 : Int) : ℝ) / SR = 4 * ((l2 : ℝ) / SR) := by push_cast; ring
            linarith
          have h4l2_pos : (0 : Int) < 4 * l2 := by omega
          have hdiv : B_t ^ 2 * (1 - hH.w ^ 2) / (4 * hH.w ^ 2) ≤
              ((divU (u (u B B) oneML2) (4 * l2) : Int) : ℝ) / SR := by
            have h1 : B_t ^ 2 * (1 - hH.w ^ 2) / (4 * hH.w ^ 2) ≤
                (((u (u B B) oneML2 : Int) : ℝ) / SR) / (((4 * l2 : Int) : ℝ) / SR) := by
              rw [div_le_div_iff₀ (by positivity) (div_pos (by exact_mod_cast h4l2_pos) hS)]
              exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
                (mul_le_mul_of_nonneg_right hnum (by positivity))
            exact h1.trans (le_divU _ h4l2_pos)
          by_cases hmin : U3_1 ≤ divU (u (u B B) oneML2) (4 * l2)
          · rw [min_eq_left hmin]; exact hU3_1
          · rw [min_eq_right (le_of_not_ge hmin)]; exact hkey.trans hdiv
        · rw [if_neg hll]; exact hU3_1
      have hTz24 : T_t * hH.z ^ 2 / 4 ≤ ((Int.fdiv (u T_hi (u Y Y) + 3) 4 : Int) : ℝ) / SR := by
        have hz2 : hH.z ^ 2 ≤ ((u Y Y : Int) : ℝ) / SR :=
          (by nlinarith only [hH.hz_nn, hz_hi] : hH.z ^ 2 ≤ ((Y : ℝ) / SR) ^ 2).trans
            (by rw [sq]; exact le_u Y Y)
        have hTz2 : T_t * hH.z ^ 2 ≤ ((u T_hi (u Y Y) : Int) : ℝ) / SR :=
          ((mul_le_mul_of_nonneg_right hT_le (sq_nonneg hH.z)).trans
            (mul_le_mul_of_nonneg_left hz2 (div_nonneg (by exact_mod_cast u_nonneg hE0 honeML2_nn) hS.le))).trans
            (le_u T_hi (u Y Y))
        exact (by linarith : T_t * hH.z ^ 2 / 4 ≤ (((u T_hi (u Y Y) : Int) : ℝ) / SR) / (4 : ℝ)).trans
          (div4_le_ceil (u T_hi (u Y Y)))
      have hdz : hH.d * hH.z ≤ ((u t1 Y : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hd_le_t1 hH.hz_nn).trans
          (mul_le_mul_of_nonneg_left hz_hi (div_nonneg (by exact_mod_cast ht1_nn) hS.le))).trans
          (le_u t1 Y)
      have hnum_le : B_t + T_t * hH.z ^ 2 / 4 + hH.d ^ 2 / T_t + 2 * u_t * hH.d + hH.d * hH.z ≤
          ((B + Int.fdiv (u T_hi (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y : Int) : ℝ) / SR := by
        have hsum : ((B + Int.fdiv (u T_hi (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y : Int) : ℝ) / SR =
            (B : ℝ) / SR + ((Int.fdiv (u T_hi (u Y Y) + 3) 4 : Int) : ℝ) / SR +
            (U3 : ℝ) / SR + 2 * ((U1 : ℝ) / SR) + ((u t1 Y : Int) : ℝ) / SR := by push_cast; ring
        linarith [hB_ge, hTz24, hd2T_le_U3, hud_le_U1, hdz]
      have h1gh : ((S - ghA : Int) : ℝ) / SR ≤ 1 - hH.g * hH.h / hH.a := by
        have : ((S - ghA : Int) : ℝ) / SR = 1 - (ghA : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith [hghA_ge]
      have h1gh_nn : 0 ≤ ((S - ghA : Int) : ℝ) / SR :=
        div_nonneg (by exact_mod_cast (show (0:Int) ≤ S - ghA by omega)) hS.le
      have hsq_le : ((d (S - ghA) (S - ghA) : Int) : ℝ) / SR ≤ (1 - hH.g * hH.h / hH.a) ^ 2 :=
        (d_le (S - ghA) (S - ghA)).trans (by nlinarith only [h1gh, h1gh_nn])
      have hden_le : (denH : ℝ) / SR ≤ hH.a * p_t * (1 - hH.g * hH.h / hH.a) ^ 2 :=
        (d_le (d a_lo (S - p_hi)) (d (S - ghA) (S - ghA))).trans
          ((mul_le_mul_of_nonneg_right hap_le (div_nonneg (by exact_mod_cast d_nonneg (by omega) (by omega)) hS.le)).trans
            (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg ha_pos.le hp_pos.le)))
      have hden_tpos : 0 < hH.a * p_t * (1 - hH.g * hH.h / hH.a) ^ 2 := by
        have h1 : 0 < 1 - hH.g * hH.h / hH.a := by
          have := lt_of_le_of_lt hghA_ge ((div_lt_one hS).mpr (by exact_mod_cast hghA_lt))
          linarith
        positivity
      have hJ_jH : hH.J_star ≤ (jH : ℝ) / SR := by
        have h1 := hH.hJ_case_h hgmax_lt_a hdh
        have h2 : (B_t + T_t * hH.z ^ 2 / 4 + hH.d ^ 2 / T_t + 2 * u_t * hH.d + hH.d * hH.z) /
            (hH.a * p_t * (1 - hH.g * hH.h / hH.a) ^ 2) ≤
            (((B + Int.fdiv (u T_hi (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y : Int) : ℝ) / SR) /
            ((denH : ℝ) / SR) := by
          rw [div_le_div_iff₀ hden_tpos (div_pos (by exact_mod_cast hdenH_pos) hS)]
          have hnum_nn : 0 ≤ B_t + T_t * hH.z ^ 2 / 4 + hH.d ^ 2 / T_t + 2 * u_t * hH.d + hH.d * hH.z := by
            have : 0 ≤ hH.d ^ 2 / T_t := div_nonneg (sq_nonneg _) hT_pos.le
            have : 0 ≤ T_t * hH.z ^ 2 / 4 := by positivity
            have : 0 ≤ 2 * u_t * hH.d := by positivity
            have : 0 ≤ hH.d * hH.z := mul_nonneg hH.hd_nn hH.hz_nn
            linarith [hB_t_nn]
          exact (mul_le_mul_of_nonneg_left hden_le hnum_nn).trans
            (mul_le_mul_of_nonneg_right hnum_le hden_tpos.le)
        exact (h1.trans h2).trans (le_divU _ hdenH_pos)
      exact hJ_jH.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left jH jD) hS.le)
    · -- Case `h < d`: use `jD ≤ j0`!
      have ht_ge_x0 : t_hi ≥ x0 := by
        have hx0_lt_t : (x0 : ℝ) / SR < (t_hi : ℝ) / SR :=
          lt_of_le_of_lt (hx0_le.trans hH.hh_lo) (lt_of_lt_of_le hhd hd_le_t)
        have : (x0 : ℝ) < (t_hi : ℝ) := (div_lt_div_iff_of_pos_right hS).mp hx0_lt_t
        have : x0 < t_hi := by exact_mod_cast this
        omega
      have hm_le_U2 : m_t ≤ (U2 : ℝ) / SR := by
        have hm_0 : m_t ≤ (U2_0 : ℝ) / SR := by
          have hxd : x_t ≤ hH.d := hH.hh_lo.trans hhd.le
          have hm_ud : m_t ≤ u_t * hH.d := by
            have : m_t = u_t * x_t := by dsimp [m_t, u_t]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left hxd hu_pos.le
          have h2ud' : 2 * u_t * hH.d ≤ B_t := hH.h2ud
          have h1 : m_t ≤ ((B : ℝ) / SR) / (2 : ℝ) := by linarith [hm_ud, h2ud', hB_ge]
          exact h1.trans (by simpa [U2_0, U1_0] using div2_le_ceil B)
        dsimp [U2]
        by_cases hM : hasM = true
        · rw [if_pos hM]
          by_cases hmin : U2_0 ≤ m_hi
          · rw [min_eq_left hmin]; exact hm_0
          · rw [min_eq_right (le_of_not_ge hmin)]; exact hm_le_mhi hM
        · rw [if_neg hM]; exact hm_0
      have hdz : hH.d * hH.z ≤ ((u t_hi Y : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hd_le_t hH.hz_nn).trans
          (mul_le_mul_of_nonneg_left hz_hi (div_nonneg (by exact_mod_cast ht_hi_nn) hS.le))).trans
          (le_u t_hi Y)
      have hnum_le : B_t + m_t + 2 * u_t * hH.d + 2 * hH.d * hH.z ≤
          ((B + U2 + 2 * U1 + 2 * u t_hi Y : Int) : ℝ) / SR := by
        have hsum : ((B + U2 + 2 * U1 + 2 * u t_hi Y : Int) : ℝ) / SR =
            (B : ℝ) / SR + (U2 : ℝ) / SR + 2 * ((U1 : ℝ) / SR) + 2 * (((u t_hi Y : Int) : ℝ) / SR) := by
          push_cast; ring
        linarith [hB_ge, hm_le_U2, hud_le_U1, hdz]
      have h1gt : ((S - gtA : Int) : ℝ) / SR ≤ 1 - hH.g * hH.d / hH.a := by
        have : ((S - gtA : Int) : ℝ) / SR = 1 - (gtA : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith [hgtA_ge]
      have h1gt_nn : 0 ≤ ((S - gtA : Int) : ℝ) / SR :=
        div_nonneg (by exact_mod_cast (show (0:Int) ≤ S - gtA by omega)) hS.le
      have hsq_le : ((d (S - gtA) (S - gtA) : Int) : ℝ) / SR ≤ (1 - hH.g * hH.d / hH.a) ^ 2 :=
        (d_le (S - gtA) (S - gtA)).trans (by nlinarith only [h1gt, h1gt_nn])
      have hden_le : (denT : ℝ) / SR ≤ hH.a * p_t * (1 - hH.g * hH.d / hH.a) ^ 2 :=
        (d_le (d a_lo (S - p_hi)) (d (S - gtA) (S - gtA))).trans
          ((mul_le_mul_of_nonneg_right hap_le (div_nonneg (by exact_mod_cast d_nonneg (by omega) (by omega)) hS.le)).trans
            (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg ha_pos.le hp_pos.le)))
      have hden_tpos : 0 < hH.a * p_t * (1 - hH.g * hH.d / hH.a) ^ 2 := by
        have h1 : 0 < 1 - hH.g * hH.d / hH.a := by
          have := lt_of_le_of_lt hgtA_ge ((div_lt_one hS).mpr (by exact_mod_cast hgtA_lt))
          linarith
        positivity
      have hJ_jD : hH.J_star ≤ (jD : ℝ) / SR := by
        have h1 : hH.J_star ≤ (B_t + m_t + 2 * u_t * hH.d + 2 * hH.d * hH.z) /
            (hH.a * p_t * (1 - hH.g * hH.d / hH.a) ^ 2) := by
          have := hH.hJ_case_d hgmax_lt_a hhd
          rwa [← hm_eq] at this
        have h2 : (B_t + m_t + 2 * u_t * hH.d + 2 * hH.d * hH.z) /
            (hH.a * p_t * (1 - hH.g * hH.d / hH.a) ^ 2) ≤
            (((B + U2 + 2 * U1 + 2 * u t_hi Y : Int) : ℝ) / SR) / ((denT : ℝ) / SR) := by
          rw [div_le_div_iff₀ hden_tpos (div_pos (by exact_mod_cast hdenT_pos) hS)]
          have hnum_nn : 0 ≤ B_t + m_t + 2 * u_t * hH.d + 2 * hH.d * hH.z := by
            have : 0 ≤ 2 * u_t * hH.d := by positivity
            have : 0 ≤ 2 * hH.d * hH.z := by positivity
            linarith [hB_t_nn, hm_pos]
          exact (mul_le_mul_of_nonneg_left hden_le hnum_nn).trans
            (mul_le_mul_of_nonneg_right hnum_le hden_tpos.le)
        have hjD_eq : jD = divU (B + U2 + 2 * U1 + 2 * u t_hi Y) denT := by
          dsimp [jD]; rw [if_pos ht_ge_x0]
        rw [hjD_eq]
        exact (h1.trans h2).trans (le_divU _ hdenT_pos)
      exact hJ_jD.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right jH jD) hS.le)
  have hJ_le_j1 : hH.J_star ≤ (j1 : ℝ) / SR := by
    dsimp [j1]
    by_cases hcnd : (decide (T0 > 0) && decide (denJ1 > 0)) = true
    · rw [if_pos hcnd]
      have hcnd' := Bool.and_eq_true _ _ |>.mp hcnd
      have hT0p : 0 < T0 := of_decide_eq_true hcnd'.1
      have hdenp : 0 < denJ1 := of_decide_eq_true hcnd'.2
      have hden_le : (denJ1 : ℝ) / SR ≤ p_t * T_t :=
        (d_le T0 (S - p_hi)).trans
          (by rw [mul_comm p_t T_t]
              exact (mul_le_mul_of_nonneg_right hT0_le (div_nonneg (by exact_mod_cast (show (0:Int) ≤ S - p_hi by omega)) hS.le)).trans
                (mul_le_mul_of_nonneg_left hSp_le_p hT_pos.le))
      have hJ_c : hH.J_star ≤ ((divU c_hi denJ1 : Int) : ℝ) / SR := by
        have h1 : hH.c / (p_t * T_t) ≤ ((c_hi : ℝ) / SR) / ((denJ1 : ℝ) / SR) := by
          rw [div_le_div_iff₀ (mul_pos hp_pos hT_pos) (div_pos (by exact_mod_cast hdenp) hS)]
          exact (mul_le_mul_of_nonneg_left hden_le hH.hc_nn).trans
            (mul_le_mul_of_nonneg_right hc_le (mul_nonneg hp_pos.le hT_pos.le))
        exact (hH.hJ_phys.trans h1).trans (le_divU c_hi hdenp)
      by_cases hmin : j0 ≤ divU c_hi denJ1
      · rw [min_eq_left hmin]; exact hJ_le_j0
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hJ_c
    · rw [if_neg hcnd]; exact hJ_le_j0
  have hJ_le : hH.J_star ≤ (j_hi : ℝ) / SR := by
    dsimp [j_hi]
    by_cases hcnd : (decide (T0 > 0) && hasM && hasV) = true
    · rw [if_pos hcnd]
      have h1 := Bool.and_eq_true _ _ |>.mp hcnd
      have h2 := Bool.and_eq_true _ _ |>.mp h1.1
      have hM : hasM = true := h2.2
      have hV : hasV = true := h1.2
      have h1g2 : 1 + hH.g ^ 2 ≤ ((S + gg : Int) : ℝ) / SR := by
        have : ((S + gg : Int) : ℝ) / SR = 1 + (gg : ℝ) / SR := by push_cast; field_simp [hS.ne']
        linarith [hgg_ge]
      have hBm : B_t + m_t ≤ ((B + m_hi : Int) : ℝ) / SR := by
        have : ((B + m_hi : Int) : ℝ) / SR = (B : ℝ) / SR + (m_hi : ℝ) / SR := by push_cast; ring
        linarith [hB_ge, hm_le_mhi hM]
      have ht1 : (1 + hH.g ^ 2) * (B_t + m_t) ≤ ((u (S + gg) (B + m_hi) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right h1g2 (add_nonneg hB_t_nn hm_pos.le)).trans
          (mul_le_mul_of_nonneg_left hBm (div_nonneg (by exact_mod_cast (show (0:Int) ≤ S + gg by omega)) hS.le))).trans
          (le_u (S + gg) (B + m_hi))
      have huv : u_t + hH.z ≤ ((v_hi + Y : Int) : ℝ) / SR := by
        have : ((v_hi + Y : Int) : ℝ) / SR = (v_hi : ℝ) / SR + (Y : ℝ) / SR := by push_cast; ring
        linarith [hu_le_vhi hV, hz_hi]
      have ht2 : hH.g * (u_t + hH.z) ≤ ((u g_hi (v_hi + Y) : Int) : ℝ) / SR :=
        ((mul_le_mul_of_nonneg_right hg_le (add_nonneg hu_pos.le hH.hz_nn)).trans
          (mul_le_mul_of_nonneg_left huv (div_nonneg (by exact_mod_cast hg_hi_nn) hS.le))).trans
          (le_u g_hi (v_hi + Y))
      have hJ_b : hH.J_star ≤ ((u (S + gg) (B + m_hi) + 2 * u g_hi (v_hi + Y) : Int) : ℝ) / SR := by
        have hsum : ((u (S + gg) (B + m_hi) + 2 * u g_hi (v_hi + Y) : Int) : ℝ) / SR =
            ((u (S + gg) (B + m_hi) : Int) : ℝ) / SR + 2 * (((u g_hi (v_hi + Y) : Int) : ℝ) / SR) := by
          push_cast; ring
        have hblk : hH.J_star ≤ (1 + hH.g ^ 2) * (B_t + m_t) + 2 * hH.g * (u_t + hH.z) := by
          have := hH.hJ_blocks
          rwa [← hm_eq] at this
        linarith [hblk, ht1, ht2, hsum]
      by_cases hmin : j1 ≤ u (S + gg) (B + m_hi) + 2 * u g_hi (v_hi + Y)
      · rw [min_eq_left hmin]; exact hJ_le_j1
      · rw [min_eq_right (le_of_not_ge hmin)]; exact hJ_b
    · rw [if_neg hcnd]; exact hJ_le_j1
  -- Show `0 ≤ j_hi` so `z * J_star ≤ Y * j_hi / S^2` holds unconditionally!
  have hj_hi_nn : 0 ≤ j_hi := by
    have hU1_0_nn : 0 ≤ U1_0 := Int.fdiv_nonneg (by omega) (by decide)
    have hv_nn : 0 ≤ v_hi := by
      dsimp [v_hi]; split_ifs with hV
      · have hV' := Bool.and_eq_true _ _ |>.mp hV
        exact divU_nonneg hr0 (of_decide_eq_true hV'.2)
      · exact le_rfl
    have hU1_nn : 0 ≤ U1 := by
      dsimp [U1]; split_ifs
      · exact le_min hU1_0_nn (u_nonneg hv_nn ht_hi_nn)
      · exact hU1_0_nn
    have hm_nn : 0 ≤ m_hi := by
      dsimp [m_hi]; split_ifs with hM
      · have hM' := Bool.and_eq_true _ _ |>.mp hM
        exact divU_nonneg (u_nonneg hr0 hr0) (of_decide_eq_true hM'.2)
      · exact le_rfl
    have hU2_nn : 0 ≤ U2 := by
      dsimp [U2]; split_ifs
      · exact le_min hU1_0_nn hm_nn
      · exact hU1_0_nn
    have ht1_nn : 0 ≤ t1 := le_min ht_hi_nn hh_hi_nn
    have hU3_0_nn : 0 ≤ U3_0 := add_nonneg hU1_nn (Int.fdiv_nonneg (by have := u_nonneg ht1_nn hY0; omega) (by decide))
    have hU3_1_nn : 0 ≤ U3_1 := by
      dsimp [U3_1]; split_ifs with hT0p
      · exact le_min hU3_0_nn (divU_nonneg (u_nonneg ht1_nn ht1_nn) hT0p)
      · exact hU3_0_nn
    have hU3_nn : 0 ≤ U3 := by
      dsimp [U3]; split_ifs with hll
      · have hll' := Bool.and_eq_true _ _ |>.mp hll
        have hl2p : 0 < l2 := of_decide_eq_true hll'.2
        exact le_min hU3_1_nn (divU_nonneg (u_nonneg (u_nonneg hB_nn hB_nn) honeML2_nn) (by omega))
      · exact hU3_1_nn
    have hjH_nn : 0 ≤ jH := by
      have hT_nn : 0 ≤ T_hi := u_nonneg hE0 honeML2_nn
      have hYY_nn : 0 ≤ u Y Y := u_nonneg hY0 hY0
      have hTZ_nn : 0 ≤ Int.fdiv (u T_hi (u Y Y) + 3) 4 :=
        Int.fdiv_nonneg (by have := u_nonneg hT_nn hYY_nn; omega) (by decide)
      have ht1Y_nn : 0 ≤ u t1 Y := u_nonneg ht1_nn hY0
      exact divU_nonneg (by omega) hdenH_pos
    have hj0_nn : 0 ≤ j0 := le_trans hjH_nn (le_max_left jH jD)
    have hc_hi_nn : 0 ≤ c_hi := by
      have h0 : 0 ≤ (c_hi : ℝ) / SR := le_trans hH.hc_nn hc_le
      have h1 := mul_nonneg h0 hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1; exact_mod_cast h1
    have hj1_nn : 0 ≤ j1 := by
      dsimp [j1]; split_ifs with hcnd
      · have hcnd' := Bool.and_eq_true _ _ |>.mp hcnd
        exact le_min hj0_nn (divU_nonneg hc_hi_nn (of_decide_eq_true hcnd'.2))
      · exact hj0_nn
    dsimp [j_hi]; split_ifs
    · exact le_min hj1_nn (add_nonneg (u_nonneg (by omega) (by omega))
        (mul_nonneg (by decide) (u_nonneg hg_hi_nn (by omega))))
    · exact hj1_nn
  -- Step 8: `P_* = z^2 + 2 z J_* + S_*^2 - 1/8 ≤ nom / SR`!
  let P_star : ℝ := hH.z ^ 2 + 2 * hH.z * hH.J_star + (tiltSStar hH) ^ 2 - 1 / 8
  have hP_le_nom : P_star ≤ (nom : ℝ) / SR := by
    have hz2 : hH.z ^ 2 ≤ ((u Y Y : Int) : ℝ) / SR :=
      (by nlinarith only [hH.hz_nn, hz_hi] : hH.z ^ 2 ≤ ((Y : ℝ) / SR) ^ 2).trans
        (by rw [sq]; exact le_u Y Y)
    have hzJ : hH.z * hH.J_star ≤ ((u Y j_hi : Int) : ℝ) / SR :=
      ((mul_le_mul_of_nonneg_left hJ_le hH.hz_nn).trans
        (mul_le_mul_of_nonneg_right hz_hi (div_nonneg (by exact_mod_cast hj_hi_nn) hS.le))).trans
        (le_u Y j_hi)
    have hS2 : (tiltSStar hH) ^ 2 ≤ ((u H_hi H_hi : Int) : ℝ) / SR :=
      (by nlinarith only [hS_star_nn, hS_star_le] : (tiltSStar hH) ^ 2 ≤ ((H_hi : ℝ) / SR) ^ 2).trans
        (by rw [sq]; exact le_u H_hi H_hi)
    have hnom_eq : (nom : ℝ) / SR = ((u Y Y : Int) : ℝ) / SR +
        2 * (((u Y j_hi : Int) : ℝ) / SR) + ((u H_hi H_hi : Int) : ℝ) / SR - 1 / 8 := by
      change ((u Y Y + 2 * u Y j_hi + u H_hi H_hi - 125000000000 : Int) : ℝ) / SR = _
      dsimp [SR, S]; push_cast; ring
    dsimp [P_star]; linarith only [hz2, hzJ, hS2, hnom_eq]
  -- Step 9: Mode 1 (Row 0 zero-limit shortcut) vs Mode 2 (general tilt `w.zi / 100`)!
  exact tiltModes_sound hrow_c hr0 hY0 hqI_nn hQ1I_nn hcRtI_nn hdzI_nn
    hH hw_hi hz_hi he_hi hqI_le_sqrt hsqrt_le_Q1 hP_le_nom hmodes

/-! ### 5. Structural tree and row soundness -/

theorem checkTree_sound {row : TiltRow} (hrow_g : 0 ≤ row.gMax) (hrow_c : 0 ≤ row.curve)
    (hH : TiltHyp row) :
    ∀ (t : TiltTree) (l r y Y e E : Int),
      0 ≤ l → r ≤ S → 0 ≤ y → Y ≤ S → 0 ≤ e →
      (l : ℝ) / SR ≤ hH.w → hH.w ≤ (r : ℝ) / SR →
      (y : ℝ) / SR ≤ hH.z → hH.z ≤ (Y : ℝ) / SR →
      (e : ℝ) / SR ≤ hH.ε → hH.ε ≤ (E : ℝ) / SR →
      checkTree row l r y Y e E t = true →
      ∃ r_tilt : ℝ, 0 ≤ r_tilt ∧ r_tilt ≤ 1 ∧ tiltIneq hH r_tilt
  | .leaf w, l, r, y, Y, e, E, hl, hr, hy, hY, he, hw1, hw2, hz1, hz2, he1, he2, hok =>
      leafOK_sound hrow_g hrow_c hl hr hy hY he hH hw1 hw2 hz1 hz2 he1 he2 hok
  | .wSplit t1 t2, l, r, y, Y, e, E, hl, hr, hy, hY, he, hw1, hw2, hz1, hz2, he1, he2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      let m := Int.fdiv (l + r) 2
      have hlr : l ≤ r := by
        have : (l : ℝ) / SR ≤ (r : ℝ) / SR := le_trans hw1 hw2
        exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
      have hlm : l ≤ m := by
        have h1 := Int.mul_fdiv_add_fmod (l + r) 2
        have h2 : Int.fmod (l + r) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
        omega
      have hmr : m ≤ r := by
        have h1 := Int.mul_fdiv_add_fmod (l + r) 2
        have h2 : 0 ≤ Int.fmod (l + r) 2 := Int.fmod_nonneg_of_pos _ (by decide)
        omega
      by_cases hwm : hH.w ≤ (m : ℝ) / SR
      · exact checkTree_sound hrow_g hrow_c hH t1 l m y Y e E hl (le_trans hmr hr) hy hY he
          hw1 hwm hz1 hz2 he1 he2 hok.1
      · exact checkTree_sound hrow_g hrow_c hH t2 m r y Y e E (le_trans hl hlm) hr hy hY he
          (le_of_not_ge hwm) hw2 hz1 hz2 he1 he2 hok.2
  | .zSplit t1 t2, l, r, y, Y, e, E, hl, hr, hy, hY, he, hw1, hw2, hz1, hz2, he1, he2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      let m := Int.fdiv (y + Y) 2
      have hyY : y ≤ Y := by
        have : (y : ℝ) / SR ≤ (Y : ℝ) / SR := le_trans hz1 hz2
        exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
      have hym : y ≤ m := by
        have h1 := Int.mul_fdiv_add_fmod (y + Y) 2
        have h2 : Int.fmod (y + Y) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
        omega
      have hmY : m ≤ Y := by
        have h1 := Int.mul_fdiv_add_fmod (y + Y) 2
        have h2 : 0 ≤ Int.fmod (y + Y) 2 := Int.fmod_nonneg_of_pos _ (by decide)
        omega
      by_cases hzm : hH.z ≤ (m : ℝ) / SR
      · exact checkTree_sound hrow_g hrow_c hH t1 l r y m e E hl hr hy (le_trans hmY hY) he
          hw1 hw2 hz1 hzm he1 he2 hok.1
      · exact checkTree_sound hrow_g hrow_c hH t2 l r m Y e E hl hr (le_trans hy hym) hY he
          hw1 hw2 (le_of_not_ge hzm) hz2 he1 he2 hok.2
  | .eSplit t1 t2, l, r, y, Y, e, E, hl, hr, hy, hY, he, hw1, hw2, hz1, hz2, he1, he2, hok => by
      simp only [checkTree, Bool.and_eq_true] at hok
      let m := Int.fdiv (e + E) 2
      have heE : e ≤ E := by
        have : (e : ℝ) / SR ≤ (E : ℝ) / SR := le_trans he1 he2
        exact_mod_cast (div_le_div_iff_of_pos_right SR_pos).mp this
      have hem : e ≤ m := by
        have h1 := Int.mul_fdiv_add_fmod (e + E) 2
        have h2 : Int.fmod (e + E) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
        omega
      have hmE : m ≤ E := by
        have h1 := Int.mul_fdiv_add_fmod (e + E) 2
        have h2 : 0 ≤ Int.fmod (e + E) 2 := Int.fmod_nonneg_of_pos _ (by decide)
        omega
      by_cases hem_r : hH.ε ≤ (m : ℝ) / SR
      · exact checkTree_sound hrow_g hrow_c hH t1 l r y Y e m hl hr hy hY he
          hw1 hw2 hz1 hz2 he1 hem_r hok.1
      · exact checkTree_sound hrow_g hrow_c hH t2 l r y Y m E hl hr hy hY (le_trans he hem)
          hw1 hw2 hz1 hz2 (le_of_not_ge hem_r) he2 hok.2

theorem checkTiltRow_sound {row : TiltRow} (hrow_g : 0 ≤ row.gMax) (hrow_c : 0 ≤ row.curve)
    {eLo eHi : Int} {t : TiltTree} (heLo : 0 ≤ eLo)
    (hok : checkTiltRow row eLo eHi t = true)
    (hH : TiltHyp row)
    (he1 : (eLo : ℝ) / 1000 ≤ hH.ε) (he2 : hH.ε ≤ (eHi : ℝ) / 1000) :
    ∃ r_tilt : ℝ, 0 ≤ r_tilt ∧ r_tilt ≤ 1 ∧ tiltIneq hH r_tilt := by
  have hS := SR_pos
  have hw1 : ((0 : Int) : ℝ) / SR ≤ hH.w := by simpa using hH.hw_pos.le
  have hw2 : hH.w ≤ (S : ℝ) / SR := by
    have : (S : ℝ) / SR = 1 := by field_simp [hS.ne']
    linarith [hH.hw_lt1]
  have hz1 : ((0 : Int) : ℝ) / SR ≤ hH.z := by simpa using hH.hz_nn
  have hz2 : hH.z ≤ (S : ℝ) / SR := by
    have : (S : ℝ) / SR = 1 := by field_simp [hS.ne']
    linarith [hH.hz_le1]
  have he1' : ((eLo * 1000000000 : Int) : ℝ) / SR ≤ hH.ε := by
    have : ((eLo * 1000000000 : Int) : ℝ) / SR = (eLo : ℝ) / 1000 := by
      dsimp [SR, S]; push_cast; ring
    linarith
  have he2' : hH.ε ≤ ((eHi * 1000000000 : Int) : ℝ) / SR := by
    have : ((eHi * 1000000000 : Int) : ℝ) / SR = (eHi : ℝ) / 1000 := by
      dsimp [SR, S]; push_cast; ring
    linarith
  exact checkTree_sound hrow_g hrow_c hH t 0 S 0 S (eLo * 1000000000) (eHi * 1000000000)
    le_rfl le_rfl le_rfl le_rfl (by omega) hw1 hw2 hz1 hz2 he1' he2' hok

#print axioms checkTiltRow_sound

end Qutrit.TiltSoundness
