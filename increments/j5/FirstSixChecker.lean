import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.VecNotation

/-! Pure integer/rational certificate checker and real-number soundness proof for
`a22886/low-dim-ASEP-APPT`, Lemma `lem:six-check` (`main.tex:2540-2578`,
`checks/first_six.py`).

Zero `native_decide`, zero `Lean.ofReduceBool`, zero divisions in the kernel checker.
Every `CertTree` leaf checks exact integer cross-multiplied Bernstein box bounds,
dominance against a rational `(1, i/16, j/16)` pure prefix test, or a piecewise-linear
concave minorant `H` from `(0, 0)` to `(9, -S)` with `∑ b_t^2 > 74/100` and
`∑ (7 b_t^2 / 4 - b_t^4) > 1195/1000`. -/
namespace Qutrit.FirstSix

open scoped BigOperators

/-! ### 1. Exact integer constants and certificate datatype -/

def N_grid : Int := 16384
def S_scale : Int := 10000000
def LCM_d : Int := 2520

def bernNum (v w vv ww : Int) : Fin 9 → Int
  | 0 => 2 * v * N_grid
  | 1 => 2 * v * N_grid + 2 * w * N_grid
  | 2 => 2 * v * N_grid + 2 * w * N_grid + v * w
  | 3 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww + v * w
  | 4 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww
  | 5 => 2 * v * N_grid - 2 * ww
  | 6 => 2 * v * N_grid - 2 * ww - 2 * vv
  | 7 => -2 * ww - 2 * vv
  | 8 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww - 2 * vv

def bernDen (vv ww : Int) : Int := 4 * N_grid * N_grid + 2 * (vv + ww)

def bernIdx (k : Nat) (alt : Bool) : Fin 9 :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => if alt then 8 else 5
  | 6 => 6
  | 7 => 7
  | _ => 0

def bernLoAt (a A b B : Int) (idx : Fin 9) (lo : Int) : Bool :=
  let checkPair (v vv w ww : Int) : Bool :=
    lo * bernDen vv ww ≤ S_scale * bernNum v w vv ww idx
  let checkW (v vv : Int) : Bool :=
    checkPair v vv (2 * b) (2 * b * b) &&
    checkPair v vv (b + B) (2 * b * B) &&
    checkPair v vv (2 * B) (2 * B * B)
  checkW (2 * a) (2 * a * a) &&
  checkW (a + A) (2 * a * A) &&
  checkW (2 * A) (2 * A * A)

def bernHiAt (a A b B : Int) (idx : Fin 9) (hi : Int) : Bool :=
  let checkPair (v vv w ww : Int) : Bool :=
    S_scale * bernNum v w vv ww idx ≤ hi * bernDen vv ww
  let checkW (v vv : Int) : Bool :=
    checkPair v vv (2 * b) (2 * b * b) &&
    checkPair v vv (b + B) (2 * b * B) &&
    checkPair v vv (2 * B) (2 * B * B)
  checkW (2 * a) (2 * a * a) &&
  checkW (a + A) (2 * a * A) &&
  checkW (2 * A) (2 * A * A)

def bernLoOk (a A b B : Int) (k : Nat) (lo : Int) (alt : Bool) : Bool :=
  k < 8 && bernLoAt a A b B (bernIdx k alt) lo

def bernHiOk (a A b B : Int) (k : Nat) (hi : Int) : Bool :=
  if k == 5 then
    bernHiAt a A b B 5 hi && bernHiAt a A b B 8 hi
  else
    k < 8 && bernHiAt a A b B (bernIdx k false) hi

def refDen (i j : Int) : Int := 256 + i * i + j * j

def refNum (i j : Int) (k : Nat) : Int :=
  let p := 16 * i
  let q := 16 * (i + j)
  let h := i * j
  let z := q - j * j
  match k with
  | 0 => p
  | 1 => q
  | 2 => q + h
  | 3 => z + h
  | 4 => z
  | 5 => max (p - j * j) (z - i * i)
  | 6 => p - j * j - i * i
  | 7 => -j * j - i * i
  | _ => 0

def checkDomList (a A b B : Int) (G : List Nat) (i j : Nat) (his : List Int) : Bool :=
  (j ≤ i) && (i ≤ 16) &&
  match G, his with
  | [], [] => true
  | k :: ks, hk :: hks =>
    (1 ≤ k && k ≤ 8) &&
    bernHiOk a A b B (k - 1) hk &&
    (hk * refDen i j < S_scale * refNum i j (k - 1)) &&
    checkDomList a A b B ks i j hks
  | _, _ => false

inductive VertJust
  | gap (k : Nat) (alt1 alt2 : Bool)
  | three (alt1 alt2 : Bool) (f0 : Int)
  deriving Repr

def checkVert (two : Bool) (G : List Nat) (a A b B c C e E : Int)
    (i : Nat) (y : Int) (just : VertJust) : Bool :=
  match just with
  | .gap k alt1 alt2 =>
    (k + 1 ∈ G) &&
    ((i == k + 1) || (i == 4 && 3 ≤ k)) &&
    bernLoOk a A b B k y alt1 &&
    (if two then bernLoOk c C e E k y alt2 else true)
  | .three alt1 alt2 f0 =>
    (1 ∈ G) &&
    (i == 4 || i == 6) &&
    (395 * S_scale ≤ 1000 * f0) &&
    (2 * f0 ≤ S_scale) &&
    bernLoOk a A b B 0 f0 alt1 &&
    (if two then bernLoOk c C e E 0 f0 alt2 else true) &&
    (10 * S_scale * (y + S_scale - 3 * f0) ≤ -22 * (S_scale - 2 * f0) * (S_scale - 2 * f0))

def checkVerts (two : Bool) (G : List Nat) (a A b B c C e E : Int)
    (verts : List (Nat × Int × VertJust)) : Bool :=
  verts.all fun (i, y, just) => checkVert two G a A b B c C e E i y just

def hullAux : Nat → Int → Int → Int → List (Nat × Int) → Int → Int → Bool
  | j, u, pdy, pdx, [], ts, fs =>
    let i := 9
    let v := -S_scale
    let d : Int := i - j
    let dv := v - u
    let q := LCM_d / d
    let sq := dv * dv
    (j < i) &&
    (pdy * d ≥ dv * pdx) &&
    (2 * dv.natAbs ≤ d.toNat * S_scale.toNat) &&
    let ts' := ts + q * sq
    let fs' := fs + q * q * q * sq * (7 * d * d * S_scale * S_scale - 4 * sq)
    (74 * LCM_d * S_scale * S_scale < 100 * ts') &&
    (1195 * 4 * LCM_d * LCM_d * LCM_d * S_scale * S_scale * S_scale * S_scale < 1000 * fs')
  | j, u, pdy, pdx, (i, v) :: rest, ts, fs =>
    let d : Int := i - j
    let dv := v - u
    let q := LCM_d / d
    let sq := dv * dv
    (j < i) &&
    (i < 9) &&
    (pdy * d ≥ dv * pdx) &&
    (2 * dv.natAbs ≤ d.toNat * S_scale.toNat) &&
    hullAux i v dv d rest (ts + q * sq)
      (fs + q * q * q * sq * (7 * d * d * S_scale * S_scale - 4 * sq))

def checkHull : List (Nat × Int) → Bool
  | [] =>
    let d : Int := 9
    let dv : Int := -S_scale
    let q : Int := 280
    let sq := dv * dv
    let ts' := q * sq
    let fs' := q * q * q * sq * (7 * d * d * S_scale * S_scale - 4 * sq)
    (2 * dv.natAbs ≤ d.toNat * S_scale.toNat) &&
    (74 * LCM_d * S_scale * S_scale < 100 * ts') &&
    (1195 * 4 * LCM_d * LCM_d * LCM_d * S_scale * S_scale * S_scale * S_scale < 1000 * fs')
  | (i, v) :: rest =>
    let d : Int := i
    let dv := v
    let q := LCM_d / d
    let sq := dv * dv
    (0 < i) && (i < 9) &&
    (2 * dv.natAbs ≤ d.toNat * S_scale.toNat) &&
    hullAux i v dv d rest (q * sq)
      (q * q * q * sq * (7 * d * d * S_scale * S_scale - 4 * sq))

def tightenOk (two : Bool) (a' A b B' c C b' e' E' : Int) : Bool :=
  if two then
    (b ≤ b') &&
    (b' * N_grid ≤ max (b * N_grid) (a' * a')) &&
    (0 ≤ e') &&
    (e' * N_grid ≤ max 0 (2 * a' * c - B' * N_grid)) &&
    (e' ≤ E') &&
    (C ≤ E' || C * C ≤ E' * N_grid || 2 * A * C - b' * N_grid ≤ E' * N_grid)
  else
    (b' == b) && (e' == 0) && (E' == C)

def geomDead (two : Bool) (G : List Nat) (a b c h : Int) : Bool :=
  let A := a + h
  let B := b + h
  let C := c + h
  if A < b || 100 * (A * A + B * B) < 66 * N_grid * N_grid then true
  else
    let a' := max a b
    let B' := min B A
    if !two then
      A * (A + B') < N_grid * N_grid && (G.getLast? != some 6 || B' * N_grid < a' * a')
    else
      if B' * N_grid < a' * a' || 2 * C * C < N_grid * N_grid then true
      else
        let lowW := 2 * a' * c - B' * N_grid
        let maxB := max (b * N_grid) (a' * a')
        let hiW := min (C * N_grid) (min (C * C) (2 * A * C - maxB))
        (lowW > hiW) || (C * (C * N_grid + hiW) < N_grid * N_grid * N_grid)

inductive CertTree
  | geom
  | dom1 (b' e' E' : Int) (i j : Nat) (his : List Int)
  | dom2 (b' e' E' : Int) (i j : Nat) (his : List Int)
  | prove (b' e' E' : Int) (verts : List (Nat × Int × VertJust))
  | split4 (t00 t01 t10 t11 : CertTree)
  | split8 (t000 t001 t010 t011 t100 t101 t110 t111 : CertTree)
  deriving Repr

def checkTree (two : Bool) (G : List Nat) (a b c h : Int) : CertTree → Bool
  | .geom => geomDead two G a b c h
  | .dom1 b' e' E' i j his =>
    let A := a + h; let B := b + h; let C := c + h
    let a' := max a b; let B' := min B A
    (0 ≤ h) && (a' ≤ A) && (b' ≤ B') &&
    tightenOk two a' A b B' c C b' e' E' &&
    checkDomList a' A b' B' G i j his
  | .dom2 b' e' E' i j his =>
    let A := a + h; let B := b + h; let C := c + h
    let a' := max a b; let B' := min B A
    two && (0 ≤ h) && (a' ≤ A) && (b' ≤ B') && (c ≤ C) && (e' ≤ E') &&
    tightenOk true a' A b B' c C b' e' E' &&
    checkDomList c C e' E' G i j his
  | .prove b' e' E' verts =>
    let A := a + h; let B := b + h; let C := c + h
    let a' := max a b; let B' := min B A
    (0 ≤ h) && (a' ≤ A) && (b' ≤ B') && (if two then c ≤ C && e' ≤ E' else true) &&
    tightenOk two a' A b B' c C b' e' E' &&
    checkVerts two G a' A b' B' c C e' E' verts &&
    checkHull (verts.map fun (i, y, _) => (i, y))
  | .split4 t00 t01 t10 t11 =>
    let m := h / 2
    (!two) && (2 * m == h) && (0 < h) &&
    checkTree false G a b 0 m t00 &&
    checkTree false G a (b + m) 0 m t01 &&
    checkTree false G (a + m) b 0 m t10 &&
    checkTree false G (a + m) (b + m) 0 m t11
  | .split8 t000 t001 t010 t011 t100 t101 t110 t111 =>
    let m := h / 2
    two && (2 * m == h) && (0 < h) &&
    checkTree true G a b c m t000 &&
    checkTree true G a b (c + m) m t001 &&
    checkTree true G a (b + m) c m t010 &&
    checkTree true G a (b + m) (c + m) m t011 &&
    checkTree true G (a + m) b c m t100 &&
    checkTree true G (a + m) b (c + m) m t101 &&
    checkTree true G (a + m) (b + m) c m t110 &&
    checkTree true G (a + m) (b + m) (c + m) m t111

def checkProfile (two : Bool) (G : List Nat) (t : CertTree) : Bool :=
  (G.length ≥ 1) && (G.all fun k => 1 ≤ k && k ≤ 6) &&
  checkTree two G 0 0 0 N_grid t

/-! ### 2. Real-number definitions matching `a22886` `lem:six-check` -/

/-- The 8 pure prefix values `F_1(v,w), ..., F_8(v,w)` of `eq:pure`. -/
noncomputable def prefixF (v w : ℝ) : Nat → ℝ
  | 0 => v / (1 + v ^ 2 + w ^ 2)
  | 1 => (v + w) / (1 + v ^ 2 + w ^ 2)
  | 2 => (v + w + v * w) / (1 + v ^ 2 + w ^ 2)
  | 3 => (v + w - w ^ 2 + v * w) / (1 + v ^ 2 + w ^ 2)
  | 4 => (v + w - w ^ 2) / (1 + v ^ 2 + w ^ 2)
  | 5 => max ((v - w ^ 2) / (1 + v ^ 2 + w ^ 2)) ((v + w - v ^ 2 - w ^ 2) / (1 + v ^ 2 + w ^ 2))
  | 6 => (v - w ^ 2 - v ^ 2) / (1 + v ^ 2 + w ^ 2)
  | 7 => (-w ^ 2 - v ^ 2) / (1 + v ^ 2 + w ^ 2)
  | _ => 0

/-- Negative partial sums `N_j = -∑_{i < j} u_i` for ascending `u : Fin 9 → ℝ`. -/
def negPref (u : Fin 9 → ℝ) (j : Nat) : ℝ :=
  -∑ i : Fin 9, if i.val < j then u i else 0

/-- Contact hypothesis on `u` (ascending, trace-1, `-1/2 ≤ u 0`, `|u_i| ≤ 0.603`, `u_4 ≥ 0`,
and `lem:three` at `n ≥ 0.395`). -/
structure ContactVec (u : Fin 9 → ℝ) : Prop where
  mono : Monotone u
  sum_one : ∑ i : Fin 9, u i = 1
  first_ge : -1 / 2 ≤ u 0
  abs_le : ∀ i : Fin 9, |u i| ≤ 603 / 1000
  fifth_nn : 0 ≤ u 4
  three_395 : 395 / 1000 ≤ -u 0 →
    3 * (-u 0) - (22 / 10) * (1 - 2 * (-u 0)) ^ 2 ≤ u 6 + u 7 + u 8

/-- A pure triple `(1, v, w)` is not strictly dominated at all gaps in `G` by any
ordered grid triple `(1, i/16, j/16)`. -/
def NoDom (G : List Nat) (v w : ℝ) : Prop :=
  ∀ i j : Nat, j ≤ i → i ≤ 16 →
    ∃ k ∈ G, prefixF ((i : ℝ) / 16) ((j : ℝ) / 16) (k - 1) ≤ prefixF v w (k - 1)

/-- Full hypothesis of `lem:six-check` for profile `(two, G)` and vector `u`. -/
def SixHypothesis (two : Bool) (G : List Nat) (u : Fin 9 → ℝ) : Prop :=
  ContactVec u ∧
  if !two then
    ∃ v w : ℝ,
      0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧
      66 / 100 ≤ v ^ 2 + w ^ 2 ∧
      (1 ≤ v * (v + w) ∨ (G.getLast? = some 6 ∧ v ^ 2 ≤ w)) ∧
      NoDom G v w ∧
      (∀ k ∈ G, prefixF v w (k - 1) ≤ negPref u k)
  else
    ∃ v w V W : ℝ,
      0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧
      0 ≤ W ∧ W ≤ V ∧ V ≤ 1 ∧
      66 / 100 ≤ v ^ 2 + w ^ 2 ∧
      66 / 100 ≤ V ^ 2 + W ^ 2 ∧
      v ^ 2 ≤ w ∧ W ≤ V ^ 2 ∧ W = 2 * v * V - w ∧ 1 ≤ V * (V + W) ∧
      NoDom G v w ∧ NoDom G V W ∧
      (∀ k ∈ G, min (prefixF v w (k - 1)) (prefixF V W (k - 1)) ≤ negPref u k)

/-- Target conclusion `eq:six-check` of `lem:six-check`. -/
def SixGoal (u : Fin 9 → ℝ) : Prop :=
  74 / 100 < ∑ i : Fin 9, u i ^ 2 ∧
  1195 / 1000 < 7 * (∑ i : Fin 9, u i ^ 2) / 4 - ∑ i : Fin 9, u i ^ 4

/-! ### 3. Bernstein basis soundness (over `ℝ`) -/

private noncomputable def bernBasis (t : ℝ) : Fin 3 → ℝ
  | 0 => (1 - t) ^ 2
  | 1 => 2 * t * (1 - t)
  | 2 => t ^ 2

private lemma bernBasis_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Fin 3) :
    0 ≤ bernBasis t p := by
  fin_cases p <;> dsimp [bernBasis]
  · positivity
  · exact mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr ht1)
  · positivity

private lemma bernBasis_sum (t : ℝ) : ∑ p : Fin 3, bernBasis t p = 1 := by
  simp [Fin.sum_univ_three, bernBasis]; ring

private lemma bernBasis_lin (a A t : ℝ) :
    let vs : Fin 3 → ℝ := ![2 * a, a + A, 2 * A]
    ∑ p : Fin 3, bernBasis t p * vs p = 2 * ((1 - t) * a + t * A) := by
  simp [Fin.sum_univ_three, bernBasis]; ring

private lemma bernBasis_sq (a A t : ℝ) :
    let vvs : Fin 3 → ℝ := ![2 * a ^ 2, 2 * a * A, 2 * A ^ 2]
    ∑ p : Fin 3, bernBasis t p * vvs p = 2 * ((1 - t) * a + t * A) ^ 2 := by
  simp [Fin.sum_univ_three, bernBasis]; ring

private noncomputable def bernNumR (v w vv ww : ℝ) : Fin 9 → ℝ
  | 0 => 2 * v * N_grid
  | 1 => 2 * v * N_grid + 2 * w * N_grid
  | 2 => 2 * v * N_grid + 2 * w * N_grid + v * w
  | 3 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww + v * w
  | 4 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww
  | 5 => 2 * v * N_grid - 2 * ww
  | 6 => 2 * v * N_grid - 2 * ww - 2 * vv
  | 7 => -2 * ww - 2 * vv
  | 8 => 2 * v * N_grid + 2 * w * N_grid - 2 * ww - 2 * vv

private noncomputable def bernDenR (vv ww : ℝ) : ℝ := 4 * (N_grid : ℝ) ^ 2 + 2 * (vv + ww)

private lemma bernNum_cast (v w vv ww : Int) (idx : Fin 9) :
    (bernNum v w vv ww idx : ℝ) = bernNumR v w vv ww idx := by
  fin_cases idx <;> simp [bernNum, bernNumR]

private lemma bernDen_cast (vv ww : Int) :
    (bernDen vv ww : ℝ) = bernDenR vv ww := by
  simp [bernDen, bernDenR]; ring

private noncomputable def bernRaw (v w : ℝ) : Fin 9 → ℝ
  | 0 => v
  | 1 => v + w
  | 2 => v + w + v * w
  | 3 => v + w - w ^ 2 + v * w
  | 4 => v + w - w ^ 2
  | 5 => v - w ^ 2
  | 6 => v - w ^ 2 - v ^ 2
  | 7 => -w ^ 2 - v ^ 2
  | 8 => v + w - w ^ 2 - v ^ 2

private lemma bern_mix_den (a A b B t s : ℝ) :
    let vvs : Fin 3 → ℝ := ![2 * a ^ 2, 2 * a * A, 2 * A ^ 2]
    let wws : Fin 3 → ℝ := ![2 * b ^ 2, 2 * b * B, 2 * B ^ 2]
    let vr := ((1 - t) * a + t * A) / N_grid
    let wr := ((1 - s) * b + s * B) / N_grid
    ∑ p : Fin 3, ∑ q : Fin 3, bernBasis t p * bernBasis s q * bernDenR (vvs p) (wws q) =
      4 * (N_grid : ℝ) ^ 2 * (1 + vr ^ 2 + wr ^ 2) := by
  intro vvs wws vr wr
  have hN : (N_grid : ℝ) ≠ 0 := by norm_num [N_grid]
  simp only [bernDenR, Fin.sum_univ_three, bernBasis, vvs, wws,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, vr, wr]
  field_simp [hN]; ring

private lemma bern_mix_num (a A b B t s : ℝ) (idx : Fin 9) :
    let vs : Fin 3 → ℝ := ![2 * a, a + A, 2 * A]
    let vvs : Fin 3 → ℝ := ![2 * a ^ 2, 2 * a * A, 2 * A ^ 2]
    let ws : Fin 3 → ℝ := ![2 * b, b + B, 2 * B]
    let wws : Fin 3 → ℝ := ![2 * b ^ 2, 2 * b * B, 2 * B ^ 2]
    let vr := ((1 - t) * a + t * A) / N_grid
    let wr := ((1 - s) * b + s * B) / N_grid
    ∑ p : Fin 3, ∑ q : Fin 3, bernBasis t p * bernBasis s q *
        bernNumR (vs p) (ws q) (vvs p) (wws q) idx =
      4 * (N_grid : ℝ) ^ 2 * bernRaw vr wr idx := by
  intro vs vvs ws wws vr wr
  have hN : (N_grid : ℝ) ≠ 0 := by norm_num [N_grid]
  fin_cases idx <;>
    (simp only [bernNumR, bernRaw, Fin.sum_univ_three, bernBasis, vs, vvs, ws, wws,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
       Matrix.head_cons, vr, wr]
     field_simp [hN]; ring)

private lemma exists_mix {a A x : ℝ} (hlo : a ≤ x) (hhi : x ≤ A) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * A := by
  rcases hlo.eq_or_lt with rfl | hlt
  · exact ⟨0, le_rfl, zero_le_one, by ring⟩
  · have hpos : 0 < A - a := by linarith
    refine ⟨(x - a) / (A - a), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp [hpos.ne']; ring

private lemma bernLoAt_sound {a A b B lo : Int} {idx : Fin 9} {v w : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    (hok : bernLoAt a A b B idx lo = true) :
    (lo : ℝ) / S_scale ≤ bernRaw v w idx / (1 + v ^ 2 + w ^ 2) := by
  have hNpos : (0 : ℝ) < N_grid := by norm_num [N_grid]
  have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
  obtain ⟨t, ht0, ht1, hvt⟩ := exists_mix (a := (a : ℝ)) (A := (A : ℝ)) (x := v * N_grid)
    ((div_le_iff₀ hNpos).mp hv0) ((le_div_iff₀ hNpos).mp hv1)
  obtain ⟨s, hs0, hs1, hws⟩ := exists_mix (a := (b : ℝ)) (A := (B : ℝ)) (x := w * N_grid)
    ((div_le_iff₀ hNpos).mp hw0) ((le_div_iff₀ hNpos).mp hw1)
  have hvr : ((1 - t) * a + t * A) / N_grid = v := by rw [← hvt]; field_simp [hNpos.ne']
  have hwr : ((1 - s) * b + s * B) / N_grid = w := by rw [← hws]; field_simp [hNpos.ne']
  let vs : Fin 3 → ℝ := ![2 * a, a + A, 2 * A]
  let vvs : Fin 3 → ℝ := ![2 * a ^ 2, 2 * a * A, 2 * A ^ 2]
  let ws : Fin 3 → ℝ := ![2 * b, b + B, 2 * B]
  let wws : Fin 3 → ℝ := ![2 * b ^ 2, 2 * b * B, 2 * B ^ 2]
  have hgrid : ∀ p q : Fin 3,
      (lo : ℝ) * bernDenR (vvs p) (wws q) ≤
      (S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx := by
    simp only [bernLoAt, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨h00, h01⟩, h02⟩, ⟨⟨h10, h11⟩, h12⟩⟩, ⟨⟨h20, h21⟩, h22⟩⟩
    have hstep (x y xx yy : Int)
        (h : lo * bernDen xx yy ≤ S_scale * bernNum x y xx yy idx) :
        (lo : ℝ) * bernDenR xx yy ≤ (S_scale : ℝ) * bernNumR x y xx yy idx := by
      rw [← bernDen_cast, ← bernNum_cast]; exact_mod_cast h
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp only [vs, vvs, ws, wws, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
    · simpa [sq, mul_assoc] using hstep (2 * a) (2 * b) (2 * a * a) (2 * b * b) h00
    · simpa [sq, mul_assoc] using hstep (2 * a) (b + B) (2 * a * a) (2 * b * B) h01
    · simpa [sq, mul_assoc] using hstep (2 * a) (2 * B) (2 * a * a) (2 * B * B) h02
    · simpa [sq, mul_assoc] using hstep (a + A) (2 * b) (2 * a * A) (2 * b * b) h10
    · simpa [sq, mul_assoc] using hstep (a + A) (b + B) (2 * a * A) (2 * b * B) h11
    · simpa [sq, mul_assoc] using hstep (a + A) (2 * B) (2 * a * A) (2 * B * B) h12
    · simpa [sq, mul_assoc] using hstep (2 * A) (2 * b) (2 * A * A) (2 * b * b) h20
    · simpa [sq, mul_assoc] using hstep (2 * A) (b + B) (2 * A * A) (2 * b * B) h21
    · simpa [sq, mul_assoc] using hstep (2 * A) (2 * B) (2 * A * A) (2 * B * B) h22
  have hsum_le :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((lo : ℝ) * bernDenR (vvs p) (wws q)) ≤
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hgrid p q)
        (mul_nonneg (bernBasis_nonneg ht0 ht1 p) (bernBasis_nonneg hs0 hs1 q))
  have hlhs :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((lo : ℝ) * bernDenR (vvs p) (wws q)) =
      (lo : ℝ) * (4 * (N_grid : ℝ) ^ 2 * (1 + v ^ 2 + w ^ 2)) := by
    have := bern_mix_den (a : ℝ) A b B t s
    rw [hvr, hwr] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  have hrhs :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx) =
      (S_scale : ℝ) * (4 * (N_grid : ℝ) ^ 2 * bernRaw v w idx) := by
    have := bern_mix_num (a : ℝ) A b B t s idx
    rw [hvr, hwr] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  rw [hlhs, hrhs] at hsum_le
  have hDpos : 0 < 1 + v ^ 2 + w ^ 2 := by positivity
  have h4Npos : 0 < 4 * (N_grid : ℝ) ^ 2 := by positivity
  have hred : (lo : ℝ) * (1 + v ^ 2 + w ^ 2) ≤ (S_scale : ℝ) * bernRaw v w idx :=
    le_of_mul_le_mul_left (by linarith only [hsum_le]) h4Npos
  rw [div_le_div_iff₀ hSpos hDpos]; linarith only [hred]

private lemma bernHiAt_sound {a A b B hi : Int} {idx : Fin 9} {v w : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    (hok : bernHiAt a A b B idx hi = true) :
    bernRaw v w idx / (1 + v ^ 2 + w ^ 2) ≤ (hi : ℝ) / S_scale := by
  have hNpos : (0 : ℝ) < N_grid := by norm_num [N_grid]
  have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
  obtain ⟨t, ht0, ht1, hvt⟩ := exists_mix (a := (a : ℝ)) (A := (A : ℝ)) (x := v * N_grid)
    ((div_le_iff₀ hNpos).mp hv0) ((le_div_iff₀ hNpos).mp hv1)
  obtain ⟨s, hs0, hs1, hws⟩ := exists_mix (a := (b : ℝ)) (A := (B : ℝ)) (x := w * N_grid)
    ((div_le_iff₀ hNpos).mp hw0) ((le_div_iff₀ hNpos).mp hw1)
  have hvr : ((1 - t) * a + t * A) / N_grid = v := by rw [← hvt]; field_simp [hNpos.ne']
  have hwr : ((1 - s) * b + s * B) / N_grid = w := by rw [← hws]; field_simp [hNpos.ne']
  let vs : Fin 3 → ℝ := ![2 * a, a + A, 2 * A]
  let vvs : Fin 3 → ℝ := ![2 * a ^ 2, 2 * a * A, 2 * A ^ 2]
  let ws : Fin 3 → ℝ := ![2 * b, b + B, 2 * B]
  let wws : Fin 3 → ℝ := ![2 * b ^ 2, 2 * b * B, 2 * B ^ 2]
  have hgrid : ∀ p q : Fin 3,
      (S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx ≤
      (hi : ℝ) * bernDenR (vvs p) (wws q) := by
    simp only [bernHiAt, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨h00, h01⟩, h02⟩, ⟨⟨h10, h11⟩, h12⟩⟩, ⟨⟨h20, h21⟩, h22⟩⟩
    have hstep (x y xx yy : Int)
        (h : S_scale * bernNum x y xx yy idx ≤ hi * bernDen xx yy) :
        (S_scale : ℝ) * bernNumR x y xx yy idx ≤ (hi : ℝ) * bernDenR xx yy := by
      rw [← bernDen_cast, ← bernNum_cast]; exact_mod_cast h
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp only [vs, vvs, ws, wws, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
    · simpa [sq, mul_assoc] using hstep (2 * a) (2 * b) (2 * a * a) (2 * b * b) h00
    · simpa [sq, mul_assoc] using hstep (2 * a) (b + B) (2 * a * a) (2 * b * B) h01
    · simpa [sq, mul_assoc] using hstep (2 * a) (2 * B) (2 * a * a) (2 * B * B) h02
    · simpa [sq, mul_assoc] using hstep (a + A) (2 * b) (2 * a * A) (2 * b * b) h10
    · simpa [sq, mul_assoc] using hstep (a + A) (b + B) (2 * a * A) (2 * b * B) h11
    · simpa [sq, mul_assoc] using hstep (a + A) (2 * B) (2 * a * A) (2 * B * B) h12
    · simpa [sq, mul_assoc] using hstep (2 * A) (2 * b) (2 * A * A) (2 * b * b) h20
    · simpa [sq, mul_assoc] using hstep (2 * A) (b + B) (2 * A * A) (2 * b * B) h21
    · simpa [sq, mul_assoc] using hstep (2 * A) (2 * B) (2 * A * A) (2 * B * B) h22
  have hsum_le :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx) ≤
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((hi : ℝ) * bernDenR (vvs p) (wws q)) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hgrid p q)
        (mul_nonneg (bernBasis_nonneg ht0 ht1 p) (bernBasis_nonneg hs0 hs1 q))
  have hrhs :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((hi : ℝ) * bernDenR (vvs p) (wws q)) =
      (hi : ℝ) * (4 * (N_grid : ℝ) ^ 2 * (1 + v ^ 2 + w ^ 2)) := by
    have := bern_mix_den (a : ℝ) A b B t s
    rw [hvr, hwr] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  have hlhs :
      ∑ p : Fin 3, ∑ q : Fin 3,
        bernBasis t p * bernBasis s q * ((S_scale : ℝ) * bernNumR (vs p) (ws q) (vvs p) (wws q) idx) =
      (S_scale : ℝ) * (4 * (N_grid : ℝ) ^ 2 * bernRaw v w idx) := by
    have := bern_mix_num (a : ℝ) A b B t s idx
    rw [hvr, hwr] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  rw [hlhs, hrhs] at hsum_le
  have hDpos : 0 < 1 + v ^ 2 + w ^ 2 := by positivity
  have h4Npos : 0 < 4 * (N_grid : ℝ) ^ 2 := by positivity
  have hred : (S_scale : ℝ) * bernRaw v w idx ≤ (hi : ℝ) * (1 + v ^ 2 + w ^ 2) :=
    le_of_mul_le_mul_left (by linarith only [hsum_le]) h4Npos
  rw [div_le_div_iff₀ hDpos hSpos]; linarith only [hred]

private lemma bernLoOk_sound {a A b B lo : Int} {k : Nat} {alt : Bool} {v w : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    (hok : bernLoOk a A b B k lo alt = true) :
    (lo : ℝ) / S_scale ≤ prefixF v w k := by
  simp only [bernLoOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h := bernLoAt_sound hv0 hv1 hw0 hw1 hok.2
  have hk := hok.1
  match k with
  | 0 => exact h
  | 1 => exact h
  | 2 => exact h
  | 3 => exact h
  | 4 => exact h
  | 5 =>
    cases alt
    · exact h.trans (le_max_left _ _)
    · dsimp only [bernIdx, bernRaw, prefixF] at h ⊢
      rw [show v + w - v ^ 2 - w ^ 2 = v + w - w ^ 2 - v ^ 2 by ring]
      exact h.trans (le_max_right _ _)
  | 6 => exact h
  | 7 => exact h
  | n + 8 => omega

private lemma bernHiOk_sound {a A b B hi : Int} {k : Nat} {v w : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    (hok : bernHiOk a A b B k hi = true) :
    prefixF v w k ≤ (hi : ℝ) / S_scale := by
  unfold bernHiOk at hok
  by_cases h5 : k = 5
  · subst h5
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    refine max_le (bernHiAt_sound hv0 hv1 hw0 hw1 hok.1) ?_
    have h8 := bernHiAt_sound hv0 hv1 hw0 hw1 hok.2
    dsimp only [bernRaw, prefixF] at h8 ⊢
    rw [show v + w - v ^ 2 - w ^ 2 = v + w - w ^ 2 - v ^ 2 by ring]
    exact h8
  · rw [if_neg (by simpa using h5)] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have h := bernHiAt_sound hv0 hv1 hw0 hw1 hok.2
    have hk := hok.1
    match k with
    | 0 => exact h
    | 1 => exact h
    | 2 => exact h
    | 3 => exact h
    | 4 => exact h
    | 5 => exact (h5 rfl).elim
    | 6 => exact h
    | 7 => exact h
    | n + 8 => omega

private lemma ref_ratio_eq (i j : Nat) (k : Nat) (hk : k < 8) :
    (refNum i j k : ℝ) / (refDen i j : ℝ) = prefixF ((i : ℝ) / 16) ((j : ℝ) / 16) k := by
  have hden : (refDen i j : ℝ) = 256 * (1 + ((i : ℝ) / 16) ^ 2 + ((j : ℝ) / 16) ^ 2) := by
    simp [refDen]; ring
  have hd_pos : 0 < 1 + ((i : ℝ) / 16) ^ 2 + ((j : ℝ) / 16) ^ 2 := by positivity
  match k with
  | 0 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 1 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 2 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 3 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 4 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 5 =>
    rw [hden]; simp [refNum, prefixF, Int.cast_max]
    rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ 256 * (1 + ((i : ℝ) / 16) ^ 2 + ((j : ℝ) / 16) ^ 2))]
    congr 1 <;> (field_simp [hd_pos.ne']; ring)
  | 6 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | 7 => rw [hden]; simp [refNum, prefixF]; field_simp [hd_pos.ne']; ring
  | n + 8 => omega

private lemma checkDomList_aux {a A b B : Int} {v w : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    {G : List Nat} {i j : Nat} {his : List Int}
    (hok : checkDomList a A b B G i j his = true) :
    j ≤ i ∧ i ≤ 16 ∧
    ∀ k ∈ G, prefixF v w (k - 1) < prefixF ((i : ℝ) / 16) ((j : ℝ) / 16) (k - 1) := by
  induction G generalizing his with
  | nil =>
    cases his with
    | nil =>
      simp only [checkDomList, Bool.and_eq_true, decide_eq_true_eq, and_true] at hok
      exact ⟨hok.1, hok.2, fun _ h => by cases h⟩
    | cons _ _ => simp [checkDomList] at hok
  | cons k ks ih =>
    cases his with
    | nil => simp [checkDomList] at hok
    | cons hk hks =>
      simp only [checkDomList, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hji, hi16⟩, ⟨⟨⟨hk1, hk8⟩, hhi⟩, hlt⟩, hrest⟩
      have hsub : k - 1 < 8 := by omega
      have hrec := ih (his := hks) hrest
      refine ⟨hji, hi16, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have h1 := bernHiOk_sound hv0 hv1 hw0 hw1 hhi
        have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
        have hDpos : (0 : ℝ) < refDen i j := by
          simp only [refDen]; positivity
        have hlt_r : (hk : ℝ) * (refDen i j : ℝ) < (S_scale : ℝ) * (refNum i j (m - 1) : ℝ) := by
          exact_mod_cast hlt
        have h2 : (hk : ℝ) / S_scale < (refNum i j (m - 1) : ℝ) / (refDen i j : ℝ) :=
          (div_lt_div_iff₀ hSpos hDpos).mpr (by linarith only [hlt_r])
        rw [ref_ratio_eq i j (m - 1) hsub] at h2
        exact h1.trans_lt h2
      · exact hrec.2.2 m hm'

/-! ### 4. Concave hull & summation-by-parts soundness -/

private lemma negPref_zero (u : Fin 9 → ℝ) : negPref u 0 = 0 := by
  simp [negPref]

private lemma negPref_nine {u : Fin 9 → ℝ} (hsum : ∑ i : Fin 9, u i = 1) :
    negPref u 9 = -1 := by
  simp [negPref, hsum]

private lemma negPref_step (u : Fin 9 → ℝ) (i : Fin 9) :
    negPref u i.val - negPref u (i.val + 1) = u i := by
  simp only [negPref, neg_sub_neg]
  have heq : (∑ k : Fin 9, if k.val < i.val + 1 then u k else 0) =
      (∑ k : Fin 9, if k.val < i.val then u k else 0) + u i := by
    rw [show u i = ∑ k : Fin 9, if k = i then u k else 0 by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hlt : k.val < i.val
    · have h1 : k.val < i.val + 1 := by omega
      have hne : k ≠ i := fun h => by subst h; omega
      simp [hlt, h1, hne]
    · by_cases he : k = i
      · subst he; simp
      · have h1 : ¬(k.val < i.val + 1) := by
          intro h; apply he; ext; omega
        simp [hlt, h1, he]
  linarith only [heq]

/-- Concavity of `negPref u`: for monotone `u`, `negPref u` lies on or above every chord. -/
private lemma negPref_chord {u : Fin 9 → ℝ} (hmono : Monotone u)
    {j i m : Nat} (hji : j ≤ m) (hmi : m ≤ i) (hi9 : i ≤ 9) :
    (i - j : ℝ) * negPref u m ≥
      (i - m : ℝ) * negPref u j + (m - j : ℝ) * negPref u i := by
  have havg_le (a b : Nat) (hab : a < b) (hb9 : b ≤ 9) :
      u ⟨a, by omega⟩ ≤ u ⟨b - 1, by omega⟩ := hmono (by simp [Fin.le_iff_val_le_val]; omega)
  have hsum_diff (a b : Nat) (hab : a ≤ b) (hb9 : b ≤ 9) :
      negPref u a - negPref u b = ∑ k : Fin 9, if a ≤ k.val ∧ k.val < b then u k else 0 := by
    simp only [negPref, neg_sub_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases h1 : k.val < b
    · by_cases h2 : k.val < a
      · simp [h1, h2, (show ¬(a ≤ k.val) by omega)]
      · simp [h1, h2, (show a ≤ k.val by omega)]
    · have h2 : ¬(k.val < a) := by omega
      simp [h1, h2]
  have hcount (a b : Nat) (hab : a ≤ b) (hb9 : b ≤ 9) :
      (∑ k : Fin 9, if a ≤ k.val ∧ k.val < b then (1 : ℝ) else 0) = (b - a : ℝ) := by
    have : (∑ k : Fin 9, if a ≤ k.val ∧ k.val < b then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun k : Fin 9 => a ≤ k.val ∧ k.val < b).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [this]
    have hcard : (Finset.univ.filter fun k : Fin 9 => a ≤ k.val ∧ k.val < b).card = b - a := by
      have hbij : (Finset.univ.filter fun k : Fin 9 => a ≤ k.val ∧ k.val < b) =
          (Finset.Ico a b).attach.image fun x => ⟨x.1, by
            have := Finset.mem_Ico.mp x.2; omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
        constructor
        · intro hk; exact ⟨k.val, hk, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
        Finset.card_attach, Nat.card_Ico]
    rw [hcard, Nat.cast_sub hab]
  rcases hji.eq_or_lt with rfl | hlt1
  · simp
  rcases hmi.eq_or_lt with rfl | hlt2
  · simp
  have hm_pos : 0 < (m - j : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
  have hi_pos : 0 < (i - m : ℝ) := by exact_mod_cast (by omega : 0 < i - m)
  set c := u ⟨m, by omega⟩
  have hL : negPref u j - negPref u m ≤ (m - j : ℝ) * c := by
    rw [hsum_diff j m hji (by omega)]
    calc ∑ k : Fin 9, (if j ≤ k.val ∧ k.val < m then u k else 0)
        ≤ ∑ k : Fin 9, (if j ≤ k.val ∧ k.val < m then c else 0) :=
          Finset.sum_le_sum fun k _ => by
            split_ifs with hk
            · exact hmono (by simp [Fin.le_iff_val_le_val]; omega)
            · exact le_rfl
      _ = (∑ k : Fin 9, if j ≤ k.val ∧ k.val < m then (1 : ℝ) else 0) * c := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
      _ = (m - j : ℝ) * c := by rw [hcount j m hji (by omega)]
  have hR : (i - m : ℝ) * c ≤ negPref u m - negPref u i := by
    rw [hsum_diff m i hmi hi9]
    calc (i - m : ℝ) * c
        = (∑ k : Fin 9, if m ≤ k.val ∧ k.val < i then (1 : ℝ) else 0) * c := by
          rw [hcount m i hmi hi9]
      _ = ∑ k : Fin 9, (if m ≤ k.val ∧ k.val < i then c else 0) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
      _ ≤ ∑ k : Fin 9, (if m ≤ k.val ∧ k.val < i then u k else 0) :=
          Finset.sum_le_sum fun k _ => by
            split_ifs with hk
            · exact hmono (by simp [Fin.le_iff_val_le_val]; omega)
            · exact le_rfl
  have h1 := mul_le_mul_of_nonneg_left hL hi_pos.le
  have h2 := mul_le_mul_of_nonneg_left hR hm_pos.le
  linarith only [h1, h2]

private lemma negPref_ge_of_ge4 {u : Fin 9 → ℝ} (hu : ContactVec u)
    {k : Nat} (hk4 : 4 ≤ k) (hk9 : k ≤ 9) :
    negPref u k ≤ negPref u 4 := by
  simp only [negPref, neg_le_neg_iff]
  apply Finset.sum_le_sum; intro i _
  by_cases h1 : i.val < 4
  · have h2 : i.val < k := by omega
    simp [h1, h2]
  · by_cases h2 : i.val < k
    · simp only [h1, h2, ↓reduceIte]
      exact hu.fifth_nn.trans (hu.mono (by simp [Fin.le_iff_val_le_val]; omega))
    · simp [h1, h2]

private lemma three_395_mono {f0 n : ℝ}
    (_hf0 : 395 / 1000 ≤ f0) (hle : f0 ≤ n) (hn_hi : n ≤ 1 / 2) :
    3 * f0 - (22 / 10) * (1 - 2 * f0) ^ 2 - 1 ≤
    3 * n - (22 / 10) * (1 - 2 * n) ^ 2 - 1 := by
  have hdiff : (3 * n - (22 / 10) * (1 - 2 * n) ^ 2 - 1) -
      (3 * f0 - (22 / 10) * (1 - 2 * f0) ^ 2 - 1) =
      (n - f0) * (3 + (22 / 5) * (2 - 2 * n - 2 * f0)) := by ring
  have hnn : 0 ≤ (n - f0) * (3 + (22 / 5) * (2 - 2 * n - 2 * f0)) :=
    mul_nonneg (sub_nonneg.mpr hle) (by linarith only [hn_hi, hle])
  linarith only [hdiff, hnn]

private lemma phi_tangent {y b : ℝ} (hy : |y| ≤ 603 / 1000) (hb : |b| ≤ 1 / 2) :
    let phi (x : ℝ) := 7 * x ^ 2 / 4 - x ^ 4
    let phi' (x : ℝ) := 7 * x / 2 - 4 * x ^ 3
    phi b + phi' b * (y - b) ≤ phi y := by
  dsimp only
  have hid : (7 * y ^ 2 / 4 - y ^ 4) - (7 * b ^ 2 / 4 - b ^ 4) - (7 * b / 2 - 4 * b ^ 3) * (y - b) =
      (y - b) ^ 2 * (7 / 4 - y ^ 2 - 2 * b * y - 3 * b ^ 2) := by ring
  have hy2 : y ^ 2 ≤ (603 / 1000 : ℝ) ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hb2 : b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hby : 2 * b * y ≤ 2 * (1 / 2) * (603 / 1000) := by
    calc 2 * b * y ≤ |2 * b * y| := le_abs_self _
      _ = 2 * |b| * |y| := by simp [abs_mul]
      _ ≤ 2 * (1 / 2) * (603 / 1000) := by
          have := mul_le_mul hb hy (abs_nonneg y) (by norm_num)
          linarith only [this]
  have hf : 0 ≤ 7 / 4 - y ^ 2 - 2 * b * y - 3 * b ^ 2 := by
    norm_num at hy2 hb2; linarith only [hy2, hb2, hby]
  have hnn : 0 ≤ (y - b) ^ 2 * (7 / 4 - y ^ 2 - 2 * b * y - 3 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) hf
  linarith only [hid, hnn]

private lemma phi'_mono {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hab : a ≤ b) :
    7 * a / 2 - 4 * a ^ 3 ≤ 7 * b / 2 - 4 * b ^ 3 := by
  have hid : (7 * b / 2 - 4 * b ^ 3) - (7 * a / 2 - 4 * a ^ 3) =
      (b - a) * (7 / 2 - 4 * (a ^ 2 + a * b + b ^ 2)) := by ring
  have ha2 : a ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg a) ha 2; rw [sq_abs] at this; norm_num at this; exact this
  have hb2 : b ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg b) hb 2; rw [sq_abs] at this; norm_num at this; exact this
  have hab_le : a * b ≤ 1 / 4 := by
    calc a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul a b
      _ ≤ (1 / 2) * (1 / 2) := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hnn : 0 ≤ (b - a) * (7 / 2 - 4 * (a ^ 2 + a * b + b ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith only [ha2, hb2, hab_le])
  linarith only [hid, hnn]

/-- Summation by parts for ascending `b` majorized by ascending `u`. -/
private lemma majorize_sum_le {u b : Fin 9 → ℝ} (g : Fin 9 → ℝ)
    (hg_mono : Monotone g)
    (hpref : ∀ j : Nat, j < 9 → (∑ i : Fin 9, if i.val ≤ j then u i else 0) ≤
                                (∑ i : Fin 9, if i.val ≤ j then b i else 0))
    (htot : ∑ i : Fin 9, u i = ∑ i : Fin 9, b i) :
    0 ≤ ∑ i : Fin 9, g i * (u i - b i) := by
  let P (j : Nat) : ℝ := ∑ i : Fin 9, if i.val ≤ j then (u i - b i) else 0
  have hP_le (j : Nat) (hj : j < 9) : P j ≤ 0 := by
    dsimp only [P]
    simp_rw [show ∀ i : Fin 9, (if i.val ≤ j then u i - b i else 0) =
        (if i.val ≤ j then u i else 0) - (if i.val ≤ j then b i else 0) by
      intro i; split_ifs <;> ring]
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (hpref j hj)
  have hP8 : P 8 = 0 := by
    dsimp only [P]
    have : ∀ i : Fin 9, i.val ≤ 8 := fun i => by omega
    simp_rw [if_pos (this _)]
    rw [Finset.sum_sub_distrib, htot, sub_self]
  have hsbp : ∑ i : Fin 9, g i * (u i - b i) =
      g 8 * P 8 + ∑ j : Fin 8, (g ⟨j.val, by omega⟩ - g ⟨j.val + 1, by omega⟩) * P j.val := by
    dsimp only [P]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.le_zero, Fin.isValue]
    simp [Fin.ext_iff]
    ring
  rw [hsbp, hP8, mul_zero, zero_add]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hg_mono (by simp)))
      (hP_le j.val (by omega))

private lemma six_goal_of_majorant {u b : Fin 9 → ℝ} (hu : ContactVec u)
    (hb_mono : Monotone b)
    (hb_abs : ∀ i : Fin 9, |b i| ≤ 1 / 2)
    (hb_sum : ∑ i : Fin 9, b i = 1)
    (hmaj : ∀ j : Nat, j < 9 →
      (∑ i : Fin 9, if i.val ≤ j then u i else 0) ≤
      (∑ i : Fin 9, if i.val ≤ j then b i else 0))
    (hT : 74 / 100 < ∑ i : Fin 9, b i ^ 2)
    (hF : 1195 / 1000 < ∑ i : Fin 9, (7 * b i ^ 2 / 4 - b i ^ 4)) :
    SixGoal u := by
  have htot : ∑ i : Fin 9, u i = ∑ i : Fin 9, b i := by rw [hu.sum_one, hb_sum]
  constructor
  · have hsq_le : ∑ i : Fin 9, b i ^ 2 ≤ ∑ i : Fin 9, u i ^ 2 := by
      have h1 : 0 ≤ ∑ i : Fin 9, (2 * b i) * (u i - b i) :=
        majorize_sum_le (fun i => 2 * b i) (fun i j hij => by linarith only [hb_mono hij]) hmaj htot
      have h2 : ∑ i : Fin 9, (2 * b i) * (u i - b i) ≤ ∑ i : Fin 9, (u i ^ 2 - b i ^ 2) :=
        Finset.sum_le_sum fun i _ => by linarith only [sq_nonneg (u i - b i)]
      rw [Finset.sum_sub_distrib] at h2
      linarith only [h1, h2]
    exact hT.trans_le hsq_le
  · have hphi_le : ∑ i : Fin 9, (7 * b i ^ 2 / 4 - b i ^ 4) ≤
        ∑ i : Fin 9, (7 * u i ^ 2 / 4 - u i ^ 4) := by
      have h1 : 0 ≤ ∑ i : Fin 9, (7 * b i / 2 - 4 * b i ^ 3) * (u i - b i) :=
        majorize_sum_le (fun i => 7 * b i / 2 - 4 * b i ^ 3)
          (fun i j hij => phi'_mono (hb_abs i) (hb_abs j) (hb_mono hij)) hmaj htot
      have h2 : ∑ i : Fin 9, (7 * b i / 2 - 4 * b i ^ 3) * (u i - b i) ≤
          ∑ i : Fin 9, ((7 * u i ^ 2 / 4 - u i ^ 4) - (7 * b i ^ 2 / 4 - b i ^ 4)) :=
        Finset.sum_le_sum fun i _ => by
          have ht := phi_tangent (hu.abs_le i) (hb_abs i)
          dsimp only at ht; linarith only [ht]
      rw [Finset.sum_sub_distrib] at h2
      linarith only [h1, h2]
    have hrewrite : ∑ i : Fin 9, (7 * u i ^ 2 / 4 - u i ^ 4) =
        7 * (∑ i : Fin 9, u i ^ 2) / 4 - ∑ i : Fin 9, u i ^ 4 := by
      calc ∑ i : Fin 9, (7 * u i ^ 2 / 4 - u i ^ 4)
          = (∑ i : Fin 9, 7 * u i ^ 2 / 4) - ∑ i : Fin 9, u i ^ 4 := Finset.sum_sub_distrib _ _
        _ = 7 * (∑ i : Fin 9, u i ^ 2) / 4 - ∑ i : Fin 9, u i ^ 4 := by
            congr 1; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.mul_sum]
    linarith only [hF, hphi_le, hrewrite]

/-! ### 5. Piece-wise linear hull soundness -/

/-- Direct induction returning the exact piecewise-constant slope vector `b : Fin 9 → ℝ`
on indices `[j, 9)`. -/
private theorem hullAux_build {u : Fin 9 → ℝ} (hu : ContactVec u) :
    ∀ (rest : List (Nat × Int)) (j : Nat) (u0 pdy pdx ts fs : Int),
      j < 9 → 0 < pdx →
      (u0 : ℝ) / S_scale ≤ negPref u j →
      (∀ p ∈ rest, (p.2 : ℝ) / S_scale ≤ negPref u p.1) →
      hullAux j u0 pdy pdx rest ts fs = true →
      ∃ b : Fin 9 → ℝ,
        (∀ t : Fin 9, j ≤ t.val → -(pdy : ℝ) / ((pdx : ℝ) * S_scale) ≤ b t) ∧
        (∀ t₁ t₂ : Fin 9, j ≤ t₁.val → t₁ ≤ t₂ → b t₁ ≤ b t₂) ∧
        (∀ t : Fin 9, j ≤ t.val → |b t| ≤ 1 / 2) ∧
        (∑ t : Fin 9, if j ≤ t.val then b t else 0) = (u0 : ℝ) / S_scale + 1 ∧
        (∀ m : Nat, j ≤ m → m < 9 →
          (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then b t else 0) ≥
          (u0 : ℝ) / S_scale - negPref u (m + 1)) ∧
        74 * (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 <
          100 * ((ts : ℝ) + (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 *
            ∑ t : Fin 9, if j ≤ t.val then b t ^ 2 else 0) ∧
        1195 * 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 <
          1000 * ((fs : ℝ) + 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 *
            ∑ t : Fin 9, if j ≤ t.val then (7 * b t ^ 2 / 4 - b t ^ 4) else 0) := by
  intro rest
  induction rest with
  | nil =>
    intro j u0 pdy pdx ts fs hj9 hpdx hju _ hok
    simp only [hullAux, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hji, hslope⟩, hmag⟩, hts, hfs⟩
    have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
    have hpdx_r : (0 : ℝ) < pdx := by exact_mod_cast hpdx
    set d : Int := 9 - j
    set dv : Int := -S_scale - u0
    have hd_pos : 0 < d := by omega
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hd_le9 : d ≤ 9 := by omega
    have hdvd : d ∣ LCM_d := by
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    set q : Int := LCM_d / d
    have hqd : q * d = LCM_d := Int.ediv_mul_cancel hdvd
    have hqd_r : (q : ℝ) * (d : ℝ) = LCM_d := by exact_mod_cast hqd
    set s0 : ℝ := -(dv : ℝ) / ((d : ℝ) * S_scale)
    refine ⟨fun _ => s0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      have hsl_r : (dv : ℝ) * (pdx : ℝ) ≤ (pdy : ℝ) * (d : ℝ) := by exact_mod_cast hslope
      dsimp only [s0]
      rw [div_le_div_iff₀ (mul_pos hpdx_r hSpos) (mul_pos hd_r hSpos)]
      nlinarith only [hsl_r, hSpos]
    · intro _ _ _ _; exact le_rfl
    · intro _ _
      dsimp only [s0]
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hd_r hSpos), div_le_iff₀ (mul_pos hd_r hSpos)]
      have hmag_r : 2 * |(dv : ℝ)| ≤ (d : ℝ) * S_scale := by
        have h1 : (2 * dv.natAbs : Int) ≤ d * S_scale := by
          have hSnn : (0 : Int) ≤ S_scale := by decide
          have heq : (d.toNat * S_scale.toNat : Nat) = (d * S_scale : Int) := by
            push_cast [Int.toNat_of_nonneg hd_pos.le, Int.toNat_of_nonneg hSnn]; rfl
          have hle : ((2 * dv.natAbs : Nat) : Int) ≤ ((d.toNat * S_scale.toNat : Nat) : Int) :=
            Int.ofNat_le.mpr hmag
          rw [← heq]; exact hle
        have h2 : ((dv.natAbs : Int) : ℝ) = |(dv : ℝ)| := by exact_mod_cast Int.natCast_natAbs dv
        have h3 : ((2 * dv.natAbs : Int) : ℝ) ≤ (d * S_scale : Int) := by exact_mod_cast h1
        rw [Int.cast_mul, Int.cast_mul, h2] at h3
        push_cast at h3; exact h3
      linarith only [hmag_r]
    · have hcnt : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) = (d : ℝ) := by
        have : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val).card : ℝ) := by simp [Finset.sum_boole]
        rw [this]
        have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val) =
            (Finset.Ico j 9).attach.image fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
          exact ⟨fun ht => ⟨t.val, ⟨ht, t.isLt⟩, rfl⟩, fun ⟨_, hx, he⟩ => he ▸ hx.1⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
          Finset.card_attach, Nat.card_Ico]
        have : ((9 - j : Nat) : ℝ) = (d : ℝ) := by
          rw [Nat.cast_sub hj9.le]; dsimp only [d]; push_cast; ring
        exact this
      have hmul : (∑ t : Fin 9, if j ≤ t.val then s0 else 0) = (d : ℝ) * s0 := by
        rw [← hcnt, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      rw [hmul]; dsimp only [s0, dv]
      have hd_cast : (d : ℝ) = 9 - (j : ℝ) := by dsimp only [d]; push_cast; ring
      field_simp [hd_r.ne', hSpos.ne']; push_cast; ring
    · intro m hjm hm9
      have hcnt : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then (1 : ℝ) else 0) = (m + 1 - j : ℝ) := by
        have : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val ≤ m).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [this]
        have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val ≤ m) =
            (Finset.Ico j (m + 1)).attach.image fun x => ⟨x.1, by
              have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨t.val, ⟨h1, by omega⟩, rfl⟩,
            fun ⟨_, ⟨h1, h2⟩, he⟩ => he ▸ ⟨h1, by omega⟩⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
          Finset.card_attach, Nat.card_Ico]
        rw [Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
      have hmul : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then s0 else 0) = (m + 1 - j : ℝ) * s0 := by
        rw [← hcnt, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      rw [hmul]
      have hchord := negPref_chord hu.mono (j := j) (i := 9) (m := m + 1) (by omega) (by omega) le_rfl
      rw [negPref_nine hu.sum_one] at hchord
      have hd_cast : (d : ℝ) = 9 - (j : ℝ) := by dsimp only [d]; push_cast; ring
      have hch' : ((9 - (m + 1) : Nat) : ℝ) * ((u0 : ℝ) / S_scale) + ((m + 1 - j : Nat) : ℝ) * (-1) ≤
          ((9 - j : Nat) : ℝ) * negPref u (m + 1) := by
        have h1 : (9 - (m + 1) : ℝ) * ((u0 : ℝ) / S_scale) ≤ (9 - (m + 1) : ℝ) * negPref u j :=
          mul_le_mul_of_nonneg_left hju (by linarith only [show (m : ℝ) ≤ 8 by exact_mod_cast (by omega : m ≤ 8)])
        have h9mj : ((9 - (m + 1) : Nat) : ℝ) = 9 - ((m : ℝ) + 1) := by exact_mod_cast (Int.ofNat_sub (by omega : m + 1 ≤ 9))
        have hm1j : ((m + 1 - j : Nat) : ℝ) = ((m : ℝ) + 1) - (j : ℝ) := by exact_mod_cast (Int.ofNat_sub (by omega : j ≤ m + 1))
        have h9j : ((9 - j : Nat) : ℝ) = 9 - (j : ℝ) := by exact_mod_cast (Int.ofNat_sub hj9.le)
        push_cast at hchord
        rw [h9mj, hm1j, h9j]; linarith only [h1, hchord]
      have hgoal : (d : ℝ) * ((u0 : ℝ) / S_scale - negPref u (m + 1)) ≤ (d : ℝ) * ((m + 1 - j : ℝ) * s0) := by
        have hlhs : (d : ℝ) * ((m + 1 - j : ℝ) * s0) = (m + 1 - j : ℝ) * ((u0 : ℝ) / S_scale + 1) := by
          dsimp only [s0, dv]; field_simp [hd_r.ne', hSpos.ne']; push_cast; ring
        have h9mj : ((9 - (m + 1) : Nat) : ℝ) = 9 - ((m : ℝ) + 1) := by exact_mod_cast (Int.ofNat_sub (by omega : m + 1 ≤ 9))
        have hm1j : ((m + 1 - j : Nat) : ℝ) = ((m : ℝ) + 1) - (j : ℝ) := by exact_mod_cast (Int.ofNat_sub (by omega : j ≤ m + 1))
        have h9j : ((9 - j : Nat) : ℝ) = 9 - (j : ℝ) := by exact_mod_cast (Int.ofNat_sub hj9.le)
        rw [h9mj, hm1j, h9j] at hch'
        rw [hlhs, hd_cast]; linarith only [hch']
      exact le_of_mul_le_mul_left hgoal hd_r
    · have hcnt : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) = (d : ℝ) := by
        have : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val).card : ℝ) := by simp [Finset.sum_boole]
        rw [this]
        have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val) =
            (Finset.Ico j 9).attach.image fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
          exact ⟨fun ht => ⟨t.val, ⟨ht, t.isLt⟩, rfl⟩, fun ⟨_, hx, he⟩ => he ▸ hx.1⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
          Finset.card_attach, Nat.card_Ico]
        rw [Nat.cast_sub hj9.le]; dsimp only [d]; push_cast; ring
      have hsum_sq : (∑ t : Fin 9, if j ≤ t.val then s0 ^ 2 else 0) = (d : ℝ) * s0 ^ 2 := by
        rw [← hcnt, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      have heq_t : (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 * ((d : ℝ) * s0 ^ 2) = (q : ℝ) * (dv : ℝ) ^ 2 := by
        dsimp only [s0]; rw [← hqd_r]; field_simp [hd_r.ne', hSpos.ne']
      rw [hsum_sq, heq_t]
      have hts_r : (74 * LCM_d * S_scale * S_scale : ℝ) <
          100 * ((ts : ℝ) + (q : ℝ) * (dv : ℝ) ^ 2) := by
        simpa [sq] using (show ((74 * LCM_d * S_scale * S_scale : Int) : ℝ) <
            ((100 * (ts + q * (dv * dv)) : Int) : ℝ) by exact_mod_cast hts)
      linarith only [hts_r]
    · have hcnt : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) = (d : ℝ) := by
        have : (∑ t : Fin 9, if j ≤ t.val then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val).card : ℝ) := by simp [Finset.sum_boole]
        rw [this]
        have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val) =
            (Finset.Ico j 9).attach.image fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
          exact ⟨fun ht => ⟨t.val, ⟨ht, t.isLt⟩, rfl⟩, fun ⟨_, hx, he⟩ => he ▸ hx.1⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
          Finset.card_attach, Nat.card_Ico]
        rw [Nat.cast_sub hj9.le]; dsimp only [d]; push_cast; ring
      have hsum_f : (∑ t : Fin 9, if j ≤ t.val then (7 * s0 ^ 2 / 4 - s0 ^ 4) else 0) =
          (d : ℝ) * (7 * s0 ^ 2 / 4 - s0 ^ 4) := by
        rw [← hcnt, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      have heq_f : 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 * ((d : ℝ) * (7 * s0 ^ 2 / 4 - s0 ^ 4)) =
          (q : ℝ) ^ 3 * (dv : ℝ) ^ 2 * (7 * (d : ℝ) ^ 2 * (S_scale : ℝ) ^ 2 - 4 * (dv : ℝ) ^ 2) := by
        dsimp only [s0]; rw [← hqd_r]; field_simp [hd_r.ne', hSpos.ne']
      rw [hsum_f, heq_f]
      have hfs_r : (1195 * 4 * LCM_d * LCM_d * LCM_d * S_scale * S_scale * S_scale * S_scale : ℝ) <
          1000 * ((fs : ℝ) + (q : ℝ) ^ 3 * (dv : ℝ) ^ 2 * (7 * (d : ℝ) ^ 2 * (S_scale : ℝ) ^ 2 - 4 * (dv : ℝ) ^ 2)) := by
        have h' : ((1195 * 4 * LCM_d * LCM_d * LCM_d * S_scale * S_scale * S_scale * S_scale : Int) : ℝ) <
            ((1000 * (fs + q * q * q * (dv * dv) * (7 * d * d * S_scale * S_scale - 4 * (dv * dv))) : Int) : ℝ) := by
          exact_mod_cast hfs
        push_cast at h'
        have hr : (1000 : ℝ) * ((fs : ℝ) + (q : ℝ) * q * q * (dv * dv) * (7 * d * d * S_scale * S_scale - 4 * (dv * dv))) =
            1000 * ((fs : ℝ) + (q : ℝ) ^ 3 * (dv : ℝ) ^ 2 * (7 * (d : ℝ) ^ 2 * (S_scale : ℝ) ^ 2 - 4 * (dv : ℝ) ^ 2)) := by ring
        linarith only [h', hr]
      linarith only [hfs_r]
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    intro j u0 pdy pdx ts fs hj9 hpdx hju hrest hok
    simp only [hullAux, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hji, hi9⟩, hslope⟩, hmag⟩, hrec⟩
    have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
    have hpdx_r : (0 : ℝ) < pdx := by exact_mod_cast hpdx
    set d : Int := i - j
    set dv : Int := v - u0
    have hd_pos : 0 < d := by omega
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hd_le9 : d ≤ 9 := by omega
    have hdvd : d ∣ LCM_d := by
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    set q : Int := LCM_d / d
    have hqd : q * d = LCM_d := Int.ediv_mul_cancel hdvd
    have hqd_r : (q : ℝ) * (d : ℝ) = LCM_d := by exact_mod_cast hqd
    set s0 : ℝ := -(dv : ℝ) / ((d : ℝ) * S_scale)
    have hiu : (v : ℝ) / S_scale ≤ negPref u i := hrest (i, v) List.mem_cons_self
    have hrest' : ∀ p ∈ rest, (p.2 : ℝ) / S_scale ≤ negPref u p.1 :=
      fun p hp => hrest p (List.mem_cons_of_mem _ hp)
    obtain ⟨b', hb'_lo, hb'_mono, hb'_abs, hb'_sum, hb'_maj, hb'_t, hb'_f⟩ :=
      ih i v dv d (ts + q * (dv * dv))
        (fs + q * q * q * (dv * dv) * (7 * d * d * S_scale * S_scale - 4 * (dv * dv)))
        hi9 hd_pos hiu hrest' hrec
    let b : Fin 9 → ℝ := fun t => if t.val < i then s0 else b' t
    have hs0_ge : -(pdy : ℝ) / ((pdx : ℝ) * S_scale) ≤ s0 := by
      have hsl_r : (dv : ℝ) * (pdx : ℝ) ≤ (pdy : ℝ) * (d : ℝ) := by exact_mod_cast hslope
      dsimp only [s0]
      rw [div_le_div_iff₀ (mul_pos hpdx_r hSpos) (mul_pos hd_r hSpos)]
      nlinarith only [hsl_r, hSpos]
    have hs0_abs : |s0| ≤ 1 / 2 := by
      dsimp only [s0]
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hd_r hSpos), div_le_iff₀ (mul_pos hd_r hSpos)]
      have hmag_r : 2 * |(dv : ℝ)| ≤ (d : ℝ) * S_scale := by
        have h1 : (2 * dv.natAbs : Int) ≤ d * S_scale := by
          have hSnn : (0 : Int) ≤ S_scale := by decide
          have heq : (d.toNat * S_scale.toNat : Nat) = (d * S_scale : Int) := by
            push_cast [Int.toNat_of_nonneg hd_pos.le, Int.toNat_of_nonneg hSnn]; rfl
          have hle : ((2 * dv.natAbs : Nat) : Int) ≤ ((d.toNat * S_scale.toNat : Nat) : Int) :=
            Int.ofNat_le.mpr hmag
          rw [← heq]; exact hle
        have h2 : ((dv.natAbs : Int) : ℝ) = |(dv : ℝ)| := by exact_mod_cast Int.natCast_natAbs dv
        have h3 : ((2 * dv.natAbs : Int) : ℝ) ≤ (d * S_scale : Int) := by exact_mod_cast h1
        rw [Int.cast_mul, Int.cast_mul, h2] at h3
        push_cast at h3; exact h3
      linarith only [hmag_r]
    have hcnt_seg : (∑ t : Fin 9, if j ≤ t.val ∧ t.val < i then (1 : ℝ) else 0) = (d : ℝ) := by
      have : (∑ t : Fin 9, if j ≤ t.val ∧ t.val < i then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val < i).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [this]
      have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val < i) =
          (Finset.Ico j i).attach.image fun x => ⟨x.1, by
            have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
        exact ⟨fun ht => ⟨t.val, ht, rfl⟩, fun ⟨_, hx, he⟩ => he ▸ hx⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
        Finset.card_attach, Nat.card_Ico]
      dsimp only [d]; rw [Nat.cast_sub hji.le]; push_cast; ring
    have hsplit_sum (g : ℝ → ℝ) :
        (∑ t : Fin 9, if j ≤ t.val then g (b t) else 0) =
        (d : ℝ) * g s0 + (∑ t : Fin 9, if i ≤ t.val then g (b' t) else 0) := by
      have h1 : (∑ t : Fin 9, if j ≤ t.val then g (b t) else 0) =
          (∑ t : Fin 9, if j ≤ t.val ∧ t.val < i then g s0 else 0) +
          (∑ t : Fin 9, if i ≤ t.val then g (b' t) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _
        by_cases h1 : j ≤ t.val
        · by_cases h2 : t.val < i
          · simp [b, h1, h2, (show ¬(i ≤ t.val) by omega)]
          · simp [b, h1, h2, (show i ≤ t.val by omega)]
        · have h2 : ¬(i ≤ t.val) := by omega
          simp [h1, h2]
      rw [h1, ← hcnt_seg, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      dsimp only [b]; split_ifs with hlt
      · exact hs0_ge
      · exact hs0_ge.trans (hb'_lo t (by omega))
    · intro t₁ t₂ h1 h12
      dsimp only [b]
      have hv12 : t₁.val ≤ t₂.val := h12
      split_ifs with ha hb
      · exact le_rfl
      · exact hb'_lo t₂ (by omega)
      · omega
      · exact hb'_mono t₁ t₂ (by omega) h12
    · intro t _
      dsimp only [b]; split_ifs with hlt
      · exact hs0_abs
      · exact hb'_abs t (by omega)
    · rw [show (∑ t : Fin 9, if j ≤ t.val then b t else 0) =
            ∑ t : Fin 9, if j ≤ t.val then id (b t) else 0 from rfl, hsplit_sum id]
      dsimp only [id]; rw [hb'_sum]
      have hd_s : (d : ℝ) * s0 = (u0 : ℝ) / S_scale - (v : ℝ) / S_scale := by
        have hstep : (d : ℝ) * (-(dv : ℝ) / ((d : ℝ) * S_scale)) = -(dv : ℝ) / S_scale := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ hd_r.ne']
        have hdv : -(dv : ℝ) = (u0 : ℝ) - (v : ℝ) := by dsimp only [dv]; rw [Int.cast_sub]; ring
        rw [show s0 = -(dv : ℝ) / ((d : ℝ) * S_scale) from rfl, hstep, hdv, sub_div]
      linarith only [hd_s]
    · intro m hjm hm9
      by_cases hmi : m < i
      · have hcnt : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then (1 : ℝ) else 0) = (m + 1 - j : ℝ) := by
          have : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val ≤ m).card : ℝ) := by
            simp [Finset.sum_boole]
          rw [this]
          have hbij : (Finset.univ.filter fun t : Fin 9 => j ≤ t.val ∧ t.val ≤ m) =
              (Finset.Ico j (m + 1)).attach.image fun x => ⟨x.1, by
                have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨t.val, ⟨h1, by omega⟩, rfl⟩,
              fun ⟨_, ⟨h1, h2⟩, he⟩ => he ▸ ⟨h1, by omega⟩⟩
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
            Finset.card_attach, Nat.card_Ico]
          rw [Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
        have hsum_m : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then b t else 0) =
            (m + 1 - j : ℝ) * s0 := by
          rw [← hcnt, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
          by_cases h1 : j ≤ t.val ∧ t.val ≤ m
          · simp [b, h1, (show t.val < i by omega)]
          · simp [h1]
        rw [hsum_m]
        have hchord := negPref_chord hu.mono (j := j) (i := i) (m := m + 1) (by omega) (by omega) hi9.le
        have h1 : (i - (m + 1) : ℝ) * ((u0 : ℝ) / S_scale) ≤ (i - (m + 1) : ℝ) * negPref u j :=
          mul_le_mul_of_nonneg_left hju (by linarith only [show (m + 1 : ℝ) ≤ i by exact_mod_cast (by omega : m + 1 ≤ i)])
        have h2 : (m + 1 - j : ℝ) * ((v : ℝ) / S_scale) ≤ (m + 1 - j : ℝ) * negPref u i :=
          mul_le_mul_of_nonneg_left hiu (by linarith only [show (j : ℝ) ≤ m + 1 by exact_mod_cast (by omega : j ≤ m + 1)])
        have hch' : (i - (m + 1) : ℝ) * ((u0 : ℝ) / S_scale) + (m + 1 - j : ℝ) * ((v : ℝ) / S_scale) ≤
            (d : ℝ) * negPref u (m + 1) := by
          have hd_cast : (d : ℝ) = (i : ℝ) - (j : ℝ) := by dsimp only [d]; push_cast; ring
          push_cast at hchord; rw [hd_cast]; linarith only [h1, h2, hchord]
        have hgoal : (d : ℝ) * ((u0 : ℝ) / S_scale - negPref u (m + 1)) ≤
            (d : ℝ) * ((m + 1 - j : ℝ) * s0) := by
          have hmul_s : (d : ℝ) * ((m + 1 - j : ℝ) * s0) =
              (m + 1 - j : ℝ) * ((u0 : ℝ) / S_scale - (v : ℝ) / S_scale) := by
            have hd_s : (d : ℝ) * s0 = (u0 : ℝ) / S_scale - (v : ℝ) / S_scale := by
              have hstep : (d : ℝ) * (-(dv : ℝ) / ((d : ℝ) * S_scale)) = -(dv : ℝ) / S_scale := by
                rw [← mul_div_assoc, mul_div_mul_left _ _ hd_r.ne']
              have hdv : -(dv : ℝ) = (u0 : ℝ) - (v : ℝ) := by dsimp only [dv]; rw [Int.cast_sub]; ring
              rw [show s0 = -(dv : ℝ) / ((d : ℝ) * S_scale) from rfl, hstep, hdv, sub_div]
            rw [show (d : ℝ) * ((m + 1 - j : ℝ) * s0) = (m + 1 - j : ℝ) * ((d : ℝ) * s0) by ring, hd_s]
          have hd_cast : (d : ℝ) = (i : ℝ) - (j : ℝ) := by dsimp only [d]; push_cast; ring
          rw [hmul_s, hd_cast]; rw [hd_cast] at hch'; linarith only [hch']
        exact le_of_mul_le_mul_left hgoal hd_r
      · have hsplit_m : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then b t else 0) =
            (d : ℝ) * s0 + (∑ t : Fin 9, if i ≤ t.val ∧ t.val ≤ m then b' t else 0) := by
          have h1 : (∑ t : Fin 9, if j ≤ t.val ∧ t.val ≤ m then b t else 0) =
              (∑ t : Fin 9, if j ≤ t.val ∧ t.val < i then s0 else 0) +
              (∑ t : Fin 9, if i ≤ t.val ∧ t.val ≤ m then b' t else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro t _
            by_cases h1 : j ≤ t.val ∧ t.val < i
            · simp [b, h1, h1.1, h1.2, (show t.val ≤ m by omega), (show ¬(i ≤ t.val) by omega)]
            · by_cases h2 : i ≤ t.val ∧ t.val ≤ m
              · simp [b, h1, h2, (show j ≤ t.val by omega), (show ¬(t.val < i) by omega)]
              · have h3 : ¬(j ≤ t.val ∧ t.val ≤ m) := fun ⟨a, c⟩ => by
                  by_cases ht : t.val < i
                  · exact h1 ⟨a, ht⟩
                  · exact h2 ⟨by omega, c⟩
                simp [h1, h2, h3]
          rw [h1, ← hcnt_seg, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro t _
          by_cases h : j ≤ t.val ∧ t.val < i <;> simp [h]
        have hd_s : (d : ℝ) * s0 = (u0 : ℝ) / S_scale - (v : ℝ) / S_scale := by
          have hstep : (d : ℝ) * (-(dv : ℝ) / ((d : ℝ) * S_scale)) = -(dv : ℝ) / S_scale := by
            rw [← mul_div_assoc, mul_div_mul_left _ _ hd_r.ne']
          have hdv : -(dv : ℝ) = (u0 : ℝ) - (v : ℝ) := by dsimp only [dv]; rw [Int.cast_sub]; ring
          rw [show s0 = -(dv : ℝ) / ((d : ℝ) * S_scale) from rfl, hstep, hdv, sub_div]
        have hrec_m := hb'_maj m (by omega) hm9
        rw [hsplit_m, hd_s]; linarith only [hrec_m]
    · rw [hsplit_sum (fun x => x ^ 2)]
      have heq_t : (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 * ((d : ℝ) * s0 ^ 2) = (q : ℝ) * (dv : ℝ) ^ 2 := by
        dsimp only [s0]; rw [← hqd_r]; field_simp [hd_r.ne', hSpos.ne']
      have : ((ts + q * (dv * dv) : Int) : ℝ) + (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 *
          (∑ t : Fin 9, if i ≤ t.val then b' t ^ 2 else 0) =
          (ts : ℝ) + (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 *
            ((d : ℝ) * s0 ^ 2 + ∑ t : Fin 9, if i ≤ t.val then b' t ^ 2 else 0) := by
        push_cast; linarith only [heq_t]
      linarith only [hb'_t, this]
    · rw [hsplit_sum (fun x => 7 * x ^ 2 / 4 - x ^ 4)]
      have heq_f : 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 * ((d : ℝ) * (7 * s0 ^ 2 / 4 - s0 ^ 4)) =
          (q : ℝ) ^ 3 * (dv : ℝ) ^ 2 * (7 * (d : ℝ) ^ 2 * (S_scale : ℝ) ^ 2 - 4 * (dv : ℝ) ^ 2) := by
        dsimp only [s0]; rw [← hqd_r]; field_simp [hd_r.ne', hSpos.ne']
      have : ((fs + q * q * q * (dv * dv) * (7 * d * d * S_scale * S_scale - 4 * (dv * dv)) : Int) : ℝ) +
          4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 *
            (∑ t : Fin 9, if i ≤ t.val then (7 * b' t ^ 2 / 4 - b' t ^ 4) else 0) =
          (fs : ℝ) + 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 *
            ((d : ℝ) * (7 * s0 ^ 2 / 4 - s0 ^ 4) +
              ∑ t : Fin 9, if i ≤ t.val then (7 * b' t ^ 2 / 4 - b' t ^ 4) else 0) := by
        push_cast; linarith only [heq_f]
      linarith only [hb'_f, this]

private theorem checkHull_sound {u : Fin 9 → ℝ} (hu : ContactVec u)
    {pts : List (Nat × Int)}
    (hpts : ∀ p ∈ pts, (p.2 : ℝ) / S_scale ≤ negPref u p.1)
    (hok : checkHull pts = true) :
    SixGoal u := by
  have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
  have hLpos : (0 : ℝ) < LCM_d := by norm_num [LCM_d]
  have hbuild : ∃ b : Fin 9 → ℝ,
      Monotone b ∧ (∀ t : Fin 9, |b t| ≤ 1 / 2) ∧ (∑ t : Fin 9, b t) = 1 ∧
      (∀ m : Nat, m < 9 → (∑ t : Fin 9, if t.val ≤ m then b t else 0) ≥ -negPref u (m + 1)) ∧
      74 * (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 <
        100 * ((LCM_d : ℝ) * (S_scale : ℝ) ^ 2 * ∑ t : Fin 9, b t ^ 2) ∧
      1195 * 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 <
        1000 * (4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 *
          ∑ t : Fin 9, (7 * b t ^ 2 / 4 - b t ^ 4)) := by
    cases pts with
    | nil =>
      simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at hok
      exfalso; rcases hok with ⟨⟨_, hts⟩, _⟩
      norm_num [LCM_d, S_scale] at hts
    | cons p rest =>
      rcases p with ⟨i, v⟩
      simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hi0, hi9⟩, hmag⟩, hrec⟩
      have hd_pos : (0 : Int) < i := by omega
      have hok0 : hullAux 0 0 (v : Int) (i : Int) ((i, v) :: rest) 0 0 = true := by
        rw [hullAux]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨by omega, hi9⟩, by simp⟩, ?_⟩, ?_⟩
        · simpa [sub_zero, Nat.sub_zero] using hmag
        · simpa [sub_zero, zero_add] using hrec
      obtain ⟨b, _, hb_mono, hb_abs, hb_sum, hb_maj, hb_t, hb_f⟩ :=
        hullAux_build hu ((i, v) :: rest) 0 0 v i 0 0 (by decide) hd_pos
          (by simp [negPref_zero]) hpts hok0
      refine ⟨b, fun t₁ t₂ h12 => hb_mono t₁ t₂ (Nat.zero_le _) h12,
        fun t => hb_abs t (Nat.zero_le _), ?_, ?_, ?_, ?_⟩
      · simpa using hb_sum
      · intro m hm; simpa using hb_maj m (Nat.zero_le m) hm
      · simpa using hb_t
      · simpa using hb_f
  obtain ⟨b, hb_mono, hb_abs, hb_sum, hb_maj, hts, hfs⟩ := hbuild
  have hT : 74 / 100 < ∑ t : Fin 9, b t ^ 2 := by
    have hpos : 0 < (LCM_d : ℝ) * (S_scale : ℝ) ^ 2 := by positivity
    nlinarith only [hts, hpos]
  have hF : 1195 / 1000 < ∑ t : Fin 9, (7 * b t ^ 2 / 4 - b t ^ 4) := by
    have hpos : 0 < 4 * (LCM_d : ℝ) ^ 3 * (S_scale : ℝ) ^ 4 := by positivity
    nlinarith only [hfs, hpos]
  refine six_goal_of_majorant hu hb_mono hb_abs hb_sum ?_ hT hF
  intro m hm
  have hnp : (∑ t : Fin 9, if t.val ≤ m then u t else 0) = -negPref u (m + 1) := by
    simp only [negPref, neg_neg]
    apply Finset.sum_congr rfl; intro t _
    have : t.val ≤ m ↔ t.val < m + 1 := Nat.le_iff_lt_add_one
    simp [this]
  rw [hnp]; exact hb_maj m hm

/-! ### 6. Main subdivision tree soundness theorem -/

private lemma checkVerts_sound {two : Bool} {G : List Nat} {u : Fin 9 → ℝ} (hu : ContactVec u)
    {a A b B c C e E : Int} {v w V W : ℝ}
    (hv0 : (a : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B : ℝ) / N_grid)
    (hV0 : two = true → (c : ℝ) / N_grid ≤ V) (hV1 : two = true → V ≤ (C : ℝ) / N_grid)
    (hW0 : two = true → (e : ℝ) / N_grid ≤ W) (hW1 : two = true → W ≤ (E : ℝ) / N_grid)
    (hgap : ∀ k ∈ G,
      (if !two then prefixF v w (k - 1)
       else min (prefixF v w (k - 1)) (prefixF V W (k - 1))) ≤ negPref u k)
    {verts : List (Nat × Int × VertJust)}
    (hok : checkVerts two G a A b B c C e E verts = true) :
    ∀ p ∈ verts.map (fun (i, y, _) => (i, y)), (p.2 : ℝ) / S_scale ≤ negPref u p.1 := by
  simp only [checkVerts, List.all_eq_true] at hok
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨i, y, just⟩, hmem, rfl⟩
  have hv := hok (i, y, just) hmem
  cases just with
  | gap k alt1 alt2 =>
    simp only [checkVert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hkG, hi_cond⟩, hb1⟩, hb2⟩
    have h1 : (y : ℝ) / S_scale ≤ prefixF v w k := bernLoOk_sound hv0 hv1 hw0 hw1 hb1
    have hlow : (y : ℝ) / S_scale ≤ negPref u (k + 1) := by
      cases two
      · have hg := hgap (k + 1) hkG
        simp only [Bool.not_false, ↓reduceIte, Nat.add_sub_cancel] at hg
        exact h1.trans hg
      · simp only [↓reduceIte] at hb2
        have h2 : (y : ℝ) / S_scale ≤ prefixF V W k :=
          bernLoOk_sound (hV0 rfl) (hV1 rfl) (hW0 rfl) (hW1 rfl) hb2
        have hg := hgap (k + 1) hkG
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hg
        exact (le_min h1 h2).trans hg
    rcases hi_cond with rfl | ⟨rfl, hk3⟩
    · exact hlow
    · have hk8 : k + 1 ≤ 9 := by
        simp only [bernLoOk, Bool.and_eq_true, decide_eq_true_eq] at hb1; omega
      exact hlow.trans (negPref_ge_of_ge4 hu (by omega) hk8)
  | three alt1 alt2 f0 =>
    simp only [checkVert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨h1G, hi46⟩, hf_lo⟩, hf_hi⟩, hb1⟩, hb2⟩, hy_le⟩
    have hSpos : (0 : ℝ) < S_scale := by norm_num [S_scale]
    have h1 : (f0 : ℝ) / S_scale ≤ prefixF v w 0 := bernLoOk_sound hv0 hv1 hw0 hw1 hb1
    have hf_le_n : (f0 : ℝ) / S_scale ≤ -u 0 := by
      have hnp1 : negPref u 1 = -u 0 := by simp [negPref, Fin.sum_univ_succ]
      rw [← hnp1]
      cases two
      · have hg := hgap 1 h1G
        simp only [Bool.not_false, ↓reduceIte, Nat.sub_self] at hg
        exact h1.trans hg
      · simp only [↓reduceIte] at hb2
        have h2 : (f0 : ℝ) / S_scale ≤ prefixF V W 0 :=
          bernLoOk_sound (hV0 rfl) (hV1 rfl) (hW0 rfl) (hW1 rfl) hb2
        have hg := hgap 1 h1G
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_self] at hg
        exact (le_min h1 h2).trans hg
    have hf_395 : (395 : ℝ) / 1000 ≤ (f0 : ℝ) / S_scale := by
      have h : (395 : ℝ) * S_scale ≤ 1000 * f0 := by exact_mod_cast hf_lo
      rw [div_le_div_iff₀ (by norm_num) hSpos]; linarith only [h]
    have hn_hi : -u 0 ≤ 1 / 2 := by linarith only [hu.first_ge]
    have h395 := hu.three_395 (hf_395.trans hf_le_n)
    have hN6_ge : 3 * (-u 0) - (22 / 10) * (1 - 2 * (-u 0)) ^ 2 - 1 ≤ negPref u 6 := by
      have hsum : u 6 + u 7 + u 8 - 1 = negPref u 6 := by
        have ht := hu.sum_one
        have ht' : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 = 1 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.isValue, add_zero] at ht
          linarith only [ht]
        have hnp : negPref u 6 = -(u 0 + u 1 + u 2 + u 3 + u 4 + u 5) := by
          simp only [negPref, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc,
            Fin.val_zero, Fin.val_succ, Fin.isValue]
          norm_num; ring
        linarith only [ht', hnp]
      linarith only [h395, hsum]
    have hy_r : (y : ℝ) / S_scale ≤ 3 * ((f0 : ℝ) / S_scale) -
        (22 / 10) * (1 - 2 * ((f0 : ℝ) / S_scale)) ^ 2 - 1 := by
      have h : (10 : ℝ) * S_scale * (y + S_scale - 3 * f0) ≤
          -22 * (S_scale - 2 * f0) * (S_scale - 2 * f0) := by exact_mod_cast hy_le
      field_simp [hSpos.ne']
      nlinarith only [h, hSpos]
    have hmono := three_395_mono hf_395 hf_le_n hn_hi
    have hy_6 : (y : ℝ) / S_scale ≤ negPref u 6 := hy_r.trans (hmono.trans hN6_ge)
    rcases hi46 with rfl | rfl
    · exact hy_6.trans (negPref_ge_of_ge4 hu (by decide) (by decide))
    · exact hy_6

private lemma tightenOk_sound {two : Bool} {a' A b B' c C b' e' E' : Int}
    {v w V W : ℝ}
    (ha'_nn : 0 ≤ a') (hv_nn : 0 ≤ v) (hc_nn : 0 ≤ c)
    (hv0 : (a' : ℝ) / N_grid ≤ v) (hv1 : v ≤ (A : ℝ) / N_grid)
    (hw0 : (b : ℝ) / N_grid ≤ w) (hw1 : w ≤ (B' : ℝ) / N_grid)
    (hV0 : two = true → (c : ℝ) / N_grid ≤ V) (hV1 : two = true → V ≤ (C : ℝ) / N_grid)
    (hW_nn : two = true → 0 ≤ W) (hW_le_V : two = true → W ≤ V)
    (hvw_sq : two = true → v ^ 2 ≤ w)
    (hW_le_V2 : two = true → W ≤ V ^ 2)
    (hW_eq : two = true → W = 2 * v * V - w)
    (hok : tightenOk two a' A b B' c C b' e' E' = true) :
    (b' : ℝ) / N_grid ≤ w ∧
    (two = true → (e' : ℝ) / N_grid ≤ W ∧ W ≤ (E' : ℝ) / N_grid) := by
  have hNpos : (0 : ℝ) < N_grid := by norm_num [N_grid]
  cases two
  · simp only [tightenOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨rfl, _⟩, _⟩
    exact ⟨hw0, fun h => by cases h⟩
  · simp only [tightenOk, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hb_ub⟩, _⟩, he_ub⟩, _⟩, hE_lb⟩
    have ha'_r : (0 : ℝ) ≤ a' := by exact_mod_cast ha'_nn
    have hbw : (b' : ℝ) / N_grid ≤ w := by
      have hmax : (b' : ℝ) * N_grid ≤ max ((b : ℝ) * N_grid) ((a' : ℝ) ^ 2) := by
        have h : (b' : ℝ) * N_grid ≤ ((max (b * N_grid) (a' * a') : Int) : ℝ) := by exact_mod_cast hb_ub
        simpa [Int.cast_max, sq] using h
      rcases le_max_iff.mp hmax with h1 | h2
      · exact (div_le_div_of_nonneg_right (by nlinarith only [h1, hNpos]) hNpos.le).trans hw0
      · have hv_sq : (a' : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 ≤ v ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg ha'_r hNpos.le) hv0 2
        have : (b' : ℝ) / N_grid ≤ (a' : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hNpos (sq_pos_of_pos hNpos)]; nlinarith only [h2, hNpos]
        exact this.trans (hv_sq.trans (hvw_sq rfl))
    refine ⟨hbw, fun _ => ⟨?_, ?_⟩⟩
    · have hmax : (e' : ℝ) * N_grid ≤ max 0 (2 * (a' : ℝ) * c - (B' : ℝ) * N_grid) := by
        have h : (e' : ℝ) * N_grid ≤ ((max 0 (2 * a' * c - B' * N_grid) : Int) : ℝ) := by
          exact_mod_cast he_ub
        simpa [Int.cast_max] using h
      rcases le_max_iff.mp hmax with h1 | h2
      · have : (e' : ℝ) / N_grid ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith only [h1, hNpos]) hNpos.le
        exact this.trans (hW_nn rfl)
      · have hc_r : (0 : ℝ) ≤ c := by exact_mod_cast hc_nn
        have hlow : (2 * (a' : ℝ) * c - (B' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 ≤ 2 * v * V - w := by
          have h1 : 2 * ((a' : ℝ) / N_grid) * ((c : ℝ) / N_grid) ≤ 2 * v * V :=
            mul_le_mul (by linarith only [hv0]) (hV0 rfl) (div_nonneg hc_r hNpos.le) (by linarith only [hv_nn])
          linarith only [hw1, h1, show (2 * (a' : ℝ) * c - (B' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 =
              2 * ((a' : ℝ) / N_grid) * ((c : ℝ) / N_grid) - (B' : ℝ) / N_grid by
            field_simp [hNpos.ne']]
        have : (e' : ℝ) / N_grid ≤ (2 * (a' : ℝ) * c - (B' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hNpos (sq_pos_of_pos hNpos)]; nlinarith only [h2, hNpos]
        rw [hW_eq rfl]; exact this.trans hlow
    · rcases hE_lb with (hC | hC2) | hAC
      · have : (C : ℝ) ≤ E' := by exact_mod_cast hC
        exact (hW_le_V rfl).trans ((hV1 rfl).trans (div_le_div_of_nonneg_right this hNpos.le))
      · have h1 : (C : ℝ) ^ 2 ≤ (E' : ℝ) * N_grid := by
          have : ((C * C : Int) : ℝ) ≤ ((E' * N_grid : Int) : ℝ) := by exact_mod_cast hC2
          simpa [sq] using this
        have h2 : V ^ 2 ≤ (C : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ ((hW_nn rfl).trans (hW_le_V rfl)) (hV1 rfl) 2
        have h3 : (C : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 ≤ (E' : ℝ) / N_grid := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]; nlinarith only [h1, hNpos]
        exact (hW_le_V2 rfl).trans (h2.trans h3)
      · have h1 : 2 * (A : ℝ) * C - (b' : ℝ) * N_grid ≤ (E' : ℝ) * N_grid := by
          exact_mod_cast hAC
        have hV_nn : 0 ≤ V := (hW_nn rfl).trans (hW_le_V rfl)
        have hW_ub : W ≤ (2 * (A : ℝ) * C - (b' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 := by
          rw [hW_eq rfl]
          have h2 : 2 * v * V ≤ 2 * ((A : ℝ) / N_grid) * ((C : ℝ) / N_grid) :=
            mul_le_mul (by linarith only [hv1]) (hV1 rfl) hV_nn (by linarith only [hv_nn, hv1])
          linarith only [hbw, h2, show (2 * (A : ℝ) * C - (b' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 =
              2 * ((A : ℝ) / N_grid) * ((C : ℝ) / N_grid) - (b' : ℝ) / N_grid by
            field_simp [hNpos.ne']]
        have h3 : (2 * (A : ℝ) * C - (b' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 ≤ (E' : ℝ) / N_grid := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]; nlinarith only [h1, hNpos]
        exact hW_ub.trans h3

private lemma int_max_div (a b : Int) {c : ℝ} (hc : 0 ≤ c) :
    ((max a b : Int) : ℝ) / c = max ((a : ℝ) / c) ((b : ℝ) / c) := by
  rw [Int.cast_max]; exact (max_div_div_right hc (a : ℝ) (b : ℝ)).symm

private lemma int_min_div (a b : Int) {c : ℝ} (hc : 0 ≤ c) :
    ((min a b : Int) : ℝ) / c = min ((a : ℝ) / c) ((b : ℝ) / c) := by
  rw [Int.cast_min]; exact (min_div_div_right hc (a : ℝ) (b : ℝ)).symm

theorem checkTree_sound {two : Bool} {G : List Nat} {u : Fin 9 → ℝ}
    {a b c h : Int} {t : CertTree}
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (hc_nn : 0 ≤ c)
    (hG_ok : ∀ k ∈ G, 1 ≤ k ∧ k ≤ 6)
    (hok : checkTree two G a b c h t = true)
    (hhyp : ContactVec u ∧
      if !two then
        ∃ v w : ℝ,
          0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧
          (a : ℝ) / N_grid ≤ v ∧ v ≤ ((a + h : Int) : ℝ) / N_grid ∧
          (b : ℝ) / N_grid ≤ w ∧ w ≤ ((b + h : Int) : ℝ) / N_grid ∧
          66 / 100 ≤ v ^ 2 + w ^ 2 ∧
          (1 ≤ v * (v + w) ∨ (G.getLast? = some 6 ∧ v ^ 2 ≤ w)) ∧
          NoDom G v w ∧
          (∀ k ∈ G, prefixF v w (k - 1) ≤ negPref u k)
      else
        ∃ v w V W : ℝ,
          0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧
          0 ≤ W ∧ W ≤ V ∧ V ≤ 1 ∧
          (a : ℝ) / N_grid ≤ v ∧ v ≤ ((a + h : Int) : ℝ) / N_grid ∧
          (b : ℝ) / N_grid ≤ w ∧ w ≤ ((b + h : Int) : ℝ) / N_grid ∧
          (c : ℝ) / N_grid ≤ V ∧ V ≤ ((c + h : Int) : ℝ) / N_grid ∧
          66 / 100 ≤ v ^ 2 + w ^ 2 ∧
          66 / 100 ≤ V ^ 2 + W ^ 2 ∧
          v ^ 2 ≤ w ∧ W ≤ V ^ 2 ∧ W = 2 * v * V - w ∧ 1 ≤ V * (V + W) ∧
          NoDom G v w ∧ NoDom G V W ∧
          (∀ k ∈ G, min (prefixF v w (k - 1)) (prefixF V W (k - 1)) ≤ negPref u k)) :
    SixGoal u := by
  have hNpos : (0 : ℝ) < N_grid := by norm_num [N_grid]
  have hNsq : (0 : ℝ) < (N_grid : ℝ) ^ 2 := sq_pos_of_pos hNpos
  induction t generalizing a b c h with
  | geom =>
    simp only [checkTree, geomDead] at hok
    rcases hhyp with ⟨_, hvw⟩
    set A := a + h; set B := b + h; set C := c + h
    set a' := max a b; set B' := min B A
    cases two
    · simp only [Bool.not_false, ↓reduceIte] at hvw
      obtain ⟨v, w, hw0, hwv, _, hva, hvA, hwb, hwB, h66, hord, _, _⟩ := hvw
      by_cases hdead : A < b ∨ 100 * (A * A + B * B) < 66 * N_grid * N_grid
      · rcases hdead with hAb | hball
        · have : (A : ℝ) / N_grid < (b : ℝ) / N_grid :=
            div_lt_div_of_pos_right (by exact_mod_cast hAb) hNpos
          linarith only [hvA, hwb, hwv, this]
        · have h1 : (100 : ℝ) * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) < 66 * (N_grid : ℝ) ^ 2 := by
            have : ((100 * (A * A + B * B) : Int) : ℝ) < ((66 * N_grid * N_grid : Int) : ℝ) := by
              exact_mod_cast hball
            push_cast at this; linarith only [this]
          have hv_nn : 0 ≤ v := hw0.trans hwv
          have hvs : v ^ 2 ≤ ((A : ℝ) / N_grid) ^ 2 := pow_le_pow_left₀ hv_nn hvA 2
          have hws : w ^ 2 ≤ ((B : ℝ) / N_grid) ^ 2 := pow_le_pow_left₀ hw0 hwB 2
          rw [div_pow] at hvs hws
          have : 100 * (v ^ 2 + w ^ 2) * (N_grid : ℝ) ^ 2 ≤ 100 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by
            have h := add_le_add hvs hws
            have h' := mul_le_mul_of_nonneg_right h hNsq.le
            field_simp [hNsq.ne'] at h'; linarith only [h']
          nlinarith only [h1, h66, this, hNsq]
      · push Not at hdead
        have h1' : ¬(A < b || 100 * (A * A + B * B) < 66 * N_grid * N_grid) = true := by
          simp [hdead.1.not_gt, hdead.2.not_gt]
        simp only [hdead.1.not_gt, hdead.2.not_gt, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_eq_true,
          Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
        rcases hok with ⟨hAB, h6⟩
        have hvwB' : w ≤ (B' : ℝ) / N_grid := by
          dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
        have hAB_r : (A : ℝ) * ((A : ℝ) + (B' : ℝ)) < (N_grid : ℝ) ^ 2 := by
          have : ((A * (A + B') : Int) : ℝ) < ((N_grid * N_grid : Int) : ℝ) := by exact_mod_cast hAB
          push_cast at this; linarith only [this]
        have hv_nn : 0 ≤ v := hw0.trans hwv
        have hmul_lt : v * (v + w) < 1 := by
          have h1 : v * (v + w) ≤ ((A : ℝ) / N_grid) * ((A : ℝ) / N_grid + (B' : ℝ) / N_grid) :=
            mul_le_mul hvA (add_le_add hvA hvwB') (add_nonneg hv_nn hw0) (hv_nn.trans hvA)
          have h2 : ((A : ℝ) / N_grid) * ((A : ℝ) / N_grid + (B' : ℝ) / N_grid) < 1 := by
            rw [← add_div, div_mul_div_comm, ← sq, div_lt_one hNsq]; exact hAB_r
          exact h1.trans_lt h2
        rcases hord with hge1 | ⟨hlast, hsq⟩
        · linarith only [hge1, hmul_lt]
        · rcases h6 with hne | hBlt
          · exact (hne hlast).elim
          · have hBlt_r : (B' : ℝ) * N_grid < (a' : ℝ) ^ 2 := by
              have : ((B' * N_grid : Int) : ℝ) < ((a' * a' : Int) : ℝ) := by exact_mod_cast hBlt
              push_cast at this; linarith only [this]
            have ha'_le : (a' : ℝ) / N_grid ≤ v := by
              dsimp only [a']; rw [int_max_div a b hNpos.le]
              exact max_le hva (hwb.trans hwv)
            have ha'_nn : 0 ≤ (a' : ℝ) / N_grid ∨ (a' : ℝ) / N_grid < 0 := le_or_gt _ _
            have h1 : ((a' : ℝ) / N_grid) ^ 2 ≤ v ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (by exact_mod_cast (le_max_of_le_left ha_nn)) hNpos.le) ha'_le 2
            have h2 : (B' : ℝ) / N_grid < ((a' : ℝ) / N_grid) ^ 2 := by
              rw [div_pow, div_lt_div_iff₀ hNpos hNsq]; nlinarith only [hBlt_r, hNpos]
            linarith only [hsq, hvwB', h1, h2]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw
      obtain ⟨v, w, V, W, hw0, hwv, _, hW0, hWV, _, hva, hvA, hwb, hwB, hVc, hVC,
              h66, _, hvw2, hWV2, hWeq, hVW1, _, _, _⟩ := hvw
      have hv_nn : 0 ≤ v := hw0.trans hwv
      have hV_nn : 0 ≤ V := hW0.trans hWV
      by_cases hdead : A < b ∨ 100 * (A * A + B * B) < 66 * N_grid * N_grid
      · rcases hdead with hAb | hball
        · have : (A : ℝ) / N_grid < (b : ℝ) / N_grid :=
            div_lt_div_of_pos_right (by exact_mod_cast hAb) hNpos
          linarith only [hvA, hwb, hwv, this]
        · have h1 : (100 : ℝ) * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) < 66 * (N_grid : ℝ) ^ 2 := by
            have : ((100 * (A * A + B * B) : Int) : ℝ) < ((66 * N_grid * N_grid : Int) : ℝ) := by
              exact_mod_cast hball
            push_cast at this; linarith only [this]
          have hvs : v ^ 2 ≤ ((A : ℝ) / N_grid) ^ 2 := pow_le_pow_left₀ hv_nn hvA 2
          have hws : w ^ 2 ≤ ((B : ℝ) / N_grid) ^ 2 := pow_le_pow_left₀ hw0 hwB 2
          rw [div_pow] at hvs hws
          have : 100 * (v ^ 2 + w ^ 2) * (N_grid : ℝ) ^ 2 ≤ 100 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by
            have h := add_le_add hvs hws
            have h' := mul_le_mul_of_nonneg_right h hNsq.le
            field_simp [hNsq.ne'] at h'; linarith only [h']
          nlinarith only [h1, h66, this, hNsq]
      · push Not at hdead
        simp only [hdead.1.not_gt, hdead.2.not_gt, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.or_eq_true,
          decide_eq_true_eq] at hok
        have hvwB' : w ≤ (B' : ℝ) / N_grid := by
          dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
        have ha'_le : (a' : ℝ) / N_grid ≤ v := by
          dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
        have hB'nn : 0 ≤ (B' : ℝ) := by
          have : 0 ≤ (B' : ℝ) / N_grid := hw0.trans hvwB'
          rw [le_div_iff₀ hNpos] at this; linarith only [this]
        by_cases hdead2 : B' * N_grid < a' * a' ∨ 2 * C * C < N_grid * N_grid
        · rcases hdead2 with hBa | hC2
          · have hBa_r : (B' : ℝ) * N_grid < (a' : ℝ) ^ 2 := by
              have : ((B' * N_grid : Int) : ℝ) < ((a' * a' : Int) : ℝ) := by exact_mod_cast hBa
              push_cast at this; linarith only [this]
            have h1 : (a' : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 ≤ v ^ 2 := by
              rw [← div_pow]
              exact pow_le_pow_left₀ (div_nonneg (by exact_mod_cast (le_max_of_le_left ha_nn)) hNpos.le) ha'_le 2
            have h2 : (B' : ℝ) / N_grid < (a' : ℝ) ^ 2 / (N_grid : ℝ) ^ 2 := by
              rw [div_lt_div_iff₀ hNpos hNsq]; nlinarith only [hBa_r, hNpos]
            linarith only [hvw2, hvwB', h1, h2]
          · have hC2_r : 2 * (C : ℝ) ^ 2 < (N_grid : ℝ) ^ 2 := by
              have : ((2 * C * C : Int) : ℝ) < ((N_grid * N_grid : Int) : ℝ) := by exact_mod_cast hC2
              push_cast at this; linarith only [this]
            have hV2_le : V ^ 2 ≤ ((C : ℝ) / N_grid) ^ 2 := pow_le_pow_left₀ hV_nn hVC 2
            have hV2_lt : V ^ 2 < 1 / 2 := by
              rw [div_pow] at hV2_le
              have : ((C : ℝ) ^ 2) / (N_grid : ℝ) ^ 2 < 1 / 2 := by
                rw [div_lt_div_iff₀ hNsq (by norm_num)]; linarith only [hC2_r]
              exact hV2_le.trans_lt this
            have hV1 : V ≤ 1 := by linarith only [show V ≤ 1 from by assumption]
            have hV_VW : V * (V + W) ≤ 2 * V ^ 2 := by nlinarith only [hWV2, hV_nn, hV1]
            linarith only [hVW1, hV_VW, hV2_lt]
        · push Not at hdead2
          rw [if_neg (by rintro (h | h); exact hdead2.1.not_gt h; exact hdead2.2.not_gt h)] at hok
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          have hW_lo : ((2 * a' * c - B' * N_grid : Int) : ℝ) / (N_grid : ℝ) ^ 2 ≤ W := by
            rw [hWeq]; push_cast
            have : (2 * (a' : ℝ) * c - (B' : ℝ) * N_grid) / (N_grid : ℝ) ^ 2 =
                2 * ((a' : ℝ) / N_grid) * ((c : ℝ) / N_grid) - (B' : ℝ) / N_grid := by
              field_simp [hNpos.ne']
            rw [this]
            have hmul : 2 * ((a' : ℝ) / N_grid) * ((c : ℝ) / N_grid) ≤ 2 * v * V :=
              mul_le_mul (by linarith only [ha'_le]) hVc
                (div_nonneg (by exact_mod_cast hc_nn) hNpos.le) (by linarith only [hv_nn])
            linarith only [hmul, hvwB']
          have hmaxB_le : ((max (b * N_grid) (a' * a') : Int) : ℝ) / (N_grid : ℝ) ^ 2 ≤ w := by
            rw [int_max_div _ _ hNsq.le]
            apply max_le
            · rw [show ((b * N_grid : Int) : ℝ) / (N_grid : ℝ) ^ 2 = (b : ℝ) / N_grid by
                push_cast; field_simp [hNpos.ne']]; exact hwb
            · rw [show ((a' * a' : Int) : ℝ) / (N_grid : ℝ) ^ 2 = ((a' : ℝ) / N_grid) ^ 2 by
                push_cast; field_simp [hNpos.ne']]
              have ha'_nn : 0 ≤ (a' : ℝ) := by exact_mod_cast (le_max_of_le_left ha_nn)
              exact (pow_le_pow_left₀ (div_nonneg ha'_nn hNpos.le) ha'_le 2).trans hvw2
          set hiW : Int := min (C * N_grid) (min (C * C) (2 * A * C - max (b * N_grid) (a' * a')))
          have hW_hi : W ≤ (hiW : ℝ) / (N_grid : ℝ) ^ 2 := by
            dsimp only [hiW]; rw [int_min_div _ _ hNsq.le, int_min_div _ _ hNsq.le]
            apply le_min
            · rw [show ((C * N_grid : Int) : ℝ) / (N_grid : ℝ) ^ 2 = (C : ℝ) / N_grid by
                push_cast; field_simp [hNpos.ne']]; exact hWV.trans hVC
            apply le_min
            · rw [show ((C * C : Int) : ℝ) / (N_grid : ℝ) ^ 2 = ((C : ℝ) / N_grid) ^ 2 by
                push_cast; field_simp [hNpos.ne']]
              exact hWV2.trans (pow_le_pow_left₀ hV_nn hVC 2)
            · rw [hWeq, show ((2 * A * C - max (b * N_grid) (a' * a') : Int) : ℝ) / (N_grid : ℝ) ^ 2 =
                  2 * ((A : ℝ) / N_grid) * ((C : ℝ) / N_grid) -
                  ((max (b * N_grid) (a' * a') : Int) : ℝ) / (N_grid : ℝ) ^ 2 by
                push_cast; field_simp [hNpos.ne']]
              have hmul : 2 * v * V ≤ 2 * ((A : ℝ) / N_grid) * ((C : ℝ) / N_grid) := by
                nlinarith only [hvA, hVC, hv_nn, hV_nn]
              linarith only [hmul, hmaxB_le]
          rcases hok with hbad | hprod
          · have : (hiW : ℝ) < ((2 * a' * c - B' * N_grid : Int) : ℝ) := by exact_mod_cast hbad
            have : (hiW : ℝ) / (N_grid : ℝ) ^ 2 < ((2 * a' * c - B' * N_grid : Int) : ℝ) / (N_grid : ℝ) ^ 2 :=
              div_lt_div_of_pos_right this hNsq
            linarith only [hW_lo, hW_hi, this]
          · have hprod_r : (C : ℝ) * ((C : ℝ) * N_grid + (hiW : ℝ)) < (N_grid : ℝ) ^ 3 := by
              have : ((C * (C * N_grid + hiW) : Int) : ℝ) < ((N_grid * N_grid * N_grid : Int) : ℝ) := by
                exact_mod_cast hprod
              push_cast at this; linarith only [this]
            have hmul : V * (V + W) ≤ ((C : ℝ) / N_grid) * ((C : ℝ) / N_grid + (hiW : ℝ) / (N_grid : ℝ) ^ 2) :=
              mul_le_mul hVC (add_le_add hVC hW_hi) (add_nonneg hV_nn hW0) (hV_nn.trans hVC)
            have hlt1 : ((C : ℝ) / N_grid) * ((C : ℝ) / N_grid + (hiW : ℝ) / (N_grid : ℝ) ^ 2) < 1 := by
              have : ((C : ℝ) / N_grid) * ((C : ℝ) / N_grid + (hiW : ℝ) / (N_grid : ℝ) ^ 2) =
                  (C : ℝ) * ((C : ℝ) * N_grid + (hiW : ℝ)) / (N_grid : ℝ) ^ 3 := by
                field_simp [hNpos.ne']
              rw [this, div_lt_one (pow_pos hNpos 3)]; exact hprod_r
            linarith only [hVW1, hmul, hlt1]
  | dom1 b' e' E' i j his =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨_, _⟩, _⟩, htight⟩, hdom⟩
    rcases hhyp with ⟨_, hvw⟩
    set A := a + h; set B := b + h; set C := c + h
    set a' := max a b; set B' := min B A
    cases two
    · simp only [Bool.not_false, ↓reduceIte] at hvw
      obtain ⟨v, w, hw0, hwv, _, hva, hvA, hwb, hwB, _, _, hnd, _⟩ := hvw
      have hva' : (a' : ℝ) / N_grid ≤ v := by
        dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
      have hwB' : w ≤ (B' : ℝ) / N_grid := by
        dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
      simp only [tightenOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at htight
      rcases htight with ⟨⟨rfl, _⟩, _⟩
      obtain ⟨hji, hi16, hlt⟩ := checkDomList_aux hva' hvA hwb hwB' hdom
      obtain ⟨k, hkG, hkge⟩ := hnd i j hji hi16
      linarith only [hlt k hkG, hkge]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw
      obtain ⟨v, w, V, W, hw0, hwv, _, hW0, hWV, _, hva, hvA, hwb, hwB, hVc, hVC,
              _, _, hvw2, hWV2, hWeq, _, hnd1, _, _⟩ := hvw
      have hva' : (a' : ℝ) / N_grid ≤ v := by
        dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
      have hwB' : w ≤ (B' : ℝ) / N_grid := by
        dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
      have hbw' := (tightenOk_sound (le_max_of_le_left ha_nn) (hw0.trans hwv) hc_nn hva' hvA hwb hwB'
        (fun _ => hVc) (fun _ => hVC)
        (fun _ => hW0) (fun _ => hWV) (fun _ => hvw2) (fun _ => hWV2) (fun _ => hWeq) htight).1
      obtain ⟨hji, hi16, hlt⟩ := checkDomList_aux hva' hvA hbw' hwB' hdom
      obtain ⟨k, hkG, hkge⟩ := hnd1 i j hji hi16
      linarith only [hlt k hkG, hkge]
  | dom2 b' e' E' i j his =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨htwo, _⟩, _⟩, _⟩, _⟩, _⟩, htight⟩, hdom⟩
    subst htwo
    rcases hhyp with ⟨_, hvw⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw
    obtain ⟨v, w, V, W, hw0, hwv, _, hW0, hWV, _, hva, hvA, hwb, hwB, hVc, hVC,
            _, _, hvw2, hWV2, hWeq, _, _, hnd2, _⟩ := hvw
    set A := a + h; set B := b + h; set C := c + h
    set a' := max a b; set B' := min B A
    have hva' : (a' : ℝ) / N_grid ≤ v := by
      dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
    have hwB' : w ≤ (B' : ℝ) / N_grid := by
      dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
    have hWbd := (tightenOk_sound (le_max_of_le_left ha_nn) (hw0.trans hwv) hc_nn hva' hvA hwb hwB'
      (fun _ => hVc) (fun _ => hVC)
      (fun _ => hW0) (fun _ => hWV) (fun _ => hvw2) (fun _ => hWV2) (fun _ => hWeq) htight).2 rfl
    obtain ⟨hji, hi16, hlt⟩ := checkDomList_aux hVc hVC hWbd.1 hWbd.2 hdom
    obtain ⟨k, hkG, hkge⟩ := hnd2 i j hji hi16
    linarith only [hlt k hkG, hkge]
  | prove b' e' E' verts =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, htight⟩, hverts⟩, hhull⟩
    rcases hhyp with ⟨hu, hvw⟩
    set A := a + h; set B := b + h; set C := c + h
    set a' := max a b; set B' := min B A
    cases two
    · simp only [Bool.not_false, ↓reduceIte] at hvw
      obtain ⟨v, w, hw0, hwv, _, hva, hvA, hwb, hwB, _, _, _, hgap⟩ := hvw
      have hva' : (a' : ℝ) / N_grid ≤ v := by
        dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
      have hwB' : w ≤ (B' : ℝ) / N_grid := by
        dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
      simp only [tightenOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at htight
      rcases htight with ⟨⟨rfl, _⟩, _⟩
      have hpts := checkVerts_sound (V := 0) (W := 0) hu hva' hvA hwb hwB'
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (by simpa using hgap) hverts
      exact checkHull_sound hu hpts hhull
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw
      obtain ⟨v, w, V, W, hw0, hwv, _, hW0, hWV, _, hva, hvA, hwb, hwB, hVc, hVC,
              _, _, hvw2, hWV2, hWeq, _, _, _, hgap⟩ := hvw
      have hva' : (a' : ℝ) / N_grid ≤ v := by
        dsimp only [a']; rw [int_max_div a b hNpos.le]; exact max_le hva (hwb.trans hwv)
      have hwB' : w ≤ (B' : ℝ) / N_grid := by
        dsimp only [B']; rw [int_min_div B A hNpos.le]; exact le_min hwB (hwv.trans hvA)
      have ht := tightenOk_sound (le_max_of_le_left ha_nn) (hw0.trans hwv) hc_nn hva' hvA hwb hwB'
        (fun _ => hVc) (fun _ => hVC)
        (fun _ => hW0) (fun _ => hWV) (fun _ => hvw2) (fun _ => hWV2) (fun _ => hWeq) htight
      have hWbd := ht.2 rfl
      have hpts := checkVerts_sound hu hva' hvA ht.1 hwB'
        (fun _ => hVc) (fun _ => hVC) (fun _ => hWbd.1) (fun _ => hWbd.2)
        (by simpa using hgap) hverts
      exact checkHull_sound hu hpts hhull
  | split4 t00 t01 t10 t11 ih00 ih01 ih10 ih11 =>
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨htwo, h2m⟩, _⟩, h00⟩, h01⟩, h10⟩, h11⟩
    subst htwo
    rcases hhyp with ⟨hu, hvw⟩
    simp only [Bool.not_false, ↓reduceIte] at hvw
    obtain ⟨v, w, hw0, hwv, hv1, hva, hvA, hwb, hwB, h66, hord, hnd, hgap⟩ := hvw
    have hsum : (a + h : Int) = a + h / 2 + h / 2 := by linarith only [h2m]
    have hsumB : (b + h : Int) = b + h / 2 + h / 2 := by linarith only [h2m]
    have hm_nn : 0 ≤ h / 2 := by omega
    by_cases hv_le : v ≤ ((a + h / 2 : Int) : ℝ) / N_grid
    · by_cases hw_le : w ≤ ((b + h / 2 : Int) : ℝ) / N_grid
      · exact ih00 ha_nn hb_nn le_rfl h00 ⟨hu, v, w, hw0, hwv, hv1, hva, hv_le, hwb, hw_le, h66, hord, hnd, hgap⟩
      · exact ih01 ha_nn (by omega) le_rfl h01 ⟨hu, v, w, hw0, hwv, hv1, hva, hv_le, le_of_not_ge hw_le,
          by rwa [← hsumB], h66, hord, hnd, hgap⟩
    · by_cases hw_le : w ≤ ((b + h / 2 : Int) : ℝ) / N_grid
      · exact ih10 (by omega) hb_nn le_rfl h10 ⟨hu, v, w, hw0, hwv, hv1, le_of_not_ge hv_le, by rwa [← hsum],
          hwb, hw_le, h66, hord, hnd, hgap⟩
      · exact ih11 (by omega) (by omega) le_rfl h11 ⟨hu, v, w, hw0, hwv, hv1, le_of_not_ge hv_le, by rwa [← hsum],
          le_of_not_ge hw_le, by rwa [← hsumB], h66, hord, hnd, hgap⟩
  | split8 t000 t001 t010 t011 t100 t101 t110 t111 ih000 ih001 ih010 ih011 ih100 ih101 ih110 ih111 =>
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htwo, h2m⟩, _⟩, h000⟩, h001⟩, h010⟩, h011⟩, h100⟩, h101⟩, h110⟩, h111⟩
    subst htwo
    rcases hhyp with ⟨hu, hvw⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw
    obtain ⟨v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, hva, hvA, hwb, hwB, hVc, hVC,
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩ := hvw
    have hsum : (a + h : Int) = a + h / 2 + h / 2 := by linarith only [h2m]
    have hsumB : (b + h : Int) = b + h / 2 + h / 2 := by linarith only [h2m]
    have hsumC : (c + h : Int) = c + h / 2 + h / 2 := by linarith only [h2m]
    have hm_nn : 0 ≤ h / 2 := by omega
    by_cases hv_le : v ≤ ((a + h / 2 : Int) : ℝ) / N_grid
    · by_cases hw_le : w ≤ ((b + h / 2 : Int) : ℝ) / N_grid
      · by_cases hV_le : V ≤ ((c + h / 2 : Int) : ℝ) / N_grid
        · exact ih000 ha_nn hb_nn hc_nn h000 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, hva, hv_le,
            hwb, hw_le, hVc, hV_le, h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
        · exact ih001 ha_nn hb_nn (by omega) h001 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, hva, hv_le,
            hwb, hw_le, le_of_not_ge hV_le, by rwa [← hsumC],
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
      · by_cases hV_le : V ≤ ((c + h / 2 : Int) : ℝ) / N_grid
        · exact ih010 ha_nn (by omega) hc_nn h010 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, hva, hv_le,
            le_of_not_ge hw_le, by rwa [← hsumB], hVc, hV_le,
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
        · exact ih011 ha_nn (by omega) (by omega) h011 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, hva, hv_le,
            le_of_not_ge hw_le, by rwa [← hsumB], le_of_not_ge hV_le, by rwa [← hsumC],
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
    · by_cases hw_le : w ≤ ((b + h / 2 : Int) : ℝ) / N_grid
      · by_cases hV_le : V ≤ ((c + h / 2 : Int) : ℝ) / N_grid
        · exact ih100 (by omega) hb_nn hc_nn h100 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, le_of_not_ge hv_le,
            by rwa [← hsum], hwb, hw_le, hVc, hV_le,
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
        · exact ih101 (by omega) hb_nn (by omega) h101 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, le_of_not_ge hv_le,
            by rwa [← hsum], hwb, hw_le, le_of_not_ge hV_le, by rwa [← hsumC],
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
      · by_cases hV_le : V ≤ ((c + h / 2 : Int) : ℝ) / N_grid
        · exact ih110 (by omega) (by omega) hc_nn h110 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, le_of_not_ge hv_le,
            by rwa [← hsum], le_of_not_ge hw_le, by rwa [← hsumB], hVc, hV_le,
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩
        · exact ih111 (by omega) (by omega) (by omega) h111 ⟨hu, v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, le_of_not_ge hv_le,
            by rwa [← hsum], le_of_not_ge hw_le, by rwa [← hsumB],
            le_of_not_ge hV_le, by rwa [← hsumC],
            h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩

theorem checkProfile_sound {two : Bool} {G : List Nat} {t : CertTree} {u : Fin 9 → ℝ}
    (hok : checkProfile two G t = true) (hhyp : SixHypothesis two G u) :
    SixGoal u := by
  simp only [checkProfile, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨_, hG⟩, ht⟩
  have hG_ok : ∀ k ∈ G, 1 ≤ k ∧ k ≤ 6 := fun k hk => hG k hk
  refine checkTree_sound le_rfl le_rfl le_rfl hG_ok ht ?_
  rcases hhyp with ⟨hu, hvw⟩
  refine ⟨hu, ?_⟩
  cases two
  · simp only [Bool.not_false, ↓reduceIte] at hvw ⊢
    obtain ⟨v, w, hw0, hwv, hv1, h66, hord, hnd, hgap⟩ := hvw
    exact ⟨v, w, hw0, hwv, hv1, by simpa using (hw0.trans hwv),
      by simpa [N_grid] using hv1, by simpa using hw0, by simpa [N_grid] using hwv.trans hv1,
      h66, hord, hnd, hgap⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvw ⊢
    obtain ⟨v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1, h66, h66', hvw2, hWV2, hWeq, hVW1,
            hnd1, hnd2, hgap⟩ := hvw
    exact ⟨v, w, V, W, hw0, hwv, hv1, hW0, hWV, hV1,
      by simpa using (hw0.trans hwv), by simpa [N_grid] using hv1,
      by simpa using hw0, by simpa [N_grid] using hwv.trans hv1,
      by simpa using (hW0.trans hWV), by simpa [N_grid] using hV1,
      h66, h66', hvw2, hWV2, hWeq, hVW1, hnd1, hnd2, hgap⟩

end Qutrit.FirstSix
