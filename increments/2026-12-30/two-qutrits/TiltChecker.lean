/-! Pure zero-Mathlib kernel checker for `a22886` Lemma `lem:tilt-test`
(`checks/tilts.py`), verifying all 5 rows of the centred comparison on closed
3D boxes `(w, z, ε) ∈ [0, 1] × [0, 1] × [eLo, eHi]` at fixed-point scale `S = 10^12`.

Zero `WellFounded.fix`, zero `Nat.sqrt`, zero `Fraction`/`gcd` in the kernel:
- Subdivision is driven structurally by an explicit `TiltTree`.
- Each leaf supplies explicit integer square-root witnesses `(q, Q1, rtC, cRt, dz)`
  checked by single multiplications, plus the winning tilt `zi ∈ 0..100` (or
  `zi = 101` for empty box `t < 0`, `zi = 102` for Row 0 zero-limit shortcut). -/

namespace Qutrit.TiltChecker

def S : Int := 1000000000000  -- 10^12

/-- Floor product: `d a b ≤ a * b / S`. -/
def d (a b : Int) : Int := Int.fdiv (a * b) S

/-- Ceiling product: `a * b / S ≤ u a b`. -/
def u (a b : Int) : Int := Int.fdiv (a * b + S - 1) S

/-- Floor quotient (for `b > 0`): `divD a b ≤ a * S / b`. -/
def divD (a b : Int) : Int := Int.fdiv (a * S) b

/-- Ceiling quotient (for `b > 0`): `a * S / b ≤ divU a b`. -/
def divU (a b : Int) : Int := Int.fdiv (a * S + b - 1) b

/-- Profile row parameters (scaled by `10^3` except `isRow0 : Bool` for Row 0 sqrt curve):
`(a1_milli, curve_milli, a0_milli, g_milli, isRow0)`. -/
structure TiltRow where
  a1 : Int      -- A1 * 1000
  curve : Int   -- numerator * 1000 (unused if isRow0 = true)
  a0 : Int      -- A0_min * 1000
  gMax : Int    -- g_max * 1000
  isRow0 : Bool

/-- Leaf certificate witness:
- `mode = 0`: empty box (`t < 0`)
- `mode = 1`: Row 0 zero-limit shortcut (`eq:zero-limit`)
- `mode = 2`: tilt `r = zi / 100` succeeds (`eq:tilt`) -/
structure LeafWit where
  mode : Nat
  zi : Int
  q : Nat
  Q1 : Nat
  rtC : Nat
  cRt : Nat
  dz : Nat

def leafOK (row : TiltRow) (l r y Y e E : Int) (w : LeafWit) : Bool :=
  let B := S - y
  let qI : Int := w.q
  let Q1I : Int := w.Q1
  let rtCI : Int := w.rtC
  let cRtI : Int := w.cRt
  let dzI : Int := w.dz
  -- Verify `q ≤ √e` and `√E ≤ Q1`!
  let wBasic := decide (qI * qI ≤ e * S) && decide (E * S ≤ Q1I * Q1I)
  if !wBasic then false
  else if E ≥ S then false
  else
    let x0 := d qI l
    let x := u Q1I r
    let oneMR2 := S - u r r
    let oneML2 := S - d l l
    let T0 := d e oneMR2
    let T := u E oneML2
    let g0 := row.gMax * 1000000000
    let R := if l > 0 then divU (u B (u Q1I oneML2)) (2 * l) else 0
    let stepG (gv : Int) : Int :=
      if l > 0 then min gv (divU (u R (S + u gv gv)) (S - E)) else gv
    let g := stepG (stepG (stepG g0))
    let gg := u g g
    let p := divU gg (S + gg)
    let a := S - u p (S + E)
    if a ≤ 0 || p ≥ S then false
    else
      let c := u E (S - d y oneMR2) + u p (S + E)
      -- Verify `√c ≤ rtC`!
      if !(decide (c * S ≤ rtCI * rtCI)) then false
      else
        let t0 := rtCI - x0
        if w.mode == 0 then
          decide (t0 < 0)
        else
          let t := if l > 0 then min t0 R else t0
          if t < 0 then true
          else
            let h := x + Int.fdiv (u Y T + 1) 2
            let ghA := divU (u g h) a
            let gtA := divU (u g t) a
            if ghA ≥ S || gtA ≥ S then false
            else
              let t1 := min t h
              let U1_0 := Int.fdiv (B + 1) 2
              let U2_0 := U1_0
              let denBeta := 4 * d (S - E) (S - E)
              if denBeta ≤ 0 then false
              else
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
                if denH ≤ 0 || denT ≤ 0 then false
                else
                  let jH := divU (B + Int.fdiv (u T (u Y Y) + 3) 4 + U3 + 2 * U1 + u t1 Y) denH
                  let jD := if t ≥ x0 then divU (B + U2 + 2 * U1 + 2 * u t Y) denT else 0
                  let j0 := max jH jD
                  let denJ1 := d T0 (S - p)
                  let j1 := if T0 > 0 && denJ1 > 0 then min j0 (divU c denJ1) else j0
                  let j := if T0 > 0 && hasM && hasV then
                             min j1 (u (S + gg) (B + m) + 2 * u g (v + Y))
                           else j1
                  let nom := u Y Y + 2 * u Y j + u H H - 125000000000
                  if w.mode == 1 then
                    row.isRow0 &&
                      decide (u E (max 0 nom) + u Y Q1I + 500000000000 < 666666666666)
                  else if w.mode == 2 then
                    if qI ≤ 0 || w.zi < 0 || w.zi > 100 then false
                    else
                      let A1 := row.a1 * 1000000000
                      let curveOK :=
                        if row.isRow0 then
                          E > 0 && decide (cRtI * cRtI ≤ divD (2 * S) (3 * E) * S)
                        else E > 0
                      if !curveOK then false
                      else
                        let curve :=
                          if row.isRow0 then cRtI
                          else A1 + divD (row.curve * 1000000000) E
                        let A0 := max (row.a0 * 1000000000) curve
                        let z := w.zi * 10000000000
                        let arg := S - u z (S - d r r)
                        let dzOK := decide (dzI * dzI ≤ max 0 arg * S)
                        let denL := d qI (S + dzI)
                        if !dzOK || denL ≤ 0 then false
                        else
                          let L := divU (u z r) denL
                          let lhs := nom + 2 * u L (Y + L)
                          let rhsLin := A1 + d (A0 - A1) z
                          let rhs := d rhsLin rhsLin
                          decide (rhsLin ≥ 0) && decide (lhs < rhs)
                  else false

/-- Explicit binary subdivision tree on `(w, z, ε)`. -/
inductive TiltTree where
  | leaf (w : LeafWit) : TiltTree
  | wSplit (lo hi : TiltTree) : TiltTree
  | zSplit (lo hi : TiltTree) : TiltTree
  | eSplit (lo hi : TiltTree) : TiltTree

def checkTree (row : TiltRow) (l r y Y e E : Int) : TiltTree → Bool
  | .leaf w => leafOK row l r y Y e E w
  | .wSplit t1 t2 =>
    let m := Int.fdiv (l + r) 2
    checkTree row l m y Y e E t1 && checkTree row m r y Y e E t2
  | .zSplit t1 t2 =>
    let m := Int.fdiv (y + Y) 2
    checkTree row l r y m e E t1 && checkTree row l r m Y e E t2
  | .eSplit t1 t2 =>
    let m := Int.fdiv (e + E) 2
    checkTree row l r y Y e m t1 && checkTree row l r y Y m E t2

def checkTiltRow (row : TiltRow) (eLo eHi : Int) (t : TiltTree) : Bool :=
  checkTree row 0 S 0 S (eLo * 1000000000) (eHi * 1000000000) t

/-- Zero-overhead O(1) structural combiners so sharded tree proofs never re-evaluate subtrees! -/
theorem checkTree_w {row : TiltRow} {l r y Y e E : Int} {t1 t2 : TiltTree}
    (h1 : checkTree row l (Int.fdiv (l + r) 2) y Y e E t1 = true)
    (h2 : checkTree row (Int.fdiv (l + r) 2) r y Y e E t2 = true) :
    checkTree row l r y Y e E (.wSplit t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

theorem checkTree_z {row : TiltRow} {l r y Y e E : Int} {t1 t2 : TiltTree}
    (h1 : checkTree row l r y (Int.fdiv (y + Y) 2) e E t1 = true)
    (h2 : checkTree row l r (Int.fdiv (y + Y) 2) Y e E t2 = true) :
    checkTree row l r y Y e E (.zSplit t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

theorem checkTree_e {row : TiltRow} {l r y Y e E : Int} {t1 t2 : TiltTree}
    (h1 : checkTree row l r y Y e (Int.fdiv (e + E) 2) t1 = true)
    (h2 : checkTree row l r y Y (Int.fdiv (e + E) 2) E t2 = true) :
    checkTree row l r y Y e E (.eSplit t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

end Qutrit.TiltChecker
