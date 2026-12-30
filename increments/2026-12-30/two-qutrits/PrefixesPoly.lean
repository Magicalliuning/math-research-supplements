import BernsteinPoly

/-! Pure zero-Mathlib computable bivariate integer polynomial builder matching
`a22886/checks/prefixes.py` (`groups`, `pt`, `expand`, `values`, `coefficients`)
for `KIND ∈ {'fixed', 'pure'}` (`six`, `eight`, `strip`)!

Reuses `BernsteinPoly` (`Poly2`, `formsPoly`, `polysToEntry`, etc.) so that:
- `PrefixesSixEntriesEq.lean` proves `PrefixesSixK{1..6}Entries.entries_s{0..4} =
  prefixSectionEntriesPoly k 10 3 16200 s` by pure kernel `Eq.refl _`!
- `PrefixesSixBridge.lean` reuses `BernsteinBridgeCore.lean`'s already-proved 18 `lem:forms`
  and 9 linear forms directly to discharge `Qutrit.FirstSixAssembly.SixProjectionHyp`! -/

namespace Qutrit.PrefixesPoly
open Qutrit.BernsteinCore Qutrit.BernsteinPoly

def ptPoly (A : Mat9P) : Mat9P :=
  (listRange 9).map fun i =>
    (listRange 9).map fun j =>
      matGet A (i - i % 3 + j % 3) (j - j % 3 + i % 3)

def parityPoly (par : Int) (A : Mat9P) : Mat9P :=
  (listRange 9).map fun i =>
    (listRange 9).map fun j =>
      pAdd (matGet A i j) (pScale par (matGet A (flipIdx j) (flipIdx i)))

def normPoly : Poly2 :=
  pAdd (pAdd pOne (pSq pV)) (pSq pW)

def qMatEntry (i j : Nat) : Poly2 :=
  if j == flipIdx i then pMul (pS (i / 3)) (pS (i % 3)) else pZero

def prefixExpandC (data : List (Nat × Nat × Nat)) (sg : Int) : Mat9P :=
  (listRange 9).map fun a =>
    (listRange 9).map fun b =>
      data.foldl (fun acc (kind, i, j) =>
        if kind != 0 then acc
        else
          (columnPoly i).foldl (fun acc1 (a', x) =>
            (columnPoly j).foldl (fun acc2 (b', y) =>
              let xy := pMul x y
              let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
              if i != j && b' == a && a' == b then pAdd acc3 (pScale sg xy) else acc3)
            acc1)
          acc) []

def prefixExpandP (data : List (Nat × Nat × Nat)) (sg : Int) : Mat9P :=
  (listRange 9).map fun a =>
    (listRange 9).map fun b =>
      let c : Int := data.foldl (fun acc (kind, i, j) =>
        if kind == 0 then acc
        else
          let acc1 := if i == a && j == b then acc + 1 else acc
          if i == j then
            if a == 8 && b == 8 then acc1 - 1 else acc1
          else
            if j == a && i == b then acc1 + sg else acc1) 0
      if c == 0 then [] else [((0, 0), c)]

def prefixExpand (K : Nat) (data : List (Nat × Nat × Nat)) (sg par : Int) :
    Mat9P × Mat9P × Poly2 :=
  let C := parityPoly par (prefixExpandC data sg)
  let P := ptPoly (parityPoly par (prefixExpandP data sg))
  let t := pSum ((listRange 9).map fun i => matGet C i i)
  let Y := (listRange 9).map fun i =>
    (listRange 9).map fun j =>
      let p9 := pScale 9 (matGet P i j)
      if i == j then pAdd p9 (pScale (Int.ofNat K) t) else p9
  (C, Y, t)

def eqPairs9 : List (Nat × Nat) :=
  [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (1, 3), (2, 6), (5, 7)]

def prefixPairs3 : List (Nat × Nat) := [(1, 2), (2, 0), (0, 1)]

/-- All 74 quadratic forms of `prefixes.py`'s `values(data, sg, par)` for `KIND ∈ {'fixed', 'pure'}`. -/
def prefixValuesPure (K : Nat) (M B L : Int) (data : List (Nat × Nat × Nat)) (sg par : Int) :
    List Poly2 :=
  let (C, Y, t) := prefixExpand K data sg par
  -- 0..17: first 18 nonnegative forms `(L / 5400) * F[1:19]`
  let f18 := ((formsPoly 0 C sg).drop 1).take 18 |>.map (pScale (L / 5400))
  -- 18..26: 9 equality forms `(L / 81) * (sg * (Y^2)_{ij} - 9 * t * Y_{ij})`
  let fEq := eqPairs9.map fun (i, j) =>
    let y2 := pSum ((listRange 9).map fun k => pMul (matGet Y i k) (matGet Y k j))
    pScale (L / 81) (pSub (pScale sg y2) (pScale 9 (pMul t (matGet Y i j))))
  -- 27: target `-(L / (9 * M)) * ∑_{i,j} Y_{ij} * (M * Q_{ij} * t + B * NORM * G_{ij})`
  let G := ptPoly C
  let target := pSum ((listRange 9).flatMap fun i =>
    (listRange 9).map fun j =>
      let a := matGet Y i j
      if a.isEmpty then pZero
      else
        let qij := qMatEntry i j
        let b1 := if qij.isEmpty then pZero else pScale M (pMul qij t)
        let b2 := pScale B (pMul normPoly (matGet G i j))
        pMul a (pAdd b1 b2))
  let fTgt := pScale (-(L / (9 * M))) target
  -- 28..72: 45 products `L * left[i] * left[j]` (`0 ≤ i ≤ j < 9`)
  let left := prefixPairs3.flatMap fun (i, j) =>
    let d := [(4 * i, pS j), (4 * j, pNeg (pS i))]
    let g := pSum (d.flatMap fun (a, x) => d.map fun (b, y) => pMul (pMul x y) (matGet C a b))
    let u := matGet C (3 * i + j) (3 * i + j)
    let v := matGet C (3 * j + i) (3 * j + i)
    [u, v, pAdd g (pMul (pMul (pS i) (pS j)) (pAdd u v))]
  let fLin := (listRange 9).flatMap fun i =>
    let li := left.getD i []
    (listRange (9 - i)).map fun off =>
      pScale L (pMul li (left.getD (i + off) []))
  -- 73: pure projection rhs `-(L / M) * (M + B) * NORM * t^2`
  let fRhs := pScale (-(L / M) * (M + B)) (pMul normPoly (pSq t))
  f18 ++ fEq ++ [fTgt] ++ fLin ++ [fRhs]

/-- All 18 basis groups `G0..G17` matching `prefixes.py`'s `groups()` in exact insertion order:
`(sg, par, list of (kind, i, j))`. -/
def prefixBasisGroup : Nat → Int × Int × List (Nat × Nat × Nat)
  | 0  => (1, 1, [(0,1,1),(0,2,2),(0,4,4),(0,4,8),(0,5,5),(0,8,8),
                  (1,0,0),(1,0,4),(1,0,8),(1,1,1),(1,2,2),(1,4,4),(1,4,8),(1,5,5)])
  | 1  => (1, -1, [(0,1,1),(0,2,2),(0,5,5),(1,1,1),(1,2,2),(1,5,5)])
  | 2  => (1, 1, [(0,1,2),(0,4,5),(0,5,8),(1,0,5),(1,1,2),(1,4,5),(1,5,8)])
  | 3  => (1, -1, [(0,1,2),(0,4,5),(0,5,8),(1,0,5),(1,1,2),(1,4,5),(1,5,8)])
  | 4  => (1, 1, [(0,1,3),(1,1,3)])
  | 5  => (1, 1, [(0,1,4),(0,1,8),(0,2,5),(1,0,1),(1,1,4),(1,1,8),(1,2,5)])
  | 6  => (1, -1, [(0,1,4),(0,1,8),(0,2,5),(1,0,1),(1,1,4),(1,1,8),(1,2,5)])
  | 7  => (1, 1, [(0,1,5),(1,1,5)])
  | 8  => (1, -1, [(0,1,5),(1,1,5)])
  | 9  => (1, 1, [(0,1,6),(1,1,6)])
  | 10 => (1, -1, [(0,1,6),(1,1,6)])
  | 11 => (1, 1, [(0,1,7),(0,2,4),(0,2,8),(1,0,2),(1,1,7),(1,2,4),(1,2,8)])
  | 12 => (1, -1, [(0,1,7),(0,2,4),(0,2,8),(1,0,2),(1,1,7),(1,2,4),(1,2,8)])
  | 13 => (1, 1, [(0,2,6),(1,2,6)])
  | 14 => (1, 1, [(0,2,7),(1,2,7)])
  | 15 => (1, -1, [(0,2,7),(1,2,7)])
  | 16 => (-1, -1, [(0,4,8),(1,0,4),(1,0,8),(1,4,8)])
  | _  => (1, 1, [(0,5,7),(1,5,7)])

/-- Group indices belonging to each of the 5 sections `s0..s4` for non-extension `prefixes.py` tables
(`six`, `eight`, `strip`, `adaptive`), sorted ascending by degree `(nx, ny)`. -/
def prefixSectionGroups : Nat → List Nat
  | 0 => [1, 4, 7, 8, 9, 10, 13, 14, 15, 17]  -- deg (2, 2), dims [6, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  | 1 => [2, 3, 16]                            -- deg (4, 4), dims [7, 7, 4]
  | 2 => [11, 12]                              -- deg (4, 5), dims [7, 7]
  | 3 => [5, 6]                                -- deg (5, 4), dims [7, 7]
  | _ => [0]                                   -- deg (8, 8), dims [14]

/-- Upper-triangular polarized 74-form polynomial lists for one basis group `g`. -/
def prefixGroupPolysPure (K : Nat) (M B L : Int) (g : Nat) : List (List Poly2) :=
  let (sg, par, data) := prefixBasisGroup g
  let n := data.length
  let diag := data.map fun p => prefixValuesPure K M B L [p] sg par
  (listRange n).flatMap fun i =>
    let pi := data.getD i (0, 0, 0)
    let di := diag.getD i []
    (listRange (n - i)).map fun off =>
      let j := i + off
      if off == 0 then
        di.map (pScale 2)
      else
        let pj := data.getD j (0, 0, 0)
        let dj := diag.getD j []
        let combi := prefixValuesPure K M B L [pi, pj] sg par
        List.zipWith pSub (List.zipWith pSub combi di) dj

def prefixGroupEntriesPure (K : Nat) (M B L : Int) (g : Nat) : Entries :=
  (prefixGroupPolysPure K M B L g).map polysToEntry

def prefixSectionEntriesPure (K : Nat) (M B L : Int) (secIdx : Nat) : Entries :=
  (prefixSectionGroups secIdx).flatMap (prefixGroupEntriesPure K M B L)

end Qutrit.PrefixesPoly
