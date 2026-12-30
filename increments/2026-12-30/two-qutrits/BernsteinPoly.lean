import BernsteinCore

/-! Pure zero-Mathlib computable bivariate integer polynomial builder matching
`a22886/checks/bernstein.py` (`Poly`, `column`, `basis`, `expand`, `forms`,
`values`, `coefficients`, `blocks`).

Used by `BernsteinEntriesEq.lean` (pure `Eq.refl` verification that `Norm402Entries`
and `Norm368Entries` equal `sectionEntriesPoly 402` and `sectionEntriesPoly 368`)
and `BernsteinBridge.lean` (connecting polynomial evaluation to `SixForms.forms69`
and `ConditionalBlocks.NormCertHyp`). -/

namespace Qutrit.BernsteinPoly
open Qutrit.BernsteinCore

/-- Sparse bivariate integer polynomial in `(v, w)`, stored as a list of `((i, j), coeff)`
sorted strictly ascending in lexicographic order of `(i, j)` with nonzero coefficients. -/
abbrev Poly2 := List ((Nat × Nat) × Int)

def lexLt (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def pZero : Poly2 := []
def pOne : Poly2 := [((0, 0), 1)]
def pV : Poly2 := [((1, 0), 1)]
def pW : Poly2 := [((0, 1), 1)]

def pS : Nat → Poly2
  | 0 => pOne
  | 1 => pV
  | _ => pW

def pInsertTerm (e : Nat × Nat) (c : Int) : Poly2 → Poly2
  | [] => if c == 0 then [] else [(e, c)]
  | (e2, c2) :: p2 =>
    if lexLt e e2 then if c == 0 then (e2, c2) :: p2 else (e, c) :: (e2, c2) :: p2
    else if lexLt e2 e then (e2, c2) :: pInsertTerm e c p2
    else
      let s := c + c2
      if s == 0 then p2 else (e2, s) :: p2

def pAdd (p q : Poly2) : Poly2 :=
  p.foldl (fun acc (e, c) => pInsertTerm e c acc) q

def pNeg (p : Poly2) : Poly2 :=
  p.map fun (e, c) => (e, -c)

def pSub (p q : Poly2) : Poly2 :=
  pAdd p (pNeg q)

def pScale (k : Int) (p : Poly2) : Poly2 :=
  if k == 0 then [] else p.map fun (e, c) => (e, k * c)

def pMulTerm (e : Nat × Nat) (c : Int) (q : Poly2) : Poly2 :=
  if c == 0 then [] else q.map fun (e', c') => ((e.1 + e'.1, e.2 + e'.2), c * c')

def pMul (p q : Poly2) : Poly2 :=
  p.foldl (fun acc (e, c) => pAdd acc (pMulTerm e c q)) []

def pSq (p : Poly2) : Poly2 := pMul p p

def pSum (ps : List Poly2) : Poly2 :=
  ps.foldl pAdd []

/-! ### Basis and matrix expansion (`column`, `basis`, `expand`, `flip`) -/

def flipIdx (i : Nat) : Nat := (i % 3) * 3 + i / 3

def columnPoly (i : Nat) : List (Nat × Poly2) :=
  (i, pOne) :: if i % 4 == 0 then [(0, pNeg (pS (i / 4)))] else []

/-- 9×9 matrix of `Poly2`. -/
abbrev Mat9P := List (List Poly2)

def matGet (M : Mat9P) (i j : Nat) : Poly2 :=
  (M.getD i []).getD j []

def expandEntry (indices : List (Nat × Nat)) (sign : Int) (a b : Nat) : Poly2 :=
  indices.foldl (fun acc (i, j) =>
    (columnPoly i).foldl (fun acc1 (a', x) =>
      (columnPoly j).foldl (fun acc2 (b', y) =>
        let xy := pMul x y
        let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
        if b' == a && a' == b then pAdd acc3 (pScale sign xy) else acc3)
      acc1)
    acc) []

def expandPoly (indices : List (Nat × Nat)) (sign : Int) : Mat9P :=
  (listRange 9).map fun a =>
    (listRange 9).map fun b =>
      expandEntry indices sign a b

def flipMatPoly (C : Mat9P) : Mat9P :=
  (listRange 9).map fun i =>
    (listRange 9).map fun j =>
      matGet C (flipIdx j) (flipIdx i)

/-! ### Exact 70 quadratic forms matching `bernstein.py`'s `forms(C, sign)` -/

/-- All 6 permutations of `{0, 1, 2}` with their signs: `(p0, p1, p2, sgn)`. -/
def perms3 : List (Nat × Nat × Nat × Int) :=
  [(0, 1, 2, 1), (0, 2, 1, -1), (1, 0, 2, -1), (1, 2, 0, 1), (2, 0, 1, 1), (2, 1, 0, -1)]

def countIn3 (t a b c : Nat) : Nat :=
  (if a == t then 1 else 0) + (if b == t then 1 else 0) + (if c == t then 1 else 0)

def sameTriple (a b c d e f : Nat) : Bool :=
  countIn3 0 a b c == countIn3 0 d e f &&
  countIn3 1 a b c == countIn3 1 d e f &&
  countIn3 2 a b c == countIn3 2 d e f

/-- The 10 unordered multisets `(i0 ≤ i1 ≤ i2)` of `{0, 1, 2}`. -/
def sortedTriples : List (Nat × Nat × Nat) :=
  [(0,0,0), (0,0,1), (0,0,2), (0,1,1), (0,1,2), (0,2,2), (1,1,1), (1,1,2), (1,2,2), (2,2,2)]

def sortTriple (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

def tripleIdx (t : Nat × Nat × Nat) : Nat :=
  match t with
  | (0, 0, 0) => 0
  | (0, 0, 1) => 1
  | (0, 0, 2) => 2
  | (0, 1, 1) => 3
  | (0, 1, 2) => 4
  | (0, 2, 2) => 5
  | (1, 1, 1) => 6
  | (1, 1, 2) => 7
  | (1, 2, 2) => 8
  | _ => 9

/-- All 372 multiset-matched terms `(i, j, k, h, f, u, v, tidx)` of `determinant_terms()`. -/
def detTerms : List (Nat × Nat × Nat × Nat × Int × Nat × Nat × Nat) :=
  perms3.flatMap fun (u, y, z, sp) =>
    perms3.flatMap fun (v, k, h, sq) =>
      let f := sp * sq
      [0, 1, 2].flatMap fun a =>
        [0, 1, 2].flatMap fun b =>
          let tidx := tripleIdx (sortTriple a b v)
          [0, 1, 2].flatMap fun c =>
            [0, 1, 2].flatMap fun d =>
              if sameTriple a b v c d u then
                [(3 * a + k, 3 * c + y, 3 * b + h, 3 * d + z, f, u, v, tidx)]
              else []

def radii12 : List (Int × Int × Int) :=
  [(0,1,3), (0,2,2), (0,3,1), (1,0,3), (1,1,2), (1,2,1), (1,3,0),
   (2,0,2), (2,1,1), (2,2,0), (3,0,1), (3,1,0)]

def rAt (r : Int × Int × Int) : Nat → Int
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2

def addAt10 (xs : List Poly2) (idx : Nat) (p : Poly2) : List Poly2 :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => pAdd x p :: rest
  | x :: rest, n + 1 => x :: addAt10 rest n p

def cofactorCoeffs (C : Mat9P) (sign : Int) : List Poly2 :=
  detTerms.foldl (fun acc (i, j, k, h, f, u, v, tidx) =>
    let cij := matGet C i j
    let ckh := matGet C k h
    if cij.isEmpty || ckh.isEmpty then acc
    else
      let term := pMul (pScale (sign * f) (pMul (pS u) (pS v))) (pMul cij ckh)
      addAt10 acc tidx term)
    (List.replicate 10 [])

def pairs3 : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 2, 0), (2, 0, 1)]

def formsPoly (kNum : Int) (C : Mat9P) (sign : Int) : List Poly2 :=
  -- Form 0: 54 * kNum * tr^2 - 5400 * hs
  let tr := pSum ((listRange 9).map fun i => matGet C i i)
  let hs := pSum ((listRange 9).flatMap fun i => (listRange 9).map fun j => pSq (matGet C i j))
  let f0 := pSub (pScale (54 * kNum) (pSq tr)) (pScale 5400 hs)
  -- Forms 1..12: cofactor forms
  let ccs := cofactorCoeffs C sign
  let fCof := radii12.map fun r =>
    (sortedTriples.zip ccs).foldl (fun acc ((i0, i1, i2), p) =>
      if p.isEmpty then acc
      else pAdd acc (pScale (5400 * rAt r i0 * rAt r i1 * rAt r i2) p)) []
  -- Forms 13..18 and the 9 linear pairs
  let pairRes := pairs3.map fun (k, i, j) =>
    let a := 3 * i + j
    let b := 3 * j + i
    let r := pScale 2 (pMul (pS i) (pS j))
    let d := [(4 * i, pS j), (4 * j, pNeg (pS i))]
    let G := pSum (d.flatMap fun (t, x) => d.map fun (u, y) => pMul (pMul x y) (matGet C t u))
    let X := pSum (d.map fun (t, x) => pMul (matGet C a t) x)
    let Y := pSum (d.map fun (t, x) => pMul (matGet C b t) x)
    let U := matGet C a a
    let V := matGet C b b
    let trK := pAdd (pMul r (pAdd U V)) G
    let r2 := pSq r
    let hsK := pAdd (pMul r2 (pAdd (pAdd (pSq U) (pSq V)) (pScale 2 (pSq (matGet C a b)))))
                (pAdd (pSq G) (pMul (pScale 2 r) (pAdd (pSq X) (pSq Y))))
    let twiceLam := pAdd (pMul r2 (pSq (pSub U V)))
                         (pMul (pScale 2 r) (pSq (pSub X (pScale sign Y))))
    let fH := pSub (pSub (pScale 18700 (pSq trK)) (pScale 5400 hsK)) (pScale 6075 twiceLam)
    let t := 3 * i + k
    let u := 3 * j + k
    let fMin := pScale 5400 (pSub (pMul (matGet C t t) (matGet C u u)) (pSq (matGet C t u)))
    let GUV := pAdd (pAdd G U) V
    let Lf := pAdd G (pMul (pMul (pS i) (pS j)) (pAdd U V))
    ([fH, fMin], [(U, V), (GUV, GUV), (Lf, Lf)])
  let fPair := pairRes.flatMap Prod.fst
  let linear := pairRes.flatMap Prod.snd
  -- Forms 19..69: 45 products a_i a_j + 6 interleaved products a_i b_j
  let fLin := (listRange 9).flatMap fun i =>
    let li := linear.getD i ([], [])
    (listRange (9 - i)).flatMap fun d =>
      let j := i + d
      let lj := linear.getD j ([], [])
      let p1 := pScale 5400 (pMul li.1 lj.1)
      if i % 3 == 0 && j % 3 == 0 then
        [p1, pScale 5400 (pMul li.1 lj.2)]
      else [p1]
  f0 :: (fCof ++ fPair ++ fLin)

def valuesPoly (kNum : Int) (indices : List (Nat × Nat)) (sign : Int) : List Poly2 :=
  let C := expandPoly indices sign
  let B := flipMatPoly C
  List.zipWith pAdd (formsPoly kNum C sign) (formsPoly kNum B sign)

/-! ### Exact 11 symmetry groups and 7 degree-grouped sections -/

/-- The 11 basis groups `G0..G10` matching `bernstein.py`'s `basis()` in exact insertion order. -/
def basisGroup : Nat → Int × List (Nat × Nat)
  | 0  => (1,  [(1,1), (2,2), (3,3), (4,4), (4,8), (5,5), (6,6), (7,7), (8,8)])
  | 1  => (1,  [(1,2), (3,6), (4,5), (4,7), (5,8), (7,8)])
  | 2  => (1,  [(1,3)])
  | 3  => (1,  [(1,4), (1,8), (2,5), (3,4), (3,8), (6,7)])
  | 4  => (1,  [(1,5), (3,7)])
  | 5  => (1,  [(1,6), (2,3)])
  | 6  => (1,  [(1,7), (2,4), (2,8), (3,5), (4,6), (6,8)])
  | 7  => (1,  [(2,6)])
  | 8  => (1,  [(2,7), (5,6)])
  | 9  => (1,  [(5,7)])
  | _  => (-1, [(4,8)])

/-- Group indices belonging to each of the 7 sections `s0..s6` (sorted by degree). -/
def sectionGroups : Nat → List Nat
  | 0 => [4]           -- deg (0, 2), dims [2]
  | 1 => [8]           -- deg (2, 0), dims [2]
  | 2 => [2, 5, 7, 9]  -- deg (2, 2), dims [1, 2, 1, 1]
  | 3 => [1, 10]       -- deg (4, 4), dims [6, 1]
  | 4 => [6]           -- deg (4, 5), dims [6]
  | 5 => [3]           -- deg (5, 4), dims [6]
  | _ => [0]           -- deg (8, 8), dims [9]

def intToS (z : Int) : S :=
  match z with
  | Int.ofNat n => S.p n
  | Int.negSucc n => S.m (n + 1)

/-- Convert a list of 70 `Poly2`s into one sparse `Entries` element
`List (Nat × List (Nat × List (Nat × S)))`, sorted ascending by `i`, then `j`, then `h`. -/
def insertEntryJ (j h : Nat) (c : S) :
    List (Nat × List (Nat × S)) → List (Nat × List (Nat × S))
  | [] => [(j, [(h, c)])]
  | (j', hs) :: rest =>
    if j < j' then (j, [(h, c)]) :: (j', hs) :: rest
    else if j' < j then (j', hs) :: insertEntryJ j h c rest
    else (j', hs ++ [(h, c)]) :: rest

def insertEntryTerm (i j h : Nat) (c : S) :
    List (Nat × List (Nat × List (Nat × S))) → List (Nat × List (Nat × List (Nat × S)))
  | [] => [(i, [(j, [(h, c)])])]
  | (i', js) :: rest =>
    if i < i' then (i, [(j, [(h, c)])]) :: (i', js) :: rest
    else if i' < i then (i', js) :: insertEntryTerm i j h c rest
    else (i', insertEntryJ j h c js) :: rest

def polysToEntryGo (h : Nat) (acc : List (Nat × List (Nat × List (Nat × S)))) :
    List Poly2 → List (Nat × List (Nat × List (Nat × S)))
  | [] => acc
  | p :: rest =>
    let acc' := p.foldl (fun a ((i, j), c) =>
      if c == 0 then a else insertEntryTerm i j h (intToS c) a) acc
    polysToEntryGo (h + 1) acc' rest

def polysToEntry (ps : List Poly2) : List (Nat × List (Nat × List (Nat × S))) :=
  polysToEntryGo 0 [] ps

/-- Upper-triangular polarized 70-form polynomial lists for one basis group `g`. -/
def groupPolys (kNum : Int) (g : Nat) : List (List Poly2) :=
  let (sign, indices) := basisGroup g
  let n := indices.length
  let diag := indices.map fun p => valuesPoly kNum [p] sign
  (listRange n).flatMap fun i =>
    let pi := indices.getD i (0, 0)
    let di := diag.getD i []
    (listRange (n - i)).map fun off =>
      let j := i + off
      if off == 0 then
        di.map (pScale 2)
      else
        let pj := indices.getD j (0, 0)
        let dj := diag.getD j []
        let combi := valuesPoly kNum [pi, pj] sign
        List.zipWith pSub (List.zipWith pSub combi di) dj

def groupEntries (kNum : Int) (g : Nat) : Entries :=
  (groupPolys kNum g).map polysToEntry

def sectionEntriesPoly (kNum : Int) (secIdx : Nat) : Entries :=
  (sectionGroups secIdx).flatMap (groupEntries kNum)

end Qutrit.BernsteinPoly
