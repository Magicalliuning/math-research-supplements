/-!
# Parametric Pure-Init Stage-1 Dual Certificate Checker for Arbitrary Side Length `n`

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Zero-Mathlib executable Stage-1 verifier parameterized by side length `n : Nat`
(supporting both even and odd `n`, including the even-`n` odd-multiplicity centroid parity bonus).
Individual certificate files import ONLY this module so kernel `rfl` verification runs
with zero Mathlib overhead. Soundness against `OMA.S_oeis_a261177.val n` is proved in
`DelacorteS1Bridge.lean` via `DelacorteUnified.val_le_of_dual_certificate`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DelacorteS1Any

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: t, k + 1, d => nthD t k d

def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + sumElem f t

def coord (n x : Nat) : Int := 2 * (x : Int) - ((n : Int) - 1)

def radCell (n s : Nat) : Int :=
  coord n (s / n) ^ 2 + coord n (s % n) ^ 2

structure Band1 where
  d : Nat
  rate : Int
  bX : Int
  bY : Int
  free : List Nat
  frozen : List Nat
  rX : List (List Int)
  rY : List (List Int)
  pX : List (List Int)
  pY : List (List Int)
  mX : Int
  mY : Int

def emptyBand1 : Band1 :=
  { d := 0, rate := 0, bX := 0, bY := 0, free := [], frozen := [],
    rX := [], rY := [], pX := [], pY := [], mX := 0, mY := 0 }

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && noDupNat xs

def lookupPin : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: t, i => if k == i then some v else lookupPin t i

def isPinnedSeat (pins : List (Nat × Nat)) (s : Nat) : Bool :=
  pins.any (fun p => p.2 == s)

def checkRowShift (pv : Int) : List Int → List Int → Bool
  | [], _ => true
  | r :: rs, nx :: nxs => decide (pv + r <= nx) && checkRowShift pv rs nxs
  | _ :: _, [] => false

def checkPrev (row : List Int) : List Int → List Int → Bool
  | [], _ => true
  | pv :: pvs, next =>
    checkRowShift pv row next &&
    match next with
    | [] => false
    | _ :: nxs => checkPrev row pvs nxs

def checkStep (n : Nat) (prev row next : List Int) : Bool :=
  (row.length == n) &&
  (row.all fun v => 0 <= v) &&
  (next.length == prev.length + n - 1) &&
  checkPrev row prev next

def checkSteps (n : Nat) : List (List Int) → List (List Int) → Bool
  | [], [_] => true
  | r :: rs, p0 :: p1 :: ps => checkStep n p0 r p1 && checkSteps n rs (p1 :: ps)
  | _, _ => false

def checkLastGo (rate bias margin : Int) (z : Nat) : List Int → Bool
  | [] => true
  | v :: vs =>
    decide (v - rate * (bias + 2 * (z : Int)) ^ 2 <= margin) &&
    checkLastGo rate bias margin (z + 1) vs

def checkLast (rate bias margin : Int) (last : List Int) : Bool :=
  checkLastGo rate bias margin 0 last

def checkAxis (n : Nat) (rate bias margin : Int) (k : Nat) (rows pot : List (List Int)) : Bool :=
  (rows.length == k) &&
  (pot.length == k + 1) &&
  (nthD pot 0 [] == [0]) &&
  checkSteps n rows pot &&
  checkLast rate bias margin (nthD pot k [])

def checkBand (n : Nat) (phiL : List Int) (pins : List (Nat × Nat)) (sc : Int) (b : Band1) : Bool :=
  let N := n * n
  let k := b.free.length
  let allL := b.free ++ b.frozen
  (1 <= b.d) &&
  (b.d <= N / 2) &&
  (b.rate == sc * nthD phiL b.d 0) &&
  (allL.length == N / b.d) &&
  noDupNat allL &&
  (allL.all fun i => i < N && (i + 1) % b.d == 0) &&
  (b.frozen.all fun i => (lookupPin pins i).isSome) &&
  (b.bX == sumElem (fun i => coord n ((lookupPin pins i).getD 0 / n)) b.frozen - ((n : Int) - 1) * (k : Int)) &&
  (b.bY == sumElem (fun i => coord n ((lookupPin pins i).getD 0 % n)) b.frozen - ((n : Int) - 1) * (k : Int)) &&
  checkAxis n b.rate b.bX b.mX k b.rX b.pX &&
  checkAxis n b.rate b.bY b.mY k b.rY b.pY

def menuGrant (bands : List Band1) (menu : List (Nat × Nat)) (r c : Nat) : Int :=
  sumElem (fun p =>
    let b := nthD bands p.1 emptyBand1
    nthD (nthD b.rX p.2 []) r 0 + nthD (nthD b.rY p.2 []) c 0) menu

def checkMenuEntry (bands : List Band1) (i : Nat) (p : Nat × Nat) : Bool :=
  let bid := p.1
  let sl := p.2
  (bid < bands.length) &&
  (let b := nthD bands bid emptyBand1
   sl < b.free.length && nthD b.free sl (i + 1) == i)

def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | [], bs => bs
  | as, [] => as

def sumMenuX (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rX sl []) (sumMenuX bands rest)

def sumMenuY (bands : List Band1) : List (Nat × Nat) → List Int
  | [] => []
  | (bid, sl) :: rest => addVec (nthD (nthD bands bid emptyBand1).rY sl []) (sumMenuY bands rest)

def checkColsGo (n : Nat) (swi ui : Int) (fm : Nat) (pins : List (Nat × Nat))
    (gx gy : List Int) (s : Nat) : List Int → Bool
  | [] => true
  | cs :: rest =>
    (if fm.testBit s || isPinnedSeat pins s then true
     else decide (swi * radCell n s <= ui + cs + (nthD gx (s / n) 0 + nthD gy (s % n) 0))) &&
    checkColsGo n swi ui fm pins gx gy (s + 1) rest

def checkAllRows (n : Nat) (cols : List Int) (pins : List (Nat × Nat))
    (sc : Int) (bands : List Band1) (i : Nat) :
    List Int → List Int → List Nat → List (List (Nat × Nat)) → Bool
  | wi :: ws, ui :: rs, fm :: fms, mi :: ms =>
    noDupNat (mi.map Prod.fst) &&
    (mi.all (checkMenuEntry bands i)) &&
    (let gx := sumMenuX bands mi
     let gy := sumMenuY bands mi
     let swi := sc * wi
     match lookupPin pins i with
     | some sp =>
         decide (sp < n * n) &&
         decide (swi * radCell n sp <= ui + nthD cols sp 0 + (nthD gx (sp / n) 0 + nthD gy (sp % n) 0))
     | none => checkColsGo n swi ui fm pins gx gy 0 cols) &&
    checkAllRows n cols pins sc bands (i + 1) ws rs fms ms
  | [], [], [], [] => true
  | _, _, _, _ => false

def checkS1Any (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (sc : Int)
    (rows cols : List Int) (forbMs : List Nat) (bands : List Band1)
    (menus : List (List (Nat × Nat))) : Bool :=
  let N := n * n
  (1 <= n) &&
  (0 < sc) &&
  (phiL.length == N / 2 + 1) &&
  (wL.length == N) &&
  (rows.length == N) &&
  (cols.length == N) &&
  (forbMs.length == N) &&
  (menus.length == N) &&
  noDupNat (pins.map Prod.fst) &&
  noDupNat (pins.map Prod.snd) &&
  noDupNat (bands.map Band1.d) &&
  (bands.all (checkBand n phiL pins sc)) &&
  checkAllRows n cols pins sc bands 0 wL rows forbMs menus

def parityBonus (n : Nat) (sc : Int) (phiL : List Int) (bands : List Band1) : Int :=
  let N := n * n
  if n % 2 != 0 then 0
  else
    let bandDs := bands.map Band1.d
    sumElem (fun d =>
      if d >= 1 && (N / d) % 2 == 1 && !(bandDs.any (fun bd => bd == d))
      then 2 * sc * nthD phiL d 0
      else 0) (List.range (N / 2 + 1))

def totalCap (n : Nat) (sc : Int) (phiL rows cols : List Int) (bands : List Band1) : Int :=
  sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands - parityBonus n sc phiL bands

end DelacorteS1Any
