/-! Pure-kernel Bernstein matrix-polynomial verification engine (`BernsteinCore`).
Zero Mathlib imports so certificate shard files compile fast with minimal RAM
and verify purely in the Lean 4.33.1 kernel (`Eq.refl` only, zero `native_decide`).

Mathematical meaning (soundness proved in `BernsteinBridge.lean`):
- Signed integers `S` (`S.p a` = `+a`, `S.m a` = `-a`).
- Offset-`O` (`O = 2^29`) shifted-Cholesky SDD check (`checkMatNat`):
  for an `n × n` upper-triangular integer matrix `A` downshifted via
  `B_{ij} = floor(A_{ij} / 2^sh) - n δ_{ij}` (stored as `B_{ij} + O ≥ 0`),
  `checkMatNat n L B = true` certifies `S^2 B - L L^T` is strictly diagonally dominant
  (`S = 2^14`, `S^2 = 2^28`), hence `B ≻ 0` and `A ≻ 0`.
- Exact 1×1 (`checkBlock1`) and 2×2 (`checkBlock2`) positive-definiteness checks.
- Exact `axisNat` Bernstein conversion matrices matching `a22886/checks/bernstein.py`.
- 4-stage `Eq.refl` staging (`evalCorner` → `evalStageY` → `evalFlatKM` → `checkMatNat`)
  that eliminates all call-by-name re-evaluation while keeping witnesses existential. -/

namespace Qutrit.BernsteinCore

inductive S where
  | p : Nat → S
  | m : Nat → S
  deriving DecidableEq, Repr

def S.toInt : S → Int
  | S.p a => Int.ofNat a
  | S.m a => Int.negOfNat a

def S.add : S → S → S
  | S.p a, S.p b => S.p (Nat.add a b)
  | S.m a, S.m b => S.m (Nat.add a b)
  | S.p a, S.m b => if Nat.ble b a then S.p (Nat.sub a b) else S.m (Nat.sub b a)
  | S.m a, S.p b => if Nat.ble a b then S.p (Nat.sub b a) else S.m (Nat.sub a b)

def S.mul : S → S → S
  | S.p a, S.p b => S.p (Nat.mul a b)
  | S.m a, S.m b => S.p (Nat.mul a b)
  | S.p a, S.m b => S.m (Nat.mul a b)
  | S.m a, S.p b => S.m (Nat.mul a b)

def S.isNonPos : S → Bool
  | S.p 0 => true
  | S.p _ => false
  | S.m _ => true

def O : Nat := 536870912          -- 2^29
def SVal : Nat := 16384           -- 2^14
def S2 : Nat := 268435456         -- 2^28
def O2 : Nat := 288230376151711744 -- O^2
def S2O : Nat := 144115188075855872 -- S2 * O

/-- Convert signed `x : S` to `floor(x / 2^sh) - (if isDiag then dim else 0) + O`
(requires `B_{ij} + O ≥ 0`, which is sound whenever `checkMatNat` succeeds on `B`,
checked explicitly via `S.inRangeOff` so no `Nat.sub` underflow can ever occur!). -/
def S.shrFloorNeg (sh : Nat) (a : Nat) : Nat :=
  Nat.shiftRight (Nat.add a (Nat.sub (Nat.shiftLeft 1 sh) 1)) sh

/-- Checked conversion to offset-`O` Nat: returns `some (B_ij + O)` only if no underflow occurs! -/
def S.toOffNatChecked (sh dim : Nat) (isDiag : Bool) : S → Option Nat
  | S.p a =>
    let q := Nat.shiftRight a sh
    if isDiag then
      if Nat.ble dim (Nat.add q O) then some (Nat.sub (Nat.add q O) dim) else none
    else some (Nat.add q O)
  | S.m 0 =>
    if isDiag then
      if Nat.ble dim O then some (Nat.sub O dim) else none
    else some O
  | S.m a =>
    let q := S.shrFloorNeg sh a
    let sub := if isDiag then Nat.add q dim else q
    if Nat.ble sub O then some (Nat.sub O sub) else none

def S.toOffNat (sh dim : Nat) (isDiag : Bool) : S → Nat
  | S.p a =>
    let q := Nat.shiftRight a sh
    if isDiag then Nat.sub (Nat.add q O) dim else Nat.add q O
  | S.m 0 => if isDiag then Nat.sub O dim else O
  | S.m a =>
    let q := S.shrFloorNeg sh a
    if isDiag then Nat.sub O (Nat.add q dim) else Nat.sub O q

/-- Fast range check ensuring `S.toOffNat` never underflows: for `S.m a`, `q + dim ≤ O`. -/
def S.noUnderflow (sh dim : Nat) (isDiag : Bool) : S → Bool
  | S.p _ => true
  | S.m 0 => Nat.ble dim O
  | S.m a =>
    let q := S.shrFloorNeg sh a
    Nat.ble (if isDiag then Nat.add q dim else q) O

/-! ### Exact `1×1`, `2×2`, and `n×n` (`n ≥ 3`) positive-definiteness checkers -/

def checkBlock1 : S → Bool
  | S.p v => Nat.ble 1 v
  | S.m _ => false

def checkBlock2 (a b c : S) : Bool :=
  match a, c with
  | S.p av, S.p cv =>
    if Nat.ble 1 av then
      let bv := match b with | S.p v => v | S.m v => v
      Nat.ble (Nat.add (Nat.mul bv bv) 1) (Nat.mul av cv)
    else false
  | _, _ => false

def absDiffOff (S2b : Nat) : List Nat → List Nat → Nat → Nat → Nat → Nat
  | a :: as, b :: bs, dot, s, mO2 =>
    absDiffOff S2b as bs (Nat.add dot (Nat.mul a b)) (Nat.add s (Nat.add a b)) (Nat.add mO2 O2)
  | _, _, dot, s, mO2 =>
    let pos := Nat.add S2b (Nat.mul O s)
    let neg := Nat.add dot mO2
    if Nat.ble neg pos then Nat.sub pos neg else Nat.sub neg pos

def diagDiffOff (S2b : Nat) : List Nat → Nat → Nat → Nat → Nat
  | a :: as, dot, s, mO2 =>
    diagDiffOff S2b as (Nat.add dot (Nat.mul a a)) (Nat.add s (Nat.add a a)) (Nat.add mO2 O2)
  | _, dot, s, mO2 =>
    Nat.sub (Nat.add S2b (Nat.mul O s)) (Nat.add dot mO2)

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

def scanRow (rowLi : List Nat) (diag : Nat) (cont : List Nat → Bool) :
    List Nat → List (List Nat) → List Nat → Nat → List Nat → Bool
  | aij :: as, rowLj :: ls, oj :: os, oi, acc =>
    let e := absDiffOff (Nat.mul S2 aij) rowLi rowLj S2O 0 0
    scanRow rowLi diag cont as ls os (Nat.add oi e) (Nat.add oj e :: acc)
  | [], [], [], oi, acc =>
    if Nat.ble (Nat.add oi 1) diag then cont (revAcc acc []) else false
  | _, _, _, _, _ => false

def checkUpperRows : List (List Nat) → List (List Nat) → List Nat → Bool
  | [], [], [] => true
  | (aii :: aTail) :: restA, rowLi :: restL, oi :: offTail =>
    let diag := diagDiffOff (Nat.mul S2 aii) rowLi S2O 0 0
    scanRow rowLi diag (checkUpperRows restA restL) aTail restL offTail oi []
  | _, _, _ => false

def zeros : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: zeros k

/-- Check that `rowsL` has lower-triangular shape (row `i` has length `i + 1`) and
`rowsA` has upper-triangular shape (row `i` has length `dim - i`). -/
def checkShapes : Nat → Nat → List (List Nat) → List (List Nat) → Bool
  | 0, _, [], [] => true
  | rem + 1, rowLen, rowL :: restL, rowA :: restA =>
    if Nat.beq rowL.length rowLen && Nat.beq rowA.length (Nat.add rem 1) then
      checkShapes rem (Nat.add rowLen 1) restL restA
    else false
  | _, _, _, _ => false

def checkMatNat (dim : Nat) (rowsL rowsA : List (List Nat)) : Bool :=
  if checkShapes dim 1 rowsL rowsA then
    checkUpperRows rowsA rowsL (zeros dim)
  else false

/-! ### Exact Bernstein axis matrices and 4-stage sparse control evaluation -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Nat.add (chooseNat n k) (chooseNat n (k + 1))

def lcmNat (a b : Nat) : Nat :=
  if Nat.beq a 0 || Nat.beq b 0 then 0 else Nat.mul (Nat.div a (Nat.gcd a b)) b

def lcmBinom (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | j + 1, acc => go j (lcmNat acc (chooseNat n j))
  go (Nat.add n 1) 1

def sumAxisTerm (a h n L d k : Nat) : Nat :=
  let m := if Nat.ble d k then d else k
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | rem + 1, acc =>
      let j := rem
      let term := Nat.mul (Nat.mul (Nat.mul (chooseNat d j) (Nat.pow a (Nat.sub d j)))
        (Nat.mul (Nat.pow h j) (chooseNat k j))) (Nat.div L (chooseNat n j))
      go rem (Nat.add acc term)
  go (Nat.add m 1) 0

def axisEntry (N a h r n d k : Nat) : Nat :=
  let L := lcmBinom n
  let wt := if Nat.beq r 1 then Nat.add k 1 else Nat.sub (Nat.add n 1) k
  Nat.mul (Nat.mul wt (Nat.pow N (Nat.sub n d))) (sumAxisTerm a h n L d k)

def listRange (n : Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, acc => acc
    | k + 1, acc => go k (k :: acc)
  go n []

def axisNat (N a h r n : Nat) : List (List Nat) :=
  (listRange (Nat.add n 1)).map fun d =>
    (listRange (Nat.add n 1)).map fun k => axisEntry N a h r n d k

/-! ### Sparse polynomial representation and 4-stage evaluation -/

abbrev Entries := List (List (Nat × List (Nat × List (Nat × S))))
abbrev CornerEval := List (List (Nat × List (Nat × S)))
abbrev StageYEval := List (List (Nat × S))

def nthS : List S → Nat → S
  | [], _ => S.p 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthS xs k

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def nthListNat : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthListNat xs k

def evalDotPN (row : List S) : List (Nat × S) → Nat → Nat → S
  | [], p, n => if Nat.ble n p then S.p (Nat.sub p n) else S.m (Nat.sub n p)
  | (idx, c) :: rest, p, n =>
    match nthS row idx, c with
    | S.p a, S.p b => evalDotPN row rest (Nat.add p (Nat.mul a b)) n
    | S.m a, S.m b => evalDotPN row rest (Nat.add p (Nat.mul a b)) n
    | S.p a, S.m b => evalDotPN row rest p (Nat.add n (Nat.mul a b))
    | S.m a, S.p b => evalDotPN row rest p (Nat.add n (Nat.mul a b))

def evalCorner (row : List S) (entries : Entries) : CornerEval :=
  entries.map fun e => e.map fun (i, jlist) => (i, jlist.map fun (j, cs) => (j, evalDotPN row cs 0 0))

def evalYDot (Y : List (List Nat)) (m_idx : Nat) : List (Nat × S) → Nat → Nat → S
  | [], p, n => if Nat.ble n p then S.p (Nat.sub p n) else S.m (Nat.sub n p)
  | (j, S.p a) :: rest, p, n =>
    evalYDot Y m_idx rest (Nat.add p (Nat.mul a (nthNat (nthListNat Y j) m_idx))) n
  | (j, S.m a) :: rest, p, n =>
    evalYDot Y m_idx rest p (Nat.add n (Nat.mul a (nthNat (nthListNat Y j) m_idx)))

def combineYEntry (ny m : Nat) (Y0 Y1 : List (List Nat)) :
    List (Nat × List (Nat × S)) → List (Nat × List (Nat × S)) → List (Nat × S)
  | (i, j0) :: r0, (_, j1) :: r1 =>
    let v0 := if Nat.ble m ny then evalYDot Y0 m j0 0 0 else S.p 0
    let v1 := if Nat.ble 1 m then evalYDot Y1 (Nat.sub m 1) j1 0 0 else S.p 0
    (i, S.add v0 v1) :: combineYEntry ny m Y0 Y1 r0 r1
  | _, _ => []

def evalStageY (ny m : Nat) (Y0 Y1 : List (List Nat)) (c0 c1 : CornerEval) : StageYEval :=
  List.zipWith (combineYEntry ny m Y0 Y1) c0 c1

def evalXDot (X : List (List Nat)) (k_idx : Nat) : List (Nat × S) → Nat → Nat → S
  | [], p, n => if Nat.ble n p then S.p (Nat.sub p n) else S.m (Nat.sub n p)
  | (i, S.p a) :: rest, p, n =>
    evalXDot X k_idx rest (Nat.add p (Nat.mul a (nthNat (nthListNat X i) k_idx))) n
  | (i, S.m a) :: rest, p, n =>
    evalXDot X k_idx rest p (Nat.add n (Nat.mul a (nthNat (nthListNat X i) k_idx)))

def evalFlatKM (nx k : Nat) (X0 X1 : List (List Nat)) (p0 p1 : StageYEval) : List S :=
  List.zipWith (fun e0 e1 =>
    let v0 := if Nat.ble k nx then evalXDot X0 k e0 0 0 else S.p 0
    let v1 := if Nat.ble 1 k then evalXDot X1 (Nat.sub k 1) e1 0 0 else S.p 0
    S.add v0 v1) p0 p1

def evalControlsFlat (N a c h nx ny : Nat) (r00 r01 r10 r11 : List S) (entries : Entries)
    (k m : Nat) : List S :=
  let X0 := axisNat N a h 0 nx
  let X1 := axisNat N a h 1 nx
  let Y0 := axisNat N c h 0 ny
  let Y1 := axisNat N c h 1 ny
  let c00 := evalCorner r00 entries
  let c01 := evalCorner r01 entries
  let c10 := evalCorner r10 entries
  let c11 := evalCorner r11 entries
  let p0 := evalStageY ny m Y0 Y1 c00 c01
  let p1 := evalStageY ny m Y0 Y1 c10 c11
  evalFlatKM nx k X0 X1 p0 p1

/-! ### Converting flat `List S` to upper-triangular offset-`O` matrix with underflow check -/

def matchRowOff (sh dim : Nat) : Bool → List S → List Nat → (Bool → List S → Bool) → Bool
  | _, xs, [], cont => cont true xs
  | isDiag, x :: xs, b :: bs, cont =>
    if S.noUnderflow sh dim isDiag x && Nat.beq (S.toOffNat sh dim isDiag x) b then
      matchRowOff sh dim false xs bs cont
    else false
  | _, [], _ :: _, _ => false

/-- Check simultaneously that `flat` has the right length, no underflow occurs, and
its shifted-offset upper-triangular entries equal `B` (and return `cont rest`). -/
def matchUpperOff (sh dim : Nat) : List S → List (List Nat) → (List S → Bool) → Bool
  | xs, [], cont => cont xs
  | xs, rowB :: restB, cont =>
    matchRowOff sh dim true xs rowB fun ok tail =>
      if ok then matchUpperOff sh dim tail restB cont else false

def flatToUpperChecked (sh dim : Nat) : Nat → List S → Option (List (List Nat) × List S)
  | 0, xs => some ([], xs)
  | rem + 1, xs =>
    let rec takeRow : Nat → Bool → List S → Option (List Nat × List S)
      | 0, _, rest => some ([], rest)
      | k + 1, isDiag, x :: rest =>
        match S.toOffNatChecked sh dim isDiag x, takeRow k false rest with
        | some v, some (r, tail) => some (v :: r, tail)
        | _, _ => none
      | _ + 1, _, [] => none
    match takeRow (Nat.add rem 1) true xs with
    | some (r, tail) =>
      match flatToUpperChecked sh dim rem tail with
      | some (rs, fin) => some (r :: rs, fin)
      | none => none
    | none => none

/-- Witness-free specification: every block in `dims` of `flat` is certified positive definite! -/
def BlocksPD : List Nat → List S → Prop
  | [], [] => True
  | 1 :: ds, a :: rest => checkBlock1 a = true ∧ BlocksPD ds rest
  | 2 :: ds, a :: b :: c :: rest => checkBlock2 a b c = true ∧ BlocksPD ds rest
  | d :: ds, flat =>
    ∃ sh B L rest,
      flatToUpperChecked sh d d flat = some (B, rest) ∧
      checkMatNat d L B = true ∧
      BlocksPD ds rest
  | _, _ => False

/-- Section specification: every Bernstein control matrix `(k, m)` for `k < nx+2, m < ny+2`
satisfies `BlocksPD`. -/
def SectionOK (N a c h nx ny : Nat) (dims : List Nat)
    (r00 r01 r10 r11 : List S) (entries : Entries) : Prop :=
  ∀ k m, k < nx + 2 → m < ny + 2 →
    BlocksPD dims (evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries k m)

/-! ### Staged verification helpers (pure structural proofs connecting `Eq.refl` to `SectionOK`) -/

/-- Check all small (`1×1` and `2×2`) blocks in `flat` directly (no Cholesky needed!). -/
def checkSmallBlocks : List Nat → List S → Bool
  | [], [] => true
  | 1 :: ds, a :: rest => checkBlock1 a && checkSmallBlocks ds rest
  | 2 :: ds, a :: b :: c :: rest => checkBlock2 a b c && checkSmallBlocks ds rest
  | _, _ => false

theorem blocksPD_of_checkSmallBlocks : ∀ (dims : List Nat) (flat : List S),
    checkSmallBlocks dims flat = true → BlocksPD dims flat
  | [], [], _ => trivial
  | 1 :: ds, a :: rest, h => by
    simp only [checkSmallBlocks, Bool.and_eq_true] at h
    exact ⟨h.1, blocksPD_of_checkSmallBlocks ds rest h.2⟩
  | 2 :: ds, a :: b :: c :: rest, h => by
    simp only [checkSmallBlocks, Bool.and_eq_true] at h
    exact ⟨h.1, blocksPD_of_checkSmallBlocks ds rest h.2⟩
  | [], _ :: _, h => by simp [checkSmallBlocks] at h
  | 0 :: _, _, h => by simp [checkSmallBlocks] at h
  | 1 :: _, [], h => by simp [checkSmallBlocks] at h
  | 2 :: _, [], h => by simp [checkSmallBlocks] at h
  | 2 :: _, [_], h => by simp [checkSmallBlocks] at h
  | 2 :: _, [_, _], h => by simp [checkSmallBlocks] at h
  | (_ + 3) :: _, _, h => by simp [checkSmallBlocks] at h

/-- Check `[d]` (single block of size `d ≥ 3`) against precomputed `(sh, B, L)`. -/
theorem blocksPD_single_large (d : Nat) (hd : 3 ≤ d) (flat : List S) (sh : Nat)
    (B L : List (List Nat))
    (hmatch : flatToUpperChecked sh d d flat = some (B, []))
    (hpd : checkMatNat d L B = true) :
    BlocksPD [d] flat := by
  match d, hd with
  | d' + 3, _ => exact ⟨sh, B, L, [], hmatch, hpd, trivial⟩

/-- Check `[6, 1]` (used by `norm402`/`norm368` `deg=(4,4)` section!) against `(sh, B, L)`. -/
theorem blocksPD_six_one (flat : List S) (sh : Nat) (B L : List (List Nat)) (a1 : S)
    (hmatch : flatToUpperChecked sh 6 6 flat = some (B, [a1]))
    (hpd : checkMatNat 6 L B = true)
    (h1 : checkBlock1 a1 = true) :
    BlocksPD [6, 1] flat :=
  ⟨sh, B, L, [a1], hmatch, hpd, ⟨h1, trivial⟩⟩

/-- Bridge from `evalControlsFlat` to staged `X0, X1, Y0, Y1, c00..c11, p0, p1`. -/
theorem evalControlsFlat_staged {N a c h nx ny : Nat} {r00 r01 r10 r11 : List S}
    {entries : Entries} {k m : Nat}
    {X0 X1 Y0 Y1 : List (List Nat)}
    (hX0 : axisNat N a h 0 nx = X0) (hX1 : axisNat N a h 1 nx = X1)
    (hY0 : axisNat N c h 0 ny = Y0) (hY1 : axisNat N c h 1 ny = Y1)
    {c00 c01 c10 c11 : CornerEval}
    (hc00 : evalCorner r00 entries = c00) (hc01 : evalCorner r01 entries = c01)
    (hc10 : evalCorner r10 entries = c10) (hc11 : evalCorner r11 entries = c11)
    {p0 p1 : StageYEval}
    (hp0 : evalStageY ny m Y0 Y1 c00 c01 = p0)
    (hp1 : evalStageY ny m Y0 Y1 c10 c11 = p1) :
    evalControlsFlat N a c h nx ny r00 r01 r10 r11 entries k m =
      evalFlatKM nx k X0 X1 p0 p1 := by
  unfold evalControlsFlat
  dsimp only
  rw [hX0, hX1, hY0, hY1, hc00, hc01, hc10, hc11, hp0, hp1]

/-- Helper: verify `P k` for all `k < n` by checking a list-indexed boolean over `0..n-1`. -/
def checkForRange (n : Nat) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => if f k then go k else false
  go n

theorem checkForRange_sound (n : Nat) (f : Nat → Bool) (h : checkForRange n f = true) :
    ∀ k, k < n → f k = true := by
  unfold checkForRange at h
  suffices ∀ m, checkForRange.go f m = true → ∀ k, k < m → f k = true from this n h
  intro m hm k hk
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m' ih =>
    unfold checkForRange.go at hm
    cases hfk : f m' with
    | false => rw [hfk] at hm; exact Bool.noConfusion hm
    | true =>
      rw [hfk] at hm
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl hlt => exact ih hm hlt
      | inr heq => subst heq; exact hfk

/-- Helper: verify a 2D property `P k m` for `k < nx+2, m < ny+2` using `p0s[m]`, `p1s[m]` lists! -/
def checkSmallKM (dims : List Nat) (nx : Nat) (X0 X1 : List (List Nat))
    (p0s p1s : List StageYEval) (ny : Nat) : Bool :=
  checkForRange (ny + 2) fun m =>
    match p0s[m]?, p1s[m]? with
    | some p0, some p1 =>
      checkForRange (nx + 2) fun k =>
        checkSmallBlocks dims (evalFlatKM nx k X0 X1 p0 p1)
    | _, _ => false

theorem sectionOK_small {N a c h nx ny : Nat} {dims : List Nat}
    {r00 r01 r10 r11 : List S} {entries : Entries}
    {X0 X1 Y0 Y1 : List (List Nat)}
    (hX0 : axisNat N a h 0 nx = X0) (hX1 : axisNat N a h 1 nx = X1)
    (hY0 : axisNat N c h 0 ny = Y0) (hY1 : axisNat N c h 1 ny = Y1)
    {c00 c01 c10 c11 : CornerEval}
    (hc00 : evalCorner r00 entries = c00) (hc01 : evalCorner r01 entries = c01)
    (hc10 : evalCorner r10 entries = c10) (hc11 : evalCorner r11 entries = c11)
    (p0s p1s : List StageYEval)
    (hp0 : ∀ m, m < ny + 2 → p0s[m]? = some (evalStageY ny m Y0 Y1 c00 c01))
    (hp1 : ∀ m, m < ny + 2 → p1s[m]? = some (evalStageY ny m Y0 Y1 c10 c11))
    (hall : checkSmallKM dims nx X0 X1 p0s p1s ny = true) :
    SectionOK N a c h nx ny dims r00 r01 r10 r11 entries := by
  intro k m hk hm
  have hm_ok := checkForRange_sound (ny + 2) _ hall m hm
  rw [hp0 m hm, hp1 m hm] at hm_ok
  have hk_ok := checkForRange_sound (nx + 2) _ hm_ok k hk
  rw [evalControlsFlat_staged hX0 hX1 hY0 hY1 hc00 hc01 hc10 hc11 rfl rfl]
  exact blocksPD_of_checkSmallBlocks dims _ hk_ok

/-- Single large block `[d]` (`d ≥ 3`) staged verifier:
- `hB` checks Stage 3 (`flatToUpperChecked sh d d (evalFlatKM ...) == some (B, [])`) for ALL `(k, m)`
- `hPD` checks Stage 4 (`checkMatNat d L B`) for ALL `(k, m)`! -/
def checkStageBSingle (d nx ny : Nat) (X0 X1 : List (List Nat))
    (p0s p1s : List StageYEval) (shs : List Nat) (Bs : List (List (List Nat))) : Bool :=
  checkForRange (ny + 2) fun m =>
    match p0s[m]?, p1s[m]? with
    | some p0, some p1 =>
      checkForRange (nx + 2) fun k =>
        let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
        match shs[idx]?, Bs[idx]? with
        | some sh, some B =>
          match flatToUpperChecked sh d d (evalFlatKM nx k X0 X1 p0 p1) with
          | some (B', []) => B' == B
          | _ => false
        | _, _ => false
    | _, _ => false

def checkStagePDSingle (d total : Nat) (Ls Bs : List (List (List Nat))) : Bool :=
  checkForRange total fun idx =>
    match Ls[idx]?, Bs[idx]? with
    | some L, some B => checkMatNat d L B
    | _, _ => false

theorem sectionOK_single_large {N a c h nx ny d : Nat} (hd : 3 ≤ d)
    {r00 r01 r10 r11 : List S} {entries : Entries}
    {X0 X1 Y0 Y1 : List (List Nat)}
    (hX0 : axisNat N a h 0 nx = X0) (hX1 : axisNat N a h 1 nx = X1)
    (hY0 : axisNat N c h 0 ny = Y0) (hY1 : axisNat N c h 1 ny = Y1)
    {c00 c01 c10 c11 : CornerEval}
    (hc00 : evalCorner r00 entries = c00) (hc01 : evalCorner r01 entries = c01)
    (hc10 : evalCorner r10 entries = c10) (hc11 : evalCorner r11 entries = c11)
    (p0s p1s : List StageYEval)
    (hp0 : ∀ m, m < ny + 2 → p0s[m]? = some (evalStageY ny m Y0 Y1 c00 c01))
    (hp1 : ∀ m, m < ny + 2 → p1s[m]? = some (evalStageY ny m Y0 Y1 c10 c11))
    (shs : List Nat) (Bs Ls : List (List (List Nat)))
    (hB : checkStageBSingle d nx ny X0 X1 p0s p1s shs Bs = true)
    (hPD : checkStagePDSingle d ((nx + 2) * (ny + 2)) Ls Bs = true) :
    SectionOK N a c h nx ny [d] r00 r01 r10 r11 entries := by
  intro k m hk hm
  have hm_ok := checkForRange_sound (ny + 2) _ hB m hm
  rw [hp0 m hm, hp1 m hm] at hm_ok
  have hk_ok := checkForRange_sound (nx + 2) _ hm_ok k hk
  dsimp only at hk_ok
  let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
  have hidx_lt : idx < (nx + 2) * (ny + 2) := by
    have hk' : k + 1 ≤ nx + 2 := hk
    have hmul : k * (ny + 2) + (ny + 2) ≤ (nx + 2) * (ny + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (ny + 2) hk'
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (k * (ny + 2))) hmul
  have hpd_ok := checkForRange_sound ((nx + 2) * (ny + 2)) _ hPD idx hidx_lt
  cases hsh : shs[idx]? with
  | none => rw [hsh] at hk_ok; exact Bool.noConfusion hk_ok
  | some sh =>
    cases hBi : Bs[idx]? with
    | none => rw [hsh, hBi] at hk_ok; exact Bool.noConfusion hk_ok
    | some B =>
      cases hLi : Ls[idx]? with
      | none => rw [hLi] at hpd_ok; exact Bool.noConfusion hpd_ok
      | some L =>
        rw [hsh, hBi] at hk_ok
        rw [hLi, hBi] at hpd_ok
        dsimp only at hk_ok hpd_ok
        cases hfl : flatToUpperChecked sh d d
            (evalFlatKM nx k X0 X1 (evalStageY ny m Y0 Y1 c00 c01) (evalStageY ny m Y0 Y1 c10 c11)) with
        | none => rw [hfl] at hk_ok; exact Bool.noConfusion hk_ok
        | some pr =>
          rcases pr with ⟨B', rest⟩
          cases rest with
          | cons _ _ => rw [hfl] at hk_ok; exact Bool.noConfusion hk_ok
          | nil =>
            rw [hfl] at hk_ok
            dsimp only at hk_ok
            have hBeq : B' = B := beq_iff_eq.mp hk_ok
            subst hBeq
            rw [evalControlsFlat_staged hX0 hX1 hY0 hY1 hc00 hc01 hc10 hc11 rfl rfl]
            exact blocksPD_single_large d hd _ sh B' L hfl hpd_ok

/-- `[6, 1]` block staged verifier (for `norm402`/`norm368` `deg=(4,4)` section!). -/
def checkStageBSixOne (nx ny : Nat) (X0 X1 : List (List Nat))
    (p0s p1s : List StageYEval) (shs : List Nat) (Bs : List (List (List Nat))) : Bool :=
  checkForRange (ny + 2) fun m =>
    match p0s[m]?, p1s[m]? with
    | some p0, some p1 =>
      checkForRange (nx + 2) fun k =>
        let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
        match shs[idx]?, Bs[idx]? with
        | some sh, some B =>
          match flatToUpperChecked sh 6 6 (evalFlatKM nx k X0 X1 p0 p1) with
          | some (B', [a1]) => (B' == B) && checkBlock1 a1
          | _ => false
        | _, _ => false
    | _, _ => false

theorem sectionOK_six_one {N a c h nx ny : Nat}
    {r00 r01 r10 r11 : List S} {entries : Entries}
    {X0 X1 Y0 Y1 : List (List Nat)}
    (hX0 : axisNat N a h 0 nx = X0) (hX1 : axisNat N a h 1 nx = X1)
    (hY0 : axisNat N c h 0 ny = Y0) (hY1 : axisNat N c h 1 ny = Y1)
    {c00 c01 c10 c11 : CornerEval}
    (hc00 : evalCorner r00 entries = c00) (hc01 : evalCorner r01 entries = c01)
    (hc10 : evalCorner r10 entries = c10) (hc11 : evalCorner r11 entries = c11)
    (p0s p1s : List StageYEval)
    (hp0 : ∀ m, m < ny + 2 → p0s[m]? = some (evalStageY ny m Y0 Y1 c00 c01))
    (hp1 : ∀ m, m < ny + 2 → p1s[m]? = some (evalStageY ny m Y0 Y1 c10 c11))
    (shs : List Nat) (Bs Ls : List (List (List Nat)))
    (hB : checkStageBSixOne nx ny X0 X1 p0s p1s shs Bs = true)
    (hPD : checkStagePDSingle 6 ((nx + 2) * (ny + 2)) Ls Bs = true) :
    SectionOK N a c h nx ny [6, 1] r00 r01 r10 r11 entries := by
  intro k m hk hm
  have hm_ok := checkForRange_sound (ny + 2) _ hB m hm
  rw [hp0 m hm, hp1 m hm] at hm_ok
  have hk_ok := checkForRange_sound (nx + 2) _ hm_ok k hk
  dsimp only at hk_ok
  let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
  have hidx_lt : idx < (nx + 2) * (ny + 2) := by
    have hk' : k + 1 ≤ nx + 2 := hk
    have hmul : k * (ny + 2) + (ny + 2) ≤ (nx + 2) * (ny + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (ny + 2) hk'
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (k * (ny + 2))) hmul
  have hpd_ok := checkForRange_sound ((nx + 2) * (ny + 2)) _ hPD idx hidx_lt
  cases hsh : shs[idx]? with
  | none => rw [hsh] at hk_ok; exact Bool.noConfusion hk_ok
  | some sh =>
    cases hBi : Bs[idx]? with
    | none => rw [hsh, hBi] at hk_ok; exact Bool.noConfusion hk_ok
    | some B =>
      cases hLi : Ls[idx]? with
      | none => rw [hLi] at hpd_ok; exact Bool.noConfusion hpd_ok
      | some L =>
        rw [hsh, hBi] at hk_ok
        rw [hLi, hBi] at hpd_ok
        dsimp only at hk_ok hpd_ok
        cases hfl : flatToUpperChecked sh 6 6
            (evalFlatKM nx k X0 X1 (evalStageY ny m Y0 Y1 c00 c01) (evalStageY ny m Y0 Y1 c10 c11)) with
        | none => rw [hfl] at hk_ok; exact Bool.noConfusion hk_ok
        | some pr =>
          rcases pr with ⟨B', rest⟩
          cases rest with
          | nil => rw [hfl] at hk_ok; exact Bool.noConfusion hk_ok
          | cons a1 rest2 =>
            cases rest2 with
            | cons _ _ => rw [hfl] at hk_ok; exact Bool.noConfusion hk_ok
            | nil =>
              rw [hfl] at hk_ok
              dsimp only at hk_ok
              simp only [Bool.and_eq_true] at hk_ok
              have hBeq : B' = B := beq_iff_eq.mp hk_ok.1
              subst hBeq
              rw [evalControlsFlat_staged hX0 hX1 hY0 hY1 hc00 hc01 hc10 hc11 rfl rfl]
              exact blocksPD_six_one _ sh B' L a1 hfl hpd_ok hk_ok.2

/-- Helper to prove `∀ m, m < n → xs[m]? = some (f m)` from a single `Eq.refl` on `xs == (listRange n).map f`! -/
theorem getElem?_eq_of_eq_map {α : Type} (n : Nat) (f : Nat → α) (xs : List α)
    (heq : xs = (listRange n).map f) :
    ∀ m, m < n → xs[m]? = some (f m) := by
  subst heq
  intro m hm
  have hlen : (listRange n).length = n := by
    unfold listRange
    suffices ∀ k acc, (listRange.go k acc).length = k + acc.length by
      simpa using this n []
    intro k
    induction k with
    | zero => intro acc; simp [listRange.go]
    | succ k' ih => intro acc; simp [listRange.go, ih]; omega
  have hget : ∀ k (acc : List Nat) (i : Nat), i < k → (listRange.go k acc)[i]? = some i := by
    intro k
    induction k with
    | zero => intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ k' ih =>
      intro acc i hi
      unfold listRange.go
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih (k' :: acc) i hlt
      | inr heq' =>
        subst i
        have hgo_append : ∀ j (a : List Nat), listRange.go j a = listRange.go j [] ++ a := by
          intro j
          induction j with
          | zero => intro a; simp [listRange.go]
          | succ j' ihj =>
            intro a
            unfold listRange.go
            rw [ihj (j' :: a), ihj [j'], List.append_assoc]
            rfl
        rw [hgo_append k' (k' :: acc)]
        have hlen' : (listRange.go k' []).length = k' := by
          suffices ∀ j acc', (listRange.go j acc').length = j + acc'.length by simpa using this k' []
          intro j
          induction j with
          | zero => intro acc'; simp [listRange.go]
          | succ j' ihj => intro acc'; simp [listRange.go, ihj]; omega
        rw [List.getElem?_append_right (Nat.le_of_eq hlen')]
        simp [hlen']
  rw [List.getElem?_map, show (listRange n)[m]? = some m from hget n [] m hm]
  rfl

#print axioms sectionOK_small
#print axioms sectionOK_single_large
#print axioms sectionOK_six_one
#print axioms getElem?_eq_of_eq_map
end Qutrit.BernsteinCore
