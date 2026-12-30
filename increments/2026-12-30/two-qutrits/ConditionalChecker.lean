/-! Pure zero-Mathlib kernel checker for `a22886` Lemma `lem:extensions`
(`checks/conditional.py`), verifying box enclosures for `tr K^2 ≤ k` on
`(g, b, s) ∈ [gLo, gHi] × [0, 2] × [-1, 1]` at scale `S = 10^8`.

Zero `WellFounded.fix`, zero `Nat.sqrt` in the kernel:
- Subdivision is driven structurally by an explicit `SplitTree`.
- Each leaf supplies an integer witness `r : Nat` checked by a single
  multiplication `radicand ≤ r * r`. -/

namespace Qutrit.ConditionalChecker

def S : Int := 100000000

/-- Floor division by positive `S`: `d a b ≤ a * b / S`. -/
def d (a b : Int) : Int := Int.fdiv (a * b) S

/-- Ceiling division by positive `S`: `a * b / S ≤ u a b`. -/
def u (a b : Int) : Int := Int.fdiv (a * b + S - 1) S

/-- Ceiling division by positive `b`: `a * S / b ≤ div a b`. -/
def div (a b : Int) : Int := Int.fdiv (a * S + b - 1) b

def qu (a : Int) : Int := u a a

/-- Exact fixed-point enclosure `bnd` of `conditional.py` on box
`[a, A] × [b, B] × [s, R]` at fixed `e`, using supplied square-root upper bound `r : Nat`.
Returns `true` iff either the box is pruned (empty / infeasible) or `bnd ≤ k` with valid `r`. -/
def leafOK (a A b B s R e k : Int) (r : Nat) : Bool :=
  if s > S - b then true
  else
    let R' := min R (S - b)
    let p := Int.fdiv (a * a * S) (S * S + a * a)
    let AA := u A A
    let P := div AA (S + AA)
    let C := S - b
    let L := max 0 (u P (S - d e s))
    let c := C + div L e
    let ag := d p (S - u e R')
    if c < 0 then true
    else
      let tt := d (Int.fdiv (a * S * S) (S * S + a * a)) (S - u e R')
      let aa := d a a
      let tau := C + max (u aa R') (u AA R')
      let rad := u (S - ag) (u c e)
      -- Witness check: `rad * S ≤ r * r` (so `r / S ≥ √(rad / S)`!)
      let rOK := decide (rad * S ≤ (r : Int) * (r : Int))
      let j1 := div ((r : Int) - tt) e
      let j2 := div tau (2 * (if tau > 0 then a else A))
      let j := min j1 j2
      let z := u A B
      let T := tau + z
      let h := j + Int.fdiv (B + 1) 2
      if h < 0 || T < 0 then rOK
      else
        let J1 := T + 2 * u A h
        let J2 := div c (S - P)
        let J3 := div (u c (S + AA) + J1) (2 * S + aa)
        let J := min J1 (min J2 J3)
        let H := 2 * (if j ≥ 0 then u j (j + B) else u j (j + b))
        let tau0 := max 0 tau
        let rem1 := u T T - min (d z (d (S + aa) s)) (d z (d (S + AA) s))
        let rem2 := if s > 0 then max rem1 (u tau0 tau0) else rem1
        let x := if s * R' ≥ 0 then min (Int.ofNat s.natAbs) (Int.ofNat R'.natAbs) else 0
        let corr := d (d aa (2 * S + aa)) (d x x)
        let rem := rem2 - corr
        let Z :=
          if j < 0 then
            let H0 := -2 * d j j
            let z0 := -2 * d A j
            let rem0 := qu (max 0 (tau + z0)) + max 0 (-d z0 (d (S + AA) s)) - corr
            max (H + rem) (H0 + rem0)
          else H + rem
        let ans := u B B + 2 * u B J + Z
        rOK && decide (ans ≤ k)

/-- Explicit binary subdivision tree (pure structural recursion, zero `WellFounded.fix`). -/
inductive SplitTree where
  | leaf (r : Nat) : SplitTree
  | g (lo hi : SplitTree) : SplitTree
  | b (lo hi : SplitTree) : SplitTree
  | s (lo hi : SplitTree) : SplitTree

/-- Verify a `SplitTree` covers `[a, A] × [b, B] × [s, R]` for parameters `(e, k)`. -/
def checkTree (e k : Int) (a A b B s R : Int) : SplitTree → Bool
  | .leaf r => leafOK a A b B s R e k r
  | .g t1 t2 =>
    let m := Int.fdiv (a + A) 2
    checkTree e k a m b B s R t1 && checkTree e k m A b B s R t2
  | .b t1 t2 =>
    let m := Int.fdiv (b + B) 2
    checkTree e k a A b m s R t1 && checkTree e k a A m B s R t2
  | .s t1 t2 =>
    let m := Int.fdiv (s + R) 2
    checkTree e k a A b B s m t1 && checkTree e k a A b B m R t2

/-- Top-level row certificate check for `g ∈ [gLo, gHi]` (scaled by `10^8`),
covering `(b, s) ∈ [0, 2] × [-1, 1]`. -/
def checkRow (gLo gHi e k : Int) (t : SplitTree) : Bool :=
  checkTree e k gLo gHi 0 (2 * S) (-S) S t

/-- Zero-overhead O(1) structural combiners so sharded tree proofs never re-evaluate subtrees! -/
theorem checkTree_g {e k a A b B s R : Int} {t1 t2 : SplitTree}
    (h1 : checkTree e k a (Int.fdiv (a + A) 2) b B s R t1 = true)
    (h2 : checkTree e k (Int.fdiv (a + A) 2) A b B s R t2 = true) :
    checkTree e k a A b B s R (.g t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

theorem checkTree_b {e k a A b B s R : Int} {t1 t2 : SplitTree}
    (h1 : checkTree e k a A b (Int.fdiv (b + B) 2) s R t1 = true)
    (h2 : checkTree e k a A (Int.fdiv (b + B) 2) B s R t2 = true) :
    checkTree e k a A b B s R (.b t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

theorem checkTree_s {e k a A b B s R : Int} {t1 t2 : SplitTree}
    (h1 : checkTree e k a A b B s (Int.fdiv (s + R) 2) t1 = true)
    (h2 : checkTree e k a A b B (Int.fdiv (s + R) 2) R t2 = true) :
    checkTree e k a A b B s R (.s t1 t2) = true := by
  simp only [checkTree, h1, h2, Bool.and_self]

end Qutrit.ConditionalChecker
