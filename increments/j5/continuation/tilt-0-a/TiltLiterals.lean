import TiltChecker
import Lean.Elab.Term

/-! Literal parser for the integer subdivision trees. The parser only
constructs applications of the data constructors. No proposition,
equality or proof is produced by the parser. -/
namespace Qutrit.TiltLiterals
open Lean
open Qutrit.TiltChecker

def num (s : String) : Except String Expr :=
  match s.toNat? with
  | some n => .ok (mkRawNatLit n)
  | none => .error "natural number expected"

def leaf (s : String) : Except String Expr := do
  let [m,r,q,u,t,c,d] := s.splitOn "," | throw "seven entries expected"
  let z := mkApp (mkConst ``Int.ofNat) (← num r)
  let data := mkAppN (mkConst ``LeafWit.mk) #[← num m,z,← num q,← num u,← num t,← num c,← num d]
  return mkApp (mkConst ``TiltTree.leaf) data

def tree (s : String) : Except String Expr := do
  let mut stack : List Expr := []
  for word in (s.splitOn " ").reverse do
    if word == "W" || word == "Z" || word == "E" then
      let x :: y :: tail := stack | throw "split is missing a child"
      let code := if word == "W" then ``TiltTree.wSplit else
        if word == "Z" then ``TiltTree.zSplit else ``TiltTree.eSplit
      stack := mkApp2 (mkConst code) x y :: tail
    else
      stack := (← leaf word) :: stack
  let [v] := stack | throw "expected one tree"
  return v

elab "tiltLit% " s:str : term => do
  match tree s.getString with
  | .ok v => return v
  | .error err => throwError "{err}"

end Qutrit.TiltLiterals
