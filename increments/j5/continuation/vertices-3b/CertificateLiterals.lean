import BernsteinCore
import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-! A term elaborator for large certificate literals. It constructs
only Nat, signed constructors, pairs, and lists. It reads no files,
evaluates no propositions and constructs no proof terms. The Lean
kernel checks the resulting expressions and all certificate equalities. -/
namespace Qutrit.CertificateLiterals
open Lean
open Qutrit.BernsteinCore

inductive FormatTree where
  | nat
  | signed
  | tuple (a b : FormatTree)
  | seq (a : FormatTree)

def FormatTree.ty : FormatTree → Expr
  | .nat => mkConst ``Nat
  | .signed => mkConst ``S
  | .tuple a b => mkApp2 (mkConst ``Prod [.zero,.zero]) a.ty b.ty
  | .seq t => mkApp (mkConst ``List [.zero]) t.ty

def number (word : String) : Except String Nat :=
  match word.toNat? with
  | none => .error "natural number expected"
  | some n => .ok n

def FormatTree.read (shape : FormatTree) (tokens : List String) :
    Except String (Expr × List String) := do
  match shape with
  | .nat =>
    let w :: rest := tokens | throw "missing natural number"
    return (mkRawNatLit (← number w),rest)
  | .signed =>
    let w :: rest := tokens | throw "missing signed number"
    if w.startsWith "-" then
      return (mkApp (mkConst ``S.m) (mkRawNatLit (← number (w.drop 1).toString)),rest)
    return (mkApp (mkConst ``S.p) (mkRawNatLit (← number w)),rest)
  | .tuple a b =>
    let (x,rest) ← a.read tokens
    let (y,tail) ← b.read rest
    return (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) a.ty b.ty x y,tail)
  | .seq t =>
    let w :: rest := tokens | throw "missing list length"
    let n ← number w
    if n > 5000 then throw "list too long"
    let mut args := rest
    let mut acc : List Expr := []
    for _ in [:n] do
      let (item,xs) ← t.read args
      args := xs
      acc := item :: acc
    let α := t.ty
    let cons := mkApp (mkConst ``List.cons [.zero]) α
    let empty := mkApp (mkConst ``List.nil [.zero]) α
    return (acc.foldl (fun xs x => mkApp2 cons x xs) empty,args)
termination_by structural shape

def parse (src : String) : Except String Expr := do
  let tag :: ws := src.splitOn " " | throw "no type tag"
  let shape : FormatTree ← match tag with
    | "r" => pure (.seq .signed)
    | "e" => pure (.seq (.seq (.tuple .nat (.seq (.tuple .nat .signed)))))
    | "y" => pure (.seq (.seq (.seq (.tuple .nat .signed))))
    | "n2" => pure (.seq (.seq .nat))
    | "n4" => pure (.seq (.seq (.seq (.seq .nat))))
    | _ => throw "unknown certificate type"
  let (term,rest) ← shape.read ws
  unless rest.isEmpty do throw "extra data at end of certificate"
  return term

elab "certLit% " s:str : term => do
  match parse s.getString with
  | .ok e => return e
  | .error msg => throwError "{msg}"

end Qutrit.CertificateLiterals
