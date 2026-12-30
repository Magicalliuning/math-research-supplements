import Lean
import Lean.Replay
import Export.Parse

/-!
Rebuild a proof-only module from the public MIT solution export.
Replay every declaration absent from the installed Mathlib through Lean's kernel.
The final theorems also have a normal source-import path.
-/

open Lean

def mark (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "expected NDJSON input and olean output"
  initSearchPath (← findSysroot)
  let target := `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms
  mark "Reading solution declarations"
  let exportEnv ← IO.FS.withFile src .read fun fh =>
    Export.parseStream (IO.FS.Stream.ofHandle fh)
  mark s!"Read {exportEnv.constMap.size} exported declarations"
  let base ← importModules #[{module := `Mathlib}] {}
  if base.contains target then throw <| IO.userError "target already present in base"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n, c) in exportEnv.constMap do
    unless base.toKernelEnv.find? n |>.isSome do
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"non-kernel declaration {n}"
      match c with
      | .axiomInfo _ | .quotInfo _ => throw <| IO.userError s!"new axiom or quotient {n}"
      | _ => fresh := fresh.insert n c
  unless (fresh[target]? matches some (.thmInfo _)) do
    throw <| IO.userError "solution theorem missing"
  mark s!"Replaying {fresh.size} declarations against Mathlib"
  let checked ← base.toKernelEnv.replay fresh
  unless (checked.find? target matches some (.thmInfo _)) do
    throw <| IO.userError "kernel target missing"
  mark s!"Kernel accepted {target}"
  let env := (Environment.ofKernelEnv checked).setMainModule `CheckedLogarithms
  Lean.writeModule env dst
  mark "Wrote CheckedLogarithms"
