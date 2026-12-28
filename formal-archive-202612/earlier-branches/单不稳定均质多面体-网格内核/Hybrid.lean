import Samples
import Packed
import Windows
namespace Checkpoint
open Mesh
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def short (x : Sample) := Packed.hybrid x.R x.j x.d x.V x.T x.E

def mask (x : Sample) := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c =>
    let i := x.j+c.toNat
    let line' := line (sqR x.R) (node x.R i) (delta x.R i) (x.E a b) x.d.fan
    Packed.quick x.R (x.V a) (x.T b c) line' x.d.m

theorem hybridAll : entries.all short = true := by decide +kernel

theorem masks : (entries.flatMap mask).count true = 217 ∧
    (entries.flatMap mask).count false = 7 := by decide +kernel

theorem extracted : entries.all Sample.ok = true := by
  apply List.all_eq_true.mpr
  intro x hx
  exact Packed.hybridSound (List.all_eq_true.mp hybridAll x hx)

def sabotage : Sample := {s0 with T := fun _ _ => -2147483648}

theorem failed : sabotage.ok = false ∧ short sabotage = false := by decide +kernel

def feasible (x : Sample) := Interval.possible x.R x.j x.V x.T x.E

theorem unhinted : entries.all feasible = true := by decide +kernel

theorem deduced (x : Sample) (hx : x ∈ entries) :
    box x.R x.j (Interval.select x.R x.j x.V x.T x.E) x.V x.T x.E = true :=
  Interval.recover (List.all_eq_true.mp unhinted x hx)

theorem failedWindow : feasible sabotage = false := by decide +kernel

end Checkpoint
