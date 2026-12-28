import Mathlib.Tactic

/-! A reproducible incidence checker for the periodic Haar elimination.
Sites are base-L integers. Edge 4*x+a starts in positive direction a at x. -/
namespace YangMillsTorusPivots
structure Step where
  site : Nat
  a : Nat
  b : Nat
  pivot : Nat
deriving Repr

def advance (L x a : Nat) :=
  let stride := L^a
  if x/stride%L + 1 < L then x+stride else x-(L-1)*stride

def edges (L : Nat) (s : Step) : List Nat :=
  [4*s.site+s.a, 4*(advance L s.site s.a)+s.b,
   4*(advance L s.site s.b)+s.a, 4*s.site+s.b]

def steps (L : Nat) : Nat → List Step
  | 0 => []
  | b+1 =>
    if b = 0 then [] else
    let slice := L^b
    let wrap := (List.range slice).reverse.filterMap fun x => do
      let a ← (List.range b).find? fun i => x/(L^i)%L != 0
      let base := (L-1)*slice+x-L^a
      return ⟨base, a, b, 4*((L-1)*slice+x)+b⟩
    let layers := (List.range (L-1)).reverse.flatMap fun t =>
      (List.range slice).flatMap fun x =>
        (List.range b).map fun a => ⟨t*slice+x, a, b, 4*((t+1)*slice+x)+a⟩
    wrap ++ layers ++ steps L b

/-- Every pivot must occur exactly once in its own face and never in a
remaining face. Sites and directions must lie in the original periodic box. -/
def check (L d : Nat) (w : List Step) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := ∅
  for s in w.reverse do
    let links := edges L s
    if s.site ≥ L^d || s.a ≥ s.b || s.b ≥ d || links.count s.pivot != 1 ||
        seen.contains s.pivot then return false
    for e in links do seen := seen.insert e
  return true

def certificate (L : Nat) :=
  let w := steps L 4
  (w.length, check L 4 w && w.length == 3*(L^4-1))

/-- Rank increment after keeping the wrapping tree, the open temporal
layers and a recursively selected spatial family. -/
theorem rank_step (d L v : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (hv : 1 ≤ v) :
    d*(L-1)*v + (v-1) + (d-1)*(v-1) = d*(L*v-1) := by
  obtain ⟨b,rfl⟩ : ∃ b, d=b+1 := ⟨d-1, by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, L=k+1 := ⟨L-1, by omega⟩
  obtain ⟨u,rfl⟩ : ∃ u, v=u+1 := ⟨v-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show (k+1)*(u+1)=k*u+k+u+1 by ring, Nat.add_sub_cancel]
  ring

end YangMillsTorusPivots
