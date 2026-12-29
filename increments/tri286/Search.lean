import Mathlib.Data.List.Basic

/-! A finite search for an exact cover of a nonpositive column for the value two.
The checks are deliberately permissive. Each lower color may be absent on this
part of its ray, and exhausting the search for a distance counts as survival.
The index t starts with the first zero or one on the tested column. -/
namespace Tri286.Search

structure History where
  cols : List ℕ
  rows : List ℕ
  ends : List ℕ

def empty : History := ⟨[],[],[]⟩

def put (s : History) (t d : ℕ) : History :=
  ⟨d::s.cols,(t+d)::s.rows,(t+2*d)::s.ends⟩

def free (s : History) (t : ℕ) (lo : List ℕ) (d : ℕ) : Bool :=
  !(s.cols.contains d || s.rows.contains (t+d) || s.ends.contains (t+2*d) || lo.contains d)

def scan (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, d => d
  | f+1, d => if ok d then d else scan ok f (d+1)

def chooseAt (s : History) (t : ℕ) (lo : List ℕ) (f : ℕ → Bool) : Bool :=
  let d := scan (free s t lo) 24 0
  if d == 24 then true else f d

def lower (s : History) (t : ℕ) (lo : List ℕ) (f : History → List ℕ → Bool) : Bool :=
  f s lo || chooseAt s t lo (fun d => f (put s t d) (d::lo))

def demand (s : History) (t : ℕ) (lo : List ℕ) : ℕ :=
  (s.rows.contains t).toNat + (s.ends.contains t).toNat + (lo.contains 0).toNat

def high (s : History) (t : ℕ) (lo : List ℕ) (f : History → Bool) : Bool :=
  if t == 0 && !(lo.contains 0) then false else
  let a := demand s t lo
  if a == 0 then f s else
  if a == 1 then
    chooseAt s t lo fun d =>
      if d == 0 || s.ends.contains (t+d) || s.rows.contains (t+2*d)
      then false else f (put s t d)
  else false

def survives : ℕ → ℕ → History → History → History → Bool
  | 0, _, _, _, _ => true
  | n+1, t, a, b, c =>
    lower a t [] fun a' lo =>
    lower b t lo fun b' lo' =>
    high c t lo' fun c' => survives n (t+1) a' b' c'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem no_survivor : survives 14 0 empty empty empty = false := by
  decide +kernel

end Tri286.Search
