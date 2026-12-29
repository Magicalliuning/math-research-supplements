import PackedSound

/-!
An information-loss test for a deterministic simplification of a local
history method. The two histories encode side and left endpoint bits.
Related method on a different board: B. S. Ho, arXiv:2609.31336v2,
Section 4. That method branches on further input. The result below
concerns only the displayed records with a single symbol in the queue.
-/
namespace Tri286.Packed
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1.Diag

structure Log where
  leftX : ℕ
  leftY : ℕ
  rightY : ℕ
  rightD : ℕ
  rightMid : ℕ
  count : ℕ

def mark (p : Log) (m i r : ℕ) : Log :=
  if i ≤ r then
    {p with
      leftX := p.leftX ||| 2^i
      leftY := p.leftY ||| 2^(2*r-i)
      count := p.count + if i < m then 1 else 0}
  else
    {p with
      rightY := p.rightY ||| 2^(2*r-i)
      rightD := p.rightD ||| 2^(i-r)
      rightMid := p.rightMid ||| 2^(2*r)}

def record (m : ℕ) : ℕ → Log → List ℕ → Log
  | _, p, [] => p
  | i, p, t::ts => record m (i+1) (mark p m i t) ts

def history (p : Log) (i : ℕ) : ℕ × ℕ :=
  ((p.leftX >>> (i-30)) % 2^30,(p.leftY >>> (i-30)) % 2^30)

/-- A positive d is the first unused positive distance. The label m
is the least unused y. Both scalar window parameters here equal one. -/
def test (L : List ℕ) (n m d : ℕ) : Bool :=
  let p := record m 0 ⟨0,0,0,0,0,0⟩ (L.take n)
  decide (30 ≤ m ∧ m+30 ≤ n ∧ 0 < d ∧
    n=m+2*d+1 ∧ n=m+2*p.count+1 ∧
    (p.leftY ||| p.rightY) % 2^(m+1) = 2^m-1 ∧
    p.rightD % 2^(d+1) = 2^d-2)

def observe (L : List ℕ) (n m d : ℕ) :=
  let p := record m 0 ⟨0,0,0,0,0,0⟩ (L.take n)
  (n%2,m%2,history p m,history p n,p.leftX.testBit m,p.leftY.testBit m,
    p.rightY >>> m,p.rightD >>> d,p.rightMid >>> (n+m))

def nextBit (L : List ℕ) (n m : ℕ) :=
  (record m 0 ⟨0,0,0,0,0,0⟩ (L.take n)).leftY.testBit (m+1)

def collision (L : List ℕ) : Prop :=
  test L 960 397 281 = true ∧ test L 1100 455 322 = true ∧
  observe L 960 397 281 = observe L 1100 455 322 ∧
  nextBit L 960 397 = false ∧ nextBit L 1100 455 = true ∧
  L[960]?=some 679 ∧ L[1100]?=some 1879

set_option synthInstance.maxSize 2048 in
instance (L : List ℕ) : Decidable (collision L) := by unfold collision; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem example_checked : collision rows := by decide +kernel

theorem actual_collision (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) :
    collision ((List.range 1101).map r) ∧ r 960 < 960 ∧ 1100 < r 1100 := by
  have h : collision ((List.range 1101).map r) := table_eq hr ▸ example_checked
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := h
  simp at h₁ h₂
  omega

end Tri286.Packed
