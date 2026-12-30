import Calc
namespace Block

def allowed (lo hi i m : ℕ) : Bool :=
  if m=0 then decide (i+1<hi) else if m=1 then decide (lo ≤ i+1 ∧ i+1 ≤ hi)
  else decide (lo ≤ i)

def source (i m : ℕ) := 2*i + if m=2 then 1 else 0
def dest (i m : ℕ) := 2*(i+1) + if m=0 then 0 else 1

def oneCheck (k : ℕ) (z : ℤ) (lo hi : ℕ) (V : ℕ → List ℤ) (G : ℕ → Gram) (e : ℕ) : Bool :=
  let i := e/3
  let m := e%3
  if allowed lo hi i m then
    check (residual k i z (decide (m=1)) (V (source i m)) (V (dest i m)) (G e))
  else true

def printed (k : ℕ) (z : ℤ) (lo hi : ℕ) (q : ℤ) (V : ℕ → List ℤ) (G : ℕ → Gram) : Bool :=
  decide (q < -7000000000000000) && decide (V 0 = [q]) && decide (V 29 = []) &&
    (List.range 42).all (oneCheck k z lo hi V G)

def HasBook (k : ℕ) (z : ℤ) (lo hi : ℕ) : Prop :=
  ∃ (q : ℤ) (V : ℕ → List ℤ) (G : ℕ → Gram), printed k z lo hi q V G = true

noncomputable section

end
end Block
