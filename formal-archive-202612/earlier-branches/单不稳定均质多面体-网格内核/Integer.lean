import Remainder
/-! Exact integer transition checks. Vectors are little-endian signed 32-bit
offset digits. A common slack and a common multiplier cover the whole box. -/
namespace Mesh

structure Edge where
  p : ℤ
  q : ℤ
  r : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ

structure Dual where
  fan : Bool
  m : ℕ

structure Line where
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ

def sqR (R : ℕ) : ℤ := R * (R:ℤ)
def node (R i : ℕ) : ℤ := sqR R - ((R:ℤ)-i)^2
def delta (R i : ℕ) : ℤ := (2*((R:ℤ)-i)+1)^2
def ceilQ (x y : ℤ) := -((-x) / y)
def scale : ℤ := 8192

def line (s t d : ℤ) (e : Edge) (fan : Bool) : Line :=
  ⟨ceilQ (e.p*t) s,
   ceilQ (4*(e.q*t*t+e.r*t*s)+max 0 (-e.q)*d) (4*s*s),
   if fan then e.j+ceilQ (e.i*t) s else e.g,
   ceilQ ((if fan then e.k else e.h)*t) s⟩

def charge (s t d : ℤ) (l : Line) : ℤ :=
  ceilQ (4*(l.a*t+l.b*s)*t+max 0 (-l.a)*d) (4*s*s)
def slip (s t : ℤ) (l : Line) : ℤ := l.u*t+l.v*s

def digit (V i : ℕ) : ℤ := ((V / (2^(32*i)) % 4294967296 : ℕ):ℤ) - 2147483648

def check (s t d old target : ℤ) (l : Line) (m : ℕ) : Bool :=
  decide ((m:ℤ)*slip s t l ≤ (target-old-charge s t d l)*scale*s)

def row (R V : ℕ) (target : ℤ) (l : Line) (m : ℕ) : Bool :=
  (List.range (R+1)).all fun i =>
    check (sqR R) (node R i) (delta R i) (digit V i) target l m

/-- Eight rows in order a,b,child radius. -/
def box (R j : ℕ) (d : Dual) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    let i := j+c.toNat
    row R (V a) (T b c) (line (sqR R) (node R i) (delta R i) (E a b) d.fan) d.m

theorem box_all {R j : ℕ} {d : Dual} {V : Bool → ℕ} {T : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} (pass : box R j d V T E = true) (a b c : Bool)
    {i : ℕ} (hi : i ≤ R) :
    let l := line (sqR R) (node R (j+c.toNat)) (delta R (j+c.toNat)) (E a b) d.fan
    check (sqR R) (node R i) (delta R i) (digit (V a) i) (T b c) l d.m = true := by
  simp only [box,row,List.all_eq_true] at pass
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  exact pass a (mem a) b (mem b) c (mem c) i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem ceilQ_bound (x : ℤ) {y : ℤ} (hy : 0 < y) : x ≤ ceilQ x y * y := by
  have z := Int.ediv_mul_le (-x) (ne_of_gt hy)
  unfold ceilQ
  linarith

end Mesh
