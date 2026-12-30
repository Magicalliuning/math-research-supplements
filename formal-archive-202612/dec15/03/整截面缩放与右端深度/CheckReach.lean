import Mathlib.Data.Nat.Sqrt
namespace CheckReach
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
def S : Nat := 1000000
def up (n d : Nat) := (n+d-1)/d
def line : Nat → Nat × Nat
  | 1 => (466300,70000)
  | 2 => (599700,150000)
  | 3 => (677300,220000)
  | 4 => (732000,300000)
  | 5 => (779400,390000)
  | 6 => (828400,500000)
  | 7 => (860800,500000)
  | 8 => (886700,500000)
  | 9 => (907800,500000)
  | 10 => (925400,500000)
  | _ => (940200,500000)
def cosine : Nat → Nat
  | 1 => 681972
  | 2 => 840154
  | 3 => 901819
  | 4 => 931438
  | 5 => 948041
  | 6 => 958062
  | 7 => 967838
  | 8 => 974559
  | 9 => 979376
  | 10 => 982946
  | _ => 985663
def cheb (t : Int) : Nat → Int
  | 0 => 1
  | 1 => t
  | n+2 => 2*t*cheb t (n+1) - (S:Int)^2*cheb t n
def row (k : Nat) : Bool := Id.run do
  let (c,v) := line k
  let n := k+1
  let l := cosine k-2
  let u := cosine k+2
  let dl := cheb l n
  let du := cheb u n
  let w := S^2+v^2
  let b := v^2*S^(2*n)
  let (c',v') := if k=1 then (0,0) else line (k-1)
  return decide (
    (S-l)*n^2 ≤ 4*S ∧ l < u ∧ u < S ∧
    dl < 0 ∧ du < 0 ∧ du.natAbs^2*w < b ∧ b < dl.natAbs^2*w ∧
    (12-k)^2*v^2*(S^2-l^2) ≤ S^2*l^2 ∧
    w*u^(2*n) < c^2*S^(2*n) ∧
    v' ≤ v ∧ 347*v+1000*c' ≤ 347*v'+1000*c ∧ 347*v < 1000*c)
theorem angles : ((List.range 11).all (fun i => row (i+1))) = true := by
  decide +kernel
#print axioms angles
def maxB (l u a : Nat) :=
  if l ≤ 809017 && 809016 ≤ u then up (a*346570) S
  else
    let m := if u < 809016 then u else l
    let r := Nat.sqrt ((S-m)*S/2)+1
    up (a*m*(3*S-m+4*r)) (8*S^2)
def baseP (c a : Nat) := S*a*c*Nat.sqrt (S^2-c^2)/(S^3-a*c^2)
def W (z Q : Nat) := 6*z^2*Q^2+8*z^3*Q+3*z^4
def F (z Q : Nat) := 4*z^3*Q+3*z^4
def beta2 (w z Q : Nat) : Nat × Nat :=
  ((w^2*(Q+z))^2, (S*(w*Q+S*z))^2)
def saveBin (Q z Z p w k : Nat) : Nat := Id.run do
  let (c,v) := line k
  let (d,u) := line (12-k)
  let D := W Z Q - W z Q
  let L := F Z Q - F z Q
  let A := (p*D+(c+v)*L)-c*D
  let B := (p+d)*D-(d+u)*L
  let (i,j) := beta2 w z Q
  let (r,s) := beta2 w Z Q
  let M := ((j-i)*(Z*D-(Q+Z)*L)*(Q+z)*s+(s-r)*((Q+z)*L-z*D)*(Q+Z)*j)
  let N := j*s*Q*(Z-z)
  if s*B^2 ≤ r*A^2 || j ≤ i || s ≤ r || B ≤ A then return 0
  return (M*s*A^2)/(N*(s*B^2-r*A^2))
def passes (bins b p w k : Nat) : Bool := Id.run do
  let Q := bins*S
  let mut save := 0
  for i in [0:bins] do
    save := save + saveBin Q (i*b) ((i+1)*b) p w k
  return decide (W (bins*b) Q < Q^4 + save)

def localOK (bins k l u a A : Nat) : Bool :=
  let b := maxB l u A + 200
  let p := min (baseP l a) (baseP u a)
  let w := up (A*u^2) (S^2)
  b*3 < S || passes bins b p w k

-- First component counts successful leaves. The second must hold for both children.
def scan (bins k l u a A : Nat) : Nat → Nat × Bool
  | 0 => (0,false)
  | depth+1 =>
    if localOK bins k l u a A then (1,true)
    else
      let m := (l+u)/2
      let e := (a+A)/2
      let (r,s) := if (u-l)>4*(A-a) then
         (scan bins k l m a A depth, scan bins k m u a A depth)
        else (scan bins k l u a e depth, scan bins k l u e A depth)
      (r.1+s.1,r.2 && s.2)

def check (k : Nat) := scan 5 k 660000 920000 960000 S 16

theorem outside :
    (5:Nat)*25*S^2 < (64*346570-11*S)^2 ∧
    (4*809016-S)^2 < 5*S^2 ∧ 5*S^2 < (4*809017-S)^2 ∧
    3*(maxB 0 660000 S+200)<S ∧ 3*(maxB 920000 S S+200)<S ∧
    3*(maxB 0 S 960000+200)<S := by decide +kernel

theorem all : ((List.range 11).all (fun i => (check (i+1)).2)) = true := by
  decide +kernel

-- Every point in the closed initial rectangle belongs to a passing box.
-- f interprets integer endpoints in the same units as the two coordinates.
theorem covers {α : Type} [LinearOrder α] (f : Nat → α) (x y : α) (bins k depth : Nat)
    {l u a A : Nat} (ok : (scan bins k l u a A depth).2 = true)
    (hx : f l ≤ x ∧ x ≤ f u) (hy : f a ≤ y ∧ y ≤ f A) :
    ∃ l' u' a' A', (f l' ≤ x ∧ x ≤ f u') ∧ (f a' ≤ y ∧ y ≤ f A') ∧
      localOK bins k l' u' a' A' = true := by
  induction depth generalizing l u a A with
  | zero => simp [scan] at ok
  | succ d ih =>
    by_cases hx0 : localOK bins k l u a A = true
    · exact ⟨l,u,a,A,hx,hy,hx0⟩
    by_cases h : (u-l)>4*(A-a)
    · simp [scan,hx0,h] at ok
      rcases le_total x (f ((l+u)/2)) with h1|h1
      · exact ih ok.1 ⟨hx.1,h1⟩ hy
      · exact ih ok.2 ⟨h1,hx.2⟩ hy
    · simp [scan,hx0,h] at ok
      rcases le_total y (f ((a+A)/2)) with h1|h1
      · exact ih ok.1 hx ⟨hy.1,h1⟩
      · exact ih ok.2 hx ⟨h1,hy.2⟩

#print axioms outside
#print axioms all
#print axioms covers
#eval (List.range 11).map (fun i => (check (i+1)).1)
end CheckReach
