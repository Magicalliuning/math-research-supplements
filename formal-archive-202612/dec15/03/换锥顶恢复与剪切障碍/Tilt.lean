import Init

/- Integer check of two eleven-label convex bipyramids.  All coordinates
are multiplied by D.  k = 0 or 1 applies the shear x ↦ x + k*z/2. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
namespace Tilt
abbrev P := Int × Int × Int
def d : Int := 13776
def D : Int := 20*d
def a : Int := 301680
def base (x y : Int) : P := (D*x, D*y - d*(100+x), 0)
def v (k : Int) : Nat → P
| 0 => base (-100) 0
| 1 => base (-64) 46
| 2 => base (-16) 52
| 3 => base 10 44
| 4 => base 92 16
| 5 => base 92 (-16)
| 6 => base 10 (-44)
| 7 => base (-16) (-52)
| 8 => base (-64) (-46)
| 9 => (20*a + 3*k*D, 300*d-a, 6*D)
| _ => (20*a - 3*k*D, 300*d-a, -6*D)
def dot (p q : P) := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def allI := List.range 11
def parents (k : Int) (i : Nat) :=
  allI.filter (fun j => decide (j ≠ i ∧ dot (v k j) (v k i) ≥ dot (v k i) (v k i)))
def cols (k : Int) := allI.map (parents k)
def diff (p q : P) : P := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def cross (p q : P) := p.1*q.2.1-p.2.1*q.1
def val (p q r : Nat) :=
  cross (diff (v 0 q) (v 0 p)) (diff (v 0 r) (v 0 p))
def below (j : Nat) (p : P) :=
  decide (cross (diff (v 0 ((j+1)%9)) (v 0 j)) (diff p (v 0 j)) < 0)
def inside (j : Nat) :=
  below j (20*a,300*d-a,0) &&
    (List.range 9).all (fun i => decide (i=j ∨ i=(j+1)%9) || below j (v 0 i))
theorem shell :
    (List.range 9).all inside = true ∧
    36*(0+46)+48*(46+52)+26*(52+44)+82*(44+16) = d ∧
    36*((-228 : Int)*46)+48*((-144)*46+(-96)*52)+26*((-22)*52+4*44)
       +82*(112*44+194*16) = -a := by
  decide +kernel

def high (k : Int) := allI.filter (fun i => decide ((v k i).1 > 2*D))
def far (k : Int) := allI.all (fun i => decide (i = 0 ∨ dot (v k i) (v k i) < 10000*D^2))
def noTie (k : Int) := allI.all (fun i => allI.all (fun j =>
  decide (i = j ∨ dot (v k j) (v k i) ≠ dot (v k i) (v k i))))
theorem arrowCheck :
    cols 0 = [[],[0],[1],[2],[],[],[7],[8],[0],[3,4,5],[3,4,5]] ∧
    cols 1 = [[],[0],[1],[2],[],[],[7],[8],[0],[4,5],[3,4,5,9]] ∧
    high 0 = [3,4,5,6,9,10] ∧ high 1 = high 0 ∧
    far 0 = true ∧ far 1 = true ∧ noTie 0 = true ∧ noTie 1 = true := by
  decide +kernel

-- Use unsimplified determinants, with no rounded division.
def rawSlices (i : Nat) :=
  (List.range 9).map (fun j => -(val i j ((j+1)%9)))
theorem coneCheck :
    rawSlices 0 = ([0,1992,2024,6688,6144,6688,2024,1992,0] : List Int).map (· * D^2) ∧
    rawSlices 1 = ([0,0,540,1908,4992,9452,2932,4416,3312] : List Int).map (· * D^2) ∧
    1992+2024+6688+6144+6688+2024+1992 = 2*d ∧
    540+1908+4992+9452+2932+4416+3312 = 2*d ∧
    2*(2024+6688) < 2*d ∧ 100*(2024+6688) > 31*(2*d) := by
  decide +kernel

#print axioms shell
#print axioms arrowCheck
#print axioms coneCheck
end Tilt
