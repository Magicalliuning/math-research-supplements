import Init
/- Integer diagnostic on C. Mattioni, V14_integer.json, CC BY 4.0.
https://doi.org/10.5281/zenodo.24286668
Root-axis coordinates and partial extension test. Original labels and oriented facets. -/
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace Patch14
abbrev Pt := Int × Int × Int
def v : Nat → Pt
  | 0 => (-4, 1000, -1)
  | 1 => (-477, 638, -3)
  | 2 => (-633, 344, -2)
  | 3 => (-657, 62, -4)
  | 4 => (-577, -182, 5)
  | 5 => (-432, -355, -11)
  | 6 => (-242, -454, 13)
  | 7 => (181, -490, -12)
  | 8 => (359, -426, 12)
  | 9 => (518, -295, -6)
  | 10 => (630, -103, 5)
  | 11 => (670, 128, 3)
  | 12 => (626, 374, 2)
  | _ => (474, 636, 2)
def faces : List (Nat × Nat × Nat) := [
  (0, 5, 1), (0, 1, 6), (0, 7, 5), (0, 6, 13), (0, 9, 7), (0, 13, 9),
  (1, 3, 2), (1, 2, 4), (1, 5, 3), (1, 4, 6), (2, 3, 4), (3, 5, 4),
  (4, 5, 6), (5, 7, 6), (6, 7, 8), (6, 8, 13), (7, 9, 8), (8, 9, 10),
  (8, 10, 11), (8, 11, 12), (8, 12, 13), (9, 11, 10), (9, 12, 11), (9, 13, 12)]
def centered (i : Nat) : Pt :=
  let p := v i
  (361755324*p.1+948565765,361755324*p.2.1-351349436,361755324*p.2.2-24043586)
def dot (p q : Pt) := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def det (p q r : Pt) : Int :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1) + p.2.1*(q.2.2*r.1-q.1*r.2.2)
  + p.2.2*(q.1*r.2.1-q.2.1*r.1)
abbrev Tri := Nat × Nat × Nat
def R := centered 0
def N := dot R R
def H (i : Nat) := N - dot R (centered i)
def U (i : Nat) := R.2.1*(centered i).1-R.1*(centered i).2.1
def Z (i : Nat) := R.2.1*(centered i).2.2-R.2.2*(centered i).2.1
def edges (i j : Nat) : Pt :=
  let p := v i
  let q := v j
  (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def A (j : Nat) (t : Tri) := det (edges t.1 j) (edges t.2.1 j) (edges t.2.2 j)
def B (i j : Nat) : Pt := (H i - H j,U i - U j,Z i - Z j)
def lift (j : Nat) (t : Tri) := det (B t.1 j) (B t.2.1 j) (B t.2.2 j)
def W := (faces.map (A 0)).sum
def factor := R.2.1 * N * 361755324^3
def support (t : Tri) (j : Nat) := decide
  (if j = t.1 ∨ j = t.2.1 ∨ j = t.2.2 then A j t = 0 else 0 < A j t)
def compatible (t : Tri) (j : Nat) := decide (lift j t = factor * A j t)
def mom (f : Nat → Int) :=
  (faces.map (fun t => A 0 t * (f t.1 + f t.2.1 + f t.2.2))).sum
def cost (i : Nat) : Int := if 50 * H i > 51 * N then 1 else 0
def pair := U 1 * Z 13 - Z 1 * U 13
def area (t : Tri) : Int :=
  (U t.2.1-U t.1)*(Z t.2.2-Z t.1) - (Z t.2.1-Z t.1)*(U t.2.2-U t.1)
def pos (t : Tri) := decide (cost t.1 + cost t.2.1 + cost t.2.2 = 3)
def highT := faces.filter pos
def corner (f : Nat → Int) (t : Tri) := f t.1 + f t.2.1 + f t.2.2
def br (i j : Nat) := U i * Z j - U j * Z i
def entry (r : Nat) (t : Tri) : Int :=
  (if r=t.1 then br t.2.1 t.2.2 else 0) +
  (if r=t.2.1 then br t.2.2 t.1 else 0) +
  (if r=t.2.2 then br t.1 t.2.1 else 0)
def sumEntry (r : Nat) (g : Tri → Int) := (faces.map (fun t => entry r t * g t)).sum
def col (r : Nat) : Pt :=
  (sumEntry r (fun _ => 1), sumEntry r (corner U), sumEntry r (corner Z))
def minor (i j k : Nat) := det (col i) (col j) (col k)
def lastRow (i : Nat) := sumEntry i (corner cost)
def big := -(lastRow 2)*minor 3 11 12 + lastRow 3*minor 2 11 12 -
            lastRow 11*minor 2 3 12 + lastRow 12*minor 2 3 11
def dir : Nat → Int
  | 2 => -minor 3 11 12
  | 3 => minor 2 11 12
  | 11 => -minor 2 3 12
  | 12 => minor 2 3 11
  | _ => 0
def edgeD (i j : Nat) : Pt := (dir i-dir j,U i-U j,Z i-Z j)
def coeff (j : Nat) (t : Tri) :=
  det (edgeD t.1 j) (edgeD t.2.1 j) (edgeD t.2.2 j)
abbrev Index := Nat × Tri
def comb := faces.flatMap (fun t => (List.range 14).map (fun j => (j,t)))
def gr (i : Index) := A i.1 i.2
def dv (i : Index) := coeff i.1 i.2
def low : Index := (12, 8,10,11)
def high : Index := (6, 1,2,4)
-- k=0 is the smaller demand, k=1 the larger. Parameter is xx/yy.
def xx (k : Nat) := if k=0 then gr low else if k=1 then -(gr high) else 1000*mom cost-2731*W
def yy (k : Nat) := if k=0 then -(dv low) else if k=1 then dv high else -1000*big
def yH (k i : Nat) := yy k * H i + xx k * factor * dir i
def yA (k : Nat) (j : Nat) (t : Tri) := yy k * A j t + xx k * coeff j t
def rawQ (j k : Nat) :=
  (faces.map (fun t => yA j 0 t * corner (yH k) t)).sum
def qq (j k : Nat) := rawQ j k + rawQ k j
def ell (i : Nat) := -(br i 13 * H 1 + br 1 i * H 13)
def den (j k : Nat) := (-pair) * N * qq j k
def num (j k i : Nat) :=
  let mid := (-pair)*(yy j*yH k i + yy k*yH j i) - 2*yy j*yy k*ell i
  (ell i + N*pair)*qq j k + 4*W*N*mid
def rad (i : Nat) := dot (centered i) (centered i) * N - (N-H i)^2
def ok (j k i : Nat) := decide (
  let n := num j k i
  let d := den j k
  (if cost i = 1 then d < 50*n else 50*n < d) ∧
  (if i=0 then n = -d else n^2*N^2 + (rad i)*d^2 < N^2*d^2))
def list14 := List.range 14
def near (k : Nat) (p : Int) := -- strict enclosure in millionths
  let nume := yy k * mom cost + xx k * big
  let deno := W * yy k
  decide (p * deno < 1000000*nume ∧ 1000000*nume < (p+1) * deno)
def cut (k : Nat) := comb.all (fun i => decide (0 ≤ yA k i.1 i.2))
def axis (j k : Nat) := decide (0 < den j k) && list14.all (ok j k)
def faces2 : List Tri := faces.map fun t =>
  if t = (1,2,4) then (1,2,6) else if t=(1,4,6) then (2,4,6) else t
def ent2 (r : Nat) (g : Tri → Int) := (faces2.map (fun t => entry r t * g t)).sum
def col2 (r : Nat) : Pt := (ent2 r (fun _ => 1), ent2 r (corner U), ent2 r (corner Z))
def minor2 (i j k : Nat) := det (col2 i) (col2 j) (col2 k)
def lastRow2 (i : Nat) := ent2 i (corner cost)
def dir2 : Nat → Int
  | 2 => -minor2 3 11 12
  | 3 => minor2 2 11 12
  | 11 => -minor2 2 3 12
  | 12 => minor2 2 3 11
  | _ => 0
def big2 := ([2,3,11,12].map fun j => dir2 j * lastRow2 j).sum
def edgeD2 (i j : Nat) : Pt := (dir2 i-dir2 j,U i-U j,Z i-Z j)
def coeff2 (j : Nat) (t : Tri) :=
  det (edgeD2 t.1 j) (edgeD2 t.2.1 j) (edgeD2 t.2.2 j)
def g2 (i : Index) := yA 1 i.1 i.2
def c2 (i : Index) := coeff2 i.1 i.2
def comb2 := faces2.flatMap (fun t => list14.map (fun j => (j,t)))
def W2 := yy 1 * W
def O2 := (faces2.map fun t => yA 1 0 t * corner cost t).sum
def tip : Index := (13,8,11,12)
def rx (k : Nat) := if k=0 then (0 : Int) else -(g2 tip)
def ry (k : Nat) := if k=0 then (1 : Int) else c2 tip
def H2 (k i : Nat) := ry k*yH 1 i + rx k*factor*dir2 i
def A2 (k j : Nat) (t : Tri) := ry k*yA 1 j t + rx k*coeff2 j t
def q2 (j k : Nat) := (faces2.map (fun t => A2 j 0 t * corner (H2 k) t)).sum
def r2 (j k : Nat) := q2 j k + q2 k j
def y2 (k : Nat) := ry k * yy 1
def den2 (j k : Nat) := (-pair) * N * r2 j k
def num2 (j k i : Nat) :=
  let mid := (-pair)*(y2 j*H2 k i + y2 k*H2 j i) - 2*y2 j*y2 k*ell i
  (ell i + N*pair)*r2 j k + 4*W*N*mid
def ok2 (j k i : Nat) := decide (
  let n := num2 j k i
  let d := den2 j k
  (if cost i = 1 then d < 50*n else 50*n < d) ∧
  (if i=0 then n = -d else n^2*N^2 + (rad i)*d^2 < N^2*d^2))
def axis2 (j k : Nat) := decide (0 < den2 j k) && list14.all (ok2 j k)
def near2 (k : Nat) (p : Int) :=
  let nume := ry k * O2 + rx k * big2
  let deno := W2 * ry k
  decide (p * deno < 1000000*nume ∧ 1000000*nume < (p+1) * deno)
def strict2 (i : Index) :=
  let t := i.2
  decide (i.1 = t.1 ∨ i.1=t.2.1 ∨ i.1=t.2.2 ∨ 0 < g2 i + A2 1 i.1 t)
def cut2 (k : Nat) := comb2.all (fun i => decide (0 ≤ A2 k i.1 i.2))
def transM (f : Nat → Int) := (faces2.map fun t => yA 1 0 t * corner f t).sum
def rr (i j : Nat) := dot (centered i) (centered j)*N - (N-H i)*(N-H j)
abbrev K := Nat × Nat
def S : List K := [(0,0),(0,1),(1,1)]
def test (i j : Nat) (p q : K) :=
  let n := num2 p.1 p.2
  let m := num2 q.1 q.2
  let d := den2 p.1 p.2
  let e := den2 q.1 q.2
  decide (i = j ∨ ((m j - m i)*n i+(n j - n i)*m i)*N^2 + 2*(rr i j - rr i i)*d*e < 0)
def unstable (i : Nat) := list14.all (fun j => S.all (fun p => S.all (test i j p)))
theorem sample :
    0 < factor ∧ pair < 0 ∧ W=90438831 ∧
    mom H = 4*N*W ∧ mom U = 0 ∧ mom Z = 0 ∧
    (comb.all fun i => support i.2 i.1 && compatible i.2 i.1) = true := by
  decide +kernel
theorem patch :
    list14.filter (fun i => decide (cost i=1)) = [4,5,6,7,8,9,10] ∧
    highT = [(4,5,6),(5,7,6),(6,7,8),(7,9,8),(8,9,10)] ∧
    (highT.all fun t => decide (0 < area t)) = true ∧
    highT.map (fun t => (A 0 t,A 1 t,A 13 t)) =
       [(11104458,6068120,11417441),(21971672,14927727,18248497),
       (21524860,16654024,15757484),(11399122,10863606,6829780),
       (7352629,8337692,3593835)] ∧
    (highT.map (A 0)).sum = 73352741 ∧ mom cost = 246281564 := by
  decide +kernel
-- Always cross-multiply using yy > 0, including at the negative-slope facet.
theorem range :
    minor 3 11 12 < 0 ∧ big < 0 ∧
    0 < yy 0 ∧ 0 < yy 1 ∧ xx 1 < 0 ∧ 0 < xx 0 ∧
    cut 0 = true ∧ cut 1 = true ∧
    yA 0 low.1 low.2 = 0 ∧ yA 1 high.1 high.2 = 0 ∧
    near 0 2712049 = true ∧ near 1 2730282 = true := by
  decide +kernel
theorem recover :
    axis 0 0 = true ∧ axis 0 1 = true ∧ axis 1 1 = true := by
  decide +kernel

-- The invalid completion at demand 2731/1000 passes all three anchor tests.
theorem falseExtension :
    0 < yy 2 ∧ 1000 * (yy 2 * mom cost + xx 2 * big) = 2731 * yy 2 * W ∧
    (comb.filter fun i => decide (yA 2 i.1 i.2 < 0)) =
      [(6,1,2,4),(2,1,4,6)] ∧
    (comb.all fun i => decide (yA 2 i.1 i.2 ≠ 0 ∨ gr i = 0)) = true ∧
    axis 2 2 = true := by
  decide +kernel

-- Start from the common plane at the old upper-demand endpoint.
theorem flip :
    (faces2.map (yA 1 0)).sum = W2 ∧ transM U = 0 ∧ transM Z = 0 ∧
    big2 < 0 ∧ 0 < ry 1 ∧ rx 1 < 0 ∧
    cut2 0 = true ∧ cut2 1 = true ∧ comb2.all strict2 = true ∧
    c2 (4,1,2,6) < 0 ∧ g2 (4,1,2,6) = 0 ∧ A2 1 tip.1 tip.2 = 0 ∧
    near2 0 2729228 = true ∧ near2 1 2746670 = true := by
  decide +kernel

theorem recoverFlip :
    axis2 0 0 = true ∧ axis2 0 1 = true ∧ axis2 1 1 = true := by
  decide +kernel

theorem extra : unstable 4 = true := by
  decide +kernel

#print axioms sample
#print axioms patch
#print axioms range
#print axioms recover
#print axioms falseExtension
#print axioms flip
#print axioms recoverFlip
#print axioms extra
end Patch14
