import Mathlib.Data.Nat.Sqrt
namespace Tip
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
def S : Nat := 100000
def up (n d : Nat) := (n+d-1)/d
def sq (n : Nat) := Nat.sqrt n+1
def cmp (u D : Nat) (q : Int) : Bool :=
  let t : Int := 16*(u:Int)^5-20*(u:Int)^3*S^2+5*(u:Int)*S^4
  if q < 0 then t ≥ 0 || t.natAbs^2*D ≤ q.natAbs^2*S^8
  else t ≥ 0 && q.natAbs^2*S^8 ≤ t.natAbs^2*D
def invert (D : Nat) (q : Int) (l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let m := (l+u)/2
    if cmp m D q then invert D q l m n else invert D q m u n
def cap (l h m n : Nat) :=
  let D := m*m+n*n
  let q : Int := (n:Int)*(sq (S^2-l^2))-(m:Int)*l
  let u := invert D q 80902 S 15
  up (h*u^5*sq (D*S^2)) ((max n 1)*S^6)
def V : List Nat := [4,8,12,16,21,28,38,55,90,150,250]
def c4 (l : Nat) := up (3*S-l+4*sq ((S-l)*S/2)) 8
def c5 (l : Nat) := cap l S 1 0
def cmp6 (u m : Nat) : Bool :=
  let t : Int := 32*(u:Int)^6-48*(u:Int)^4*S^2+18*(u:Int)^2*S^4-S^6
  t ≥ 0 || t.natAbs^2*(m*m+100) ≤ m^2*S^12
def inv6 (m l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let x := (l+u)/2
    if cmp6 x m then inv6 m l x n else inv6 m x u n
def ca6 (m : Nat) :=
  up ((inv6 m 86603 S 15)^6 * sq ((m*m+100)*S^2)) (10*S^6)
def v4 : List Nat := [72865,75974,83674,93778,108159,129926,162569,219722,339483,546487,892502]
def v5 : List Nat := [77975,83274,93487,106273,124155,150970,190940,260727,406681,658747,1080004]
theorem supports : V.map (fun m => cap S S m 10) = v4 ∧ V.map ca6 = v5 := by decide +kernel
def W (x Q : Nat) := 6*x^2*Q^2+8*x^3*Q+3*x^4
def E (x Q : Nat) := 4*x^3*Q+3*x^4
def width (D N : Nat) (L : List (Nat × Nat)) :=
  L.foldl (fun curr dv => min curr (dv.1*D-(dv.1+dv.2)*N)) (D*S)
def line (q : Nat) (h : List Nat) :=
  (h.zip V).map (fun dm => (max dm.1 (up (dm.2*q) 10), dm.2*(S/10)))
def gain (D N w p : Nat) (R L : List (Nat × Nat)) :=
  if D = 0 then 0 else
    (w*(p*D-width D N R)^2)/(p*D+width D N L)^2
def proveTest (B q t p : Nat) (cs : List Nat) : Bool := Id.run do
  if 3*q < t || p = 0 then return false
  let R := line q cs
  -- A nonpositive lateral coordinate does not remove the v*x term at the tip.
  let L := line (max B q) v4
  if !(L.all (fun dv => decide (dv.2*B ≤ dv.1*S))) then return false
  let b := max B q
  let bins := 6
  let Q := 3*bins*S
  let tail := (b-q)*(3*q+b)*(S+q)^2*(3*bins)^4
  let mut saved := gain (S+q) q tail p R L
  for i in [0:bins] do
    let x := bins*t+i*(3*q-t)
    let X := x+3*q-t
    let D := W X Q-W x Q
    let J := E X Q-E x Q
    saved := saved+gain D J D p R L
  return decide (W (3*bins*q) Q + tail < Q^4+saved)
def tip (a b : Nat) (D : List Nat) : List Nat :=
  let h := (D.zip V).foldl (fun c u => min c (10*u.1-u.2*a)) (10*S)
  ((D.zip V).zip v4).map (fun (u,l) => max l (min u.1 (up (h+u.2*b) 10)))
-- Mode 4: first point on four-step path. Mode 5: first point on five-step path.
-- Mode 6: second point if the first was almost on axis.
def wide (h q B : Nat) (l m big : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    let p := S*m*(Nat.sqrt (S^2-h^2))/(S^2-l*m)
    if proveTest (min B (up (big*c5 l) S)) q (up (h*big) S) p v5 then true else
      let mid := (m+big)/2
      wide h q B l m mid k && wide h q B l mid big k
def check (mode a b q l h : Nat) : Bool := Id.run do
  let F := if mode = 5 then c5 l else c4 l
  let lower := if mode = 4 then q else a
  let m := lower*S/F
  let big := if mode = 6 then min ((S+h+1)/2) (up (9801*h+1400*(sq (S^2-l^2))) 10000) else h
  if big*F < lower*S then return true
  let T := up (h*big) S
  let p := S*m*(Nat.sqrt (S^2-h^2))/(S^2-l*m)
  let Y := if mode = 4 && h ≤ 80900 then up (h * c4 h) S
           else if mode = 5 && h ≤ 86600 then up (h * c5 h) S else up (big*F) S
  if Y < lower then return true
  if mode = 4 then return proveTest b (min 34660 Y) T p (if a ≤ 34660 then v5 else tip a b v5)
  let B := min b Y
  if proveTest B q T p v5 then return true
  if mode = 6 then return proveTest B q T p ((v4.zip V).map (fun (d,v) => max d (cap 99000 S v 10)))
  if l ≥ 90000 then return wide h q B l m big 5
  let D := (v5.zip V).map (fun (d,v) => min d (cap l big v 10))
  return proveTest B q T p (tip a B D)

def first (mode a b l h : Nat) : Bool :=
  l ≥ 90000 && mode = 5 || h-l > 4*(b-a)
def tree (mode a b q l h : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    if check mode a b q l h then true else
    let m := (l+h)/2
    let z := (a+b)/2
    if first mode a b l h then tree mode a b q l m k && tree mode a b q m h k
    else tree mode a z q l h k && tree mode z b q l h k

theorem tipSlope : (892502:Nat) < 25*42188 ∧
    (line 42188 v4).all (fun dv => decide (dv.2*42188 ≤ dv.1*S)) = true := by decide +kernel
#print axioms tipSlope
theorem fourTop : tree 4 33333 34660 33333 33000 100000 10 = true := by decide +kernel
theorem fourSmall : tree 4 33333 39550 33900 33000 100000 19 = true := by decide +kernel
theorem fourLarge : tree 4 39550 42188 34475 33000 100000 19 = true := by decide +kernel
theorem second : tree 6 33333 39550 33900 0 96000 14 = true := by decide +kernel
theorem fiveLarge : tree 5 39550 42188 34475 33000 99000 16 = true := by decide +kernel
theorem fiveSmall : tree 5 33333 39550 33900 33000 90000 16 = true := by decide +kernel
theorem fiveWide : tree 5 33333 39550 33900 90000 99000 10 = true := by decide +kernel
#print axioms supports
#print axioms fourTop
#print axioms fourSmall
#print axioms fourLarge
#print axioms second
#print axioms fiveLarge
#print axioms fiveSmall
#print axioms fiveWide

theorem constants :
    c4 96000 < 33333 ∧ c5 99000 < 39550 ∧
    4*80900 < S+(223606:Nat) ∧ (223606:Nat)^2 < 5*S^2 ∧
    5*S^2 < (4*80902-S)^2 ∧ 4*86600^2 < 3*S^2 ∧ 3*S^2 < 4*86603^2 ∧
    11*S+5*223607 < 64*34660 ∧ 5*S^2 < (223607:Nat)^2 ∧
    27*S < 64*42188 ∧ (99000:Nat)^2 * (S^2-99000^2) < 14000^2*S^2 ∧
    (96000:Nat)*S < 2*99000^2-S^2 := by decide +kernel

theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x y : α)
    (mode q n : Nat) {a b l h : Nat} (ok : tree mode a b q l h n = true)
    (ha : f a ≤ x) (hb : x ≤ f b) (hl : f l ≤ y) (hh : y ≤ f h) :
    ∃ A B L H, f A ≤ x ∧ x ≤ f B ∧ f L ≤ y ∧ y ≤ f H ∧ check mode A B q L H = true := by
  induction n generalizing a b l h with
  | zero => simp [tree] at ok
  | succ n ih =>
    by_cases h0 : check mode a b q l h = true
    · exact ⟨a,b,l,h,ha,hb,hl,hh,h0⟩
    by_cases hf : first mode a b l h = true
    · simp [tree,h0,hf] at ok
      rcases le_total y (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 ha hb hl h1
      · exact ih ok.2 ha hb h1 hh
    · simp [tree,h0,hf] at ok
      rcases le_total x (f ((a+b)/2)) with h1|h1
      · exact ih ok.1 ha h1 hl hh
      · exact ih ok.2 h1 hb hl hh

def goodWide (h q B l m big : Nat) :=
  let p := S*m*(Nat.sqrt (S^2-h^2))/(S^2-l*m)
  proveTest (min B (up (big*c5 l) S)) q (up (h*big) S) p v5

theorem coverWide {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
    (h q B l n : Nat) {a b : Nat} (ok : wide h q B l a b n = true)
    (ha : f a ≤ x) (hb : x ≤ f b) :
    ∃ A H, f A ≤ x ∧ x ≤ f H ∧ goodWide h q B l A H = true := by
  induction n generalizing a b with
  | zero => simp [wide] at ok
  | succ n ih =>
    by_cases h0 : goodWide h q B l a b = true
    · exact ⟨a,b,ha,hb,h0⟩
    unfold goodWide at h0
    simp [wide,h0] at ok
    rcases le_total x (f ((a+b)/2)) with h1|h1
    · exact ih ok.1 ha h1
    · exact ih ok.2 h1 hb

#print axioms constants
#print axioms cover
#print axioms coverWide
end Tip

