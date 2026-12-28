import ShortCycles

namespace TuzaCycles

/-- Integer slack in the charge for the repeated hinges. -/
private theorem margin (z d m : ℤ) (hz : 1 ≤ z) (hd : 0 ≤ d) (hm : z+d=4*m) :
    188 ≤ 83*z+35*d := by
  have : 1 ≤ m := by omega
  omega

/-- All inequalities here pertain to the original configuration. The
separate F inequality averages reorientations and has invariant parameters. -/
theorem no_six_face (t k a p w e h y L b j u l c i X Y : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (single : L ≤ y)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (D : l ≤ u+w+2*e+c)
    (C : 32*t+32*h+36*y+8*i < 48*k+48*a+48*p+4*L+3*b+9*j+24*u)
    (T : 8*j ≤ 4*i+4*l+5*c+2*X+Y)
    (F : 2*(t+p+3*e)+3*X+Y ≤ 2*(3*k+u+l+3*c))
    (nonneg : 0 ≤ i) (hinges : j ≤ b) :
    751*t+456*e+43*i+6*X+Y+16 ≤ 2000*k := by
  let z := 48*k+48*a+48*p+4*L+3*b+9*j+24*u - (32*t+32*h+36*y+8*i)
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hd : z + (b-j) = 4*(12*k+12*a+12*p+L+b+2*j+6*u-(8*t+8*h+9*y+2*i)) := by
    dsimp [z]
    omega
  have he := margin z (b-j) _ hz (by omega) hd
  have sum : 9012*t+5472*e+520*i+35*(b-j)+83*z+72*X+12*Y ≤ 24000*k := by
    dsimp [z]
    linear_combination 2940*R + 284*P + 708*M + 48*single + 2328*G +
      240*part + 240*D + 36*T + 48*F
  omega

theorem with_six_face (t k a p w e h y L b j u l c i X Y : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (C' : 8*t+8*h+9*y+2*i < 12*k+12*a+12*p+L+b+2*j+6*u)
    (T : 8*j ≤ 4*i+4*l+5*c+2*X+Y)
    (F : 2*(t+p+3*e)+3*X+Y ≤ 2*(3*k+u+l+3*c))
    (S : t+a+l ≤ 3*k+2*e+c) :
    305*t+180*e+18*i+4*w+4*X+Y+11 ≤ 812*k := by
  have hc : 8*t+8*h+9*y+2*i+1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u := by omega
  linear_combination 99*R + 11*P + 25*M + 70*G + 4*part + 11*hc + T + 2*F + 8*S

theorem improvement :
    828*305 = 812*311+8 ∧ 1036*751 = 2000*389+36 ∧
    812*751 < 2000*305 := by decide

/-- A near-filled point of the aggregate relaxation only. The scalar 1 is
the deficit. It does not assert the existence of any graph. -/
theorem near_filled (N : ℤ) (pos : 1 ≤ N) :
    let k := 305*N
    let t := 812*N-4
    let a := 52*N
    let p := 253*N-1
    let u := 51*N
    let c := 12*N
    let l := 63*N+2
    let j := 39*N
    let b := 39*N
    let L := 103*N
    let y := 150*N
    t+p+3 ≤ 3*k+y ∧ t+L+b+3 ≤ 3*k+j ∧ t+2*a+p+j+c ≤ 4*k+6 ∧
    t+a+u ≤ 3*k ∧ a+p+1=k ∧ 8*t+9*y < 12*k+12*a+12*p+L+b+2*j+6*u ∧
    8*j ≤ 4*l+5*c ∧ t+p+3 ≤ 3*k+u+l+3*c ∧ t+a+l ≤ 3*k+2+c ∧
    l = u+2+c ∧ l ≤ a+2+c ∧ u ≤ a ∧ b ≤ L ∧ L ≤ y ∧ 2*y-L ≤ p ∧
    305*t+180+11 ≤ 812*k := by
  dsimp
  constructor <;> repeat' first | constructor | omega

#print axioms distance_two
#print axioms cut_independent
#print axioms cut_avoids_zero
#print axioms cut_count
#print axioms outside_lock
#print axioms no_inside_pair
#print axioms rotation_count
#print axioms long_budget
#print axioms slots
#print axioms purchase
#print axioms no_six_face
#print axioms with_six_face
#print axioms improvement
#print axioms near_filled
end TuzaCycles

namespace TuzaCycles
/-- In one incidence component n counts leaves plus full roots, d is its deficit,
and L its leaf count. At deficit zero all L leaves are legal one-blue
triangles for a new maximum packing, in addition to the outer pages
from all other components. -/
theorem component_cost (n d a w c L : ℤ) (an : 0 ≤ a)
    (wn : 0 ≤ w) (cnt : L = a-w+2*d+c) (budget : L+c ≤ n)
    (swap : d=0 → L ≤ a) :
    2*c+2*d ≤ 2*w+(if d=0 then 0 else n) := by
  split <;> omega

theorem incident_bound (t k a p w e h y L b j u l c i X Y M0 : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (C' : 8*t+8*h+9*y+2*i < 12*k+12*a+12*p+L+b+2*j+6*u)
    (T : 8*j ≤ 4*i+4*l+5*c+2*X+Y)
    (F : 2*(t+p+3*e)+3*X+Y ≤ 2*(3*k+u+l+3*c))
    (S : t+a+l ≤ 3*k+2*e+c)
    (localDef : 2*c+2*e ≤ 2*w+M0) :
    807*t+504*e+46*i+12*X+3*Y+29 ≤ 2148*k+6*M0 := by
  have hc : 8*t+8*h+9*y+2*i+1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u := by omega
  linear_combination 261*R + 29*P + 63*M + 186*G + 12*part + 29*hc +
    3*T + 6*F + 24*S + 6*localDef

theorem small_deficit_regions (t k e i X Y M0 : ℤ)
    (bound : 807*t+504*e+46*i+12*X+3*Y+29 ≤ 2148*k+6*M0)
    (small : M0 ≤ 84*e) (hi : 0 ≤ i) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    269*t+10 ≤ 716*k := by omega

#print axioms component_cost
#print axioms incident_bound
#print axioms small_deficit_regions
end TuzaCycles
#print axioms TuzaCycles.orient_after_cut
#print axioms TuzaCycles.all_rotations

namespace TuzaCycles
theorem nine_slots (j i l c s x y z : ℤ)
    (free : 2*j+c ≤ i+l+s)
    (packing : 5*(s-5*x-7*y-9*z) ≤ 11*(c-2*x-3*y-4*z)) :
    10*j ≤ 5*i+5*l+6*c+3*x+2*y+z := by
  linear_combination 5*free + packing

theorem nine_bound (t k a p w e h y L b j u l c i X Y Z : ℤ)
    (R : t+p+3*e ≤ 3*k+h+y)
    (P : t+L+h+b+3*e ≤ 3*k+j)
    (M : t+2*a+p+j+c ≤ 4*k+6*e)
    (G : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (D : l ≤ u+w+2*e+c)
    (C' : 8*t+8*h+9*y+2*i < 12*k+12*a+12*p+L+b+2*j+6*u)
    (T : 10*j ≤ 5*i+5*l+6*c+3*X+2*Y+Z)
    (F : 2*(t+p+3*e)+3*X+Y ≤ 2*(3*k+u+l+3*c))
    (S : t+a+l ≤ 3*k+2*e+c)
    (ip : 0 ≤ i) (xp : 0 ≤ X) (yp : 0 ≤ Y) :
    379*t+224*e+14 ≤ 1009*k+Z := by
  have hc : 8*t+8*h+9*y+2*i+1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u := by omega
  have hs : 2274*t+1344*e+134*i+27*X+3*Y+82 ≤ 6054*k+6*Z := by
    linear_combination 738*R + 82*P + 186*M + 552*G + 30*part + 30*D +
      82*hc + 6*T + 15*F + 30*S
  omega

theorem nine_necessary (t k e Z : ℤ) (h : 379*t+224*e+14 ≤ 1009*k+Z) :
    3*k+305*(224*e+14) ≤ 305*Z+379*(812*k-305*t) := by
  linear_combination 305*h
#print axioms nine_slots
#print axioms nine_bound
#print axioms nine_necessary
end TuzaCycles

namespace TuzaCycles

theorem deficit_necessary (t k e i X Y B : ℤ)
    (h : 807*t+504*e+46*i+12*X+3*Y+29 ≤ 2148*k+6*B) :
    144*k + 305*(504*e+46*i+12*X+3*Y+29) ≤ 1830*B+807*(812*k-305*t) := by
  linear_combination 305*h

theorem long_after_nine (n : ℕ) (h : 11 ≤ n ∨ n%2 = 0) :
    5*n ≤ 11*(n/2) := by omega

theorem extra_witness_rows (N : ℤ) (pos : 1 ≤ N) :
    let k := 305*N
    let t := 812*N-4
    let c := 12*N
    let l := 63*N+2
    let j := 39*N
    let B := 24*N+2
    let Z := 3*N
    let s := 9*Z
    0 < Z ∧ 2*c+2 ≤ B ∧ 10*j ≤ 5*l+6*c+Z ∧ 2*j+c ≤ l+s ∧
    5*(s-9*Z) ≤ 11*(c-4*Z) ∧
    379*t+224+14 ≤ 1009*k+Z ∧ 807*t+504+29 ≤ 2148*k+6*B := by
  dsimp
  constructor <;> repeat' first | constructor | omega

#print axioms deficit_necessary
#print axioms long_after_nine
#print axioms extra_witness_rows
end TuzaCycles

namespace TuzaCycles
theorem bounded_nine_incidence (t k e w Z : ℤ)
    (univ : 305*t+180*e+4*w+11 ≤ 812*k)
    (nine : 379*t+224*e+14 ≤ 1009*k+Z)
    (localCap : 4*Z ≤ w+941*e) :
    2123*t+79 ≤ 5652*k := by
  have hs : 6369*t+235 ≤ 16956*k := by
    linear_combination univ + 16*nine + 4*localCap
  omega
#print axioms bounded_nine_incidence
end TuzaCycles
