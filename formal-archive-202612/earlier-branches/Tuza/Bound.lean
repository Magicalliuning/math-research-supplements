import Transfer
import Mathlib.Tactic.LinearCombination
/-! Integer combination of the cover inequalities in README.md.
    No unconditional statement about the graph invariants is assumed here. -/
namespace TuzaTransfer

-- Four times the weight, where the weight equals eight times the probability.
theorem hinge_charge (n : ℕ) (pos : 1 ≤ n) :
    (if n = 1 then 12 else if n = 2 then 15 else 16) ≤ 3*n+9 := by
  split_ifs <;> omega

theorem aggregate (t k a p w e h y L b j u l c i : ℤ)
    (res : t+p+3*e ≤ 3*k+h+y)
    (page : t+L+h+b+3*e ≤ 3*k+j)
    (mark : t+2*a+p+j+c ≤ 4*k+6*e)
    (sing : L ≤ y)
    (reg : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (leaf : l ≤ u+w+2*e+c)
    (color : 32*t+32*h+36*y+8*i ≤ 48*k+48*a+48*p+4*L+3*b+9*j+24*u)
    (transfer : 4*j ≤ 2*i+2*l+3*c)
    (purchase : t+p+3*e ≤ 3*k+u+l+3*c) :
    4668*t+2808*e+272*i+19*(b-j) ≤ 12432*k := by
  linear_combination 1524*res + 148*page + 372*mark + 24*sing + 1200*reg +
    120*part + 120*leaf + 43*color + 36*transfer + 48*purchase

private theorem bonus (z d v : ℤ) (hz : 1 ≤ z) (hd : 0 ≤ d) (hv : z + d = 4*v) :
    100 ≤ 43*z+19*d := by
  have h : 1 ≤ v := by omega
  omega

-- For k>0 the all-monochromatic coloring witnesses strictness in the color row.
theorem strictBound (t k a p w e h y L b j u l c i : ℤ)
    (res : t+p+3*e ≤ 3*k+h+y)
    (page : t+L+h+b+3*e ≤ 3*k+j)
    (mark : t+2*a+p+j+c ≤ 4*k+6*e)
    (sing : L ≤ y)
    (reg : t+a+u ≤ 3*k)
    (part : a+p+w+e = k)
    (leaf : l ≤ u+w+2*e+c)
    (color : 32*t+32*h+36*y+8*i < 48*k+48*a+48*p+4*L+3*b+9*j+24*u)
    (transfer : 4*j ≤ 2*i+2*l+3*c)
    (purchase : t+p+3*e ≤ 3*k+u+l+3*c)
    (nonneg : 0 ≤ i) (hinges : j ≤ b) :
    389*t+234*e+9 ≤ 1036*k := by
  let z := 48*k+48*a+48*p+4*L+3*b+9*j+24*u - (32*t+32*h+36*y+8*i)
  have hz : 1 ≤ z := by dsimp [z]; omega
  have div : z + (b-j) = 4*(12*k+12*a+12*p+L+b+2*j+6*u-(8*t+8*h+9*y+2*i)) := by
    dsimp [z]
    omega
  have extra := bonus z (b-j) _ hz (by omega) div
  have hsum : 4668*t+2808*e+272*i+19*(b-j)+43*z ≤ 12432*k := by
    dsimp [z]
    linear_combination 1524*res + 148*page + 372*mark + 24*sing + 1200*reg +
      120*part + 120*leaf + 36*transfer + 48*purchase
  omega

theorem strict_improvement :
    1036 * 425 < 1132 * 389 ∧ 1132 * 3 < 8 * 425 := by decide

#print axioms two_fifths
#print axioms rainbow_exchange
#print axioms no_three_cycle
#print axioms slot_bound
#print axioms hinge_charge
#print axioms aggregate
#print axioms strictBound
#print axioms strict_improvement
end TuzaTransfer

namespace TuzaTransfer
/-- A position not touched by Q but touched by W is assigned to one
incident W member. At most w + B positions can be assigned, since members
receiving two positions form an admissible family for Song's B. -/
theorem six_row (t k a u w e l c B n : ℤ)
    (song : t+a+u+B ≤ 3*k) (assignment : n ≤ w+B)
    (count : n = l-u+w-2*e-c) : t+a+l ≤ 3*k+2*e+c := by
  omega

theorem with_six_faces (t k a p e h y L b j u l c i : ℤ)
    (res : t+p+3*e ≤ 3*k+h+y)
    (page : t+L+h+b+3*e ≤ 3*k+j)
    (mark : t+2*a+p+j+c ≤ 4*k+6*e)
    (reg : t+a+u ≤ 3*k)
    (allLeaves : l+k ≤ 2*a+p+3*e+c)
    (color : 8*t+8*h+9*y+2*i < 12*k+12*a+12*p+L+b+2*j+6*u)
    (transfer : 4*j ≤ 2*i+2*l+3*c)
    (purchase : t+p+3*e ≤ 3*k+u+l+3*c)
    (six : t+a+l ≤ 3*k+2*e+c) :
    311*t+156*e+20*i+11 ≤ 828*k := by
  have hc : 8*t+8*h+9*y+2*i+1 ≤ 12*k+12*a+12*p+L+b+2*j+6*u := by omega
  linear_combination 99*res + 11*page + 29*mark + 72*reg + 2*allLeaves +
    11*hc + transfer + 6*purchase + 6*six

theorem comparison_six : 828*389 < 1036*311 ∧ 828*425 < 1132*311 := by decide

theorem relaxation (N : ℤ) (pos : 1 ≤ N) :
    let t := 828*N-1
    let k := 311*N
    let a := 53*N
    let p := 257*N
    let w := N
    let u := 52*N
    let c := 12*N
    let l := 64*N
    let j := 41*N
    let b := 41*N
    let L := 105*N
    let y := 152*N
    t+p ≤ 3*k+y ∧ t+L+b ≤ 3*k+j ∧ t+2*a+p+j+c ≤ 4*k ∧
    t+a+u ≤ 3*k ∧ l+k ≤ 2*a+p+c ∧ 8*t+9*y < 12*k+12*a+12*p+L+b+2*j+6*u ∧
    4*j ≤ 2*l+3*c ∧ t+p ≤ 3*k+u+l+3*c ∧ t+a+l ≤ 3*k+c ∧
    k = a+p+w ∧ l ≤ u+w+c ∧ u ≤ a ∧ L ≤ y ∧ 311*t+11 ≤ 828*k := by
  dsimp
  constructor <;> repeat' first | constructor | omega
#print axioms six_row
#print axioms with_six_faces
#print axioms comparison_six
#print axioms relaxation
end TuzaTransfer
