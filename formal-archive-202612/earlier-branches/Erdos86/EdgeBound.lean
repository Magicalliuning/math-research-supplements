import Mathlib.Tactic

/-! The finite directed-edge correction and the limiting scalar implication. -/
namespace E86Dec12
open Finset

/-- Ordered pairs of distinct axes. The remaining second moment pays for
the removed diagonal. The bound holds before taking any limit. -/
theorem two_arms {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    -(∑ i, (f i)^2) ≤ ∑ i, ∑ j ∈ univ.erase i, f i * f j := by
  have h (i : ι) : (∑ j ∈ univ.erase i, f i * f j) =
      f i * (∑ j, f j) - (f i)^2 := by
    have h' := Finset.sum_erase_add (univ : Finset ι) (fun j => f i * f j) (mem_univ i)
    rw [Finset.mul_sum, pow_two]
    exact eq_sub_of_add_eq h'
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_mul]
  nlinarith only [sq_nonneg (∑ i, f i)]

/-- One colour of split_kernel, after substituting the conditional moments
and assigning the common square term in proportion to the colour degree.
The last four terms use symmetry under exchanging the oriented endpoints. -/
theorem channel (a d r m b h k : ℝ) :
    2 * (8*r*a^2 + 4*a*(b*(2*r*d-2*m)+2*h*(2*r)+k*(2*r*d+2*m)) +
      b^2*(4*r*d^2-4*d*m)+4*h^2*(2*r)+8*h*k*(2*r*d)+k^2*(4*r*d^2+4*d*m)) =
    8 * (r*((a+b*d)^2+(a+h+k*d)^2) + 2*a*(h*r+(k-b)*m) +
         h^2*r + 2*h*k*r*d + (k^2-b^2)*d*m) := by
  ring

/-- The missing-edge channel in the unsplit operator table. -/
theorem missing (a d h k : ℝ) :
    2 * (8*(1-d)*a^2 + 8*a*(h*(2-2*d)+k*(2*d-2*d^2)) +
      2*h^2*(4-4*d)+4*h*k*(4*d-4*d^2)+2*k^2*(4*d^2-4*d^3)) =
    16*(1-d)*(a+h+k*d)^2 := by
  ring

/-- Use the same centre at both ends of a coloured edge. -/
theorem energy_tangent (g g' h h' z : ℝ) :
    16*(z*(h+h')-z^2) ≤ 4*((g-g')^2+(h+h')^2) := by
  nlinarith only [sq_nonneg (g-g'), sq_nonneg (h+h'-2*z)]

/-- The hypotheses are average score bounds in the limit, including
the integer inequality checked separately on the 2902 three-cubes. -/
theorem improved (p x edge tangent cost score charge : ℝ)
    (spin : (2*p-1)^2 ≤ x)
    (nonneg : 0 ≤ edge)
    (tab : -1205113483478381844886963008 / (48*1000000^2) +
        45739053023317*p + 324370*x + edge ≤ tangent)
    (gram : tangent ≤ 1024*cost)
    (lower : (1680*2^46)*p ≤ score)
    (frontier : score ≤ 69853532380292814 + (819616459129440/819616459129441)*charge)
    (price : charge ≤ 86291393953281818071958295771/(32*2^46) - 64043983856809*p - cost) :
    p < 590884031776977/1000000000000000 := by
  by_cases small : p < 59088403/100000000
  · exact small.trans (by norm_num)
  · have hi := le_of_not_gt small
    have sq := mul_self_le_mul_self (show 0 ≤ (2*(59088403/100000000:ℝ)-1) by norm_num)
      (show 2*(59088403/100000000:ℝ)-1 ≤ 2*p-1 by linarith only [hi])
    rw [← pow_two, ← pow_two] at sq
    have reward : 479986270929668793843497733 / 256000000000000000 ≤ cost := by
      norm_num at tab sq ⊢
      linarith only [tab, gram, spin, nonneg, hi, sq]
    norm_num at lower frontier price reward ⊢
    linarith only [lower, frontier, price, reward]

end E86Dec12

#print axioms E86Dec12.two_arms
#print axioms E86Dec12.channel
#print axioms E86Dec12.missing
#print axioms E86Dec12.energy_tangent
#print axioms E86Dec12.improved
