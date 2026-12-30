import Mathlib.Tactic

/-! Degree-sensitive lower bounds for the correction terms in Erdős 86. -/
namespace E86Affine
open Finset

noncomputable def orient (a d e b h k : ℝ) : ℝ :=
  a + h + (b+k)/2*d + (k-b)/2*e

/-- Two orientations of one edge absorb the symmetric and antisymmetric squares. -/
theorem turn (a a' d e b h k : ℝ) :
    8 * (((a + b*d) - (a' + b*e))^2 + ((a+h+k*d) + (a'+h+k*e))^2) =
      16 * ((orient a d e b h k)^2 + (orient a' e d b h k)^2) := by
  unfold orient
  ring

/-- The single-orientation expansion for a fixed colour. -/
def cut (a d e b h k z l : ℝ) : ℝ :=
  2*z*(a+h+k*d)-z^2 + l*(2*d*a + d*(2*h+(b+k)*d+(k-b)*e-2*z-l*d))

/-- After swapping endpoints, the two omitted terms are exactly squares.
The same assertion for the unsplit missing-edge channel uses b = k. -/
theorem residual (a a' d e b h k z l : ℝ) :
    (orient a d e b h k)^2 + (orient a' e d b h k)^2 -
      (cut a d e b h k z l + cut a' e d b h k z l) =
    (orient a d e b h k-z-l*d)^2 + (orient a' e d b h k-z-l*e)^2 := by
  unfold orient cut
  ring

/-- Any positive weighting on the directed roots which is invariant under reversal. -/
theorem reverse_sum {ι : Type*} [Fintype ι] (rev : Equiv.Perm ι)
    (inv : ∀ x, rev (rev x) = x)
    (a d w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (sym : ∀ x, w (rev x) = w x)
    (b h k z l : ℝ) :
    (∑ x, w x * cut (a x) (d x) (d (rev x)) b h k z l) ≤
      ∑ x, w x * (orient (a x) (d x) (d (rev x)) b h k)^2 := by
  let f := fun x => w x * ((orient (a x) (d x) (d (rev x)) b h k)^2 -
    cut (a x) (d x) (d (rev x)) b h k z l)
  have pair (x : ι) : 0 ≤ f x + f (rev x) := by
    unfold f
    rw [inv, sym, ← mul_add]
    apply mul_nonneg (hw x)
    have hres := residual (a x) (a (rev x)) (d x) (d (rev x)) b h k z l
    linarith only [hres, sq_nonneg (orient (a x) (d x) (d (rev x)) b h k-z-l*d x),
      sq_nonneg (orient (a (rev x)) (d (rev x)) (d x) b h k-z-l*d (rev x))]
  have hh := sum_nonneg (s := univ) (fun x _ => pair x)
  rw [sum_add_distrib, Equiv.sum_comp rev f] at hh
  have h0 : 0 ≤ ∑ x, f x := by linarith only [hh]
  unfold f at h0
  simp_rw [mul_sub] at h0
  rw [sum_sub_distrib] at h0
  exact sub_nonneg.mp h0

/-- The potentially four-axis term drops its colour when slopes agree. -/
theorem pool (a d r l : ℝ) :
    (1-r)*(2*l*d*a) + r*(2*l*d*a) = 2*l*d*a := by ring

theorem vertex (a d z l : ℝ) :
    2*z*a-z^2 + l*(2*d*a-2*z*d-l*d^2) ≤ a^2 := by
  nlinarith only [sq_nonneg (a-z-l*d)]

/-- The extra gain has a distribution-free lower bound in terms of a mixed moment. -/
theorem gain {ι : Type*} [Fintype ι] (d f : ι → ℝ)
    (pos : 0 < ∑ i, (d i)^2) :
    (∑ i, d i * f i)^2 / (∑ i, (d i)^2) ≤ ∑ i, (f i)^2 := by
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) d f

/-- If all centred corner labels are annihilated, so is every mixture of them. -/
theorem eliminate {ι ν : Type*} [Fintype ι] [Fintype ν]
    (u : ι → ℝ) (p : ν → ℝ) (q : ι → ν → ℝ)
    (h : ∀ j, ∑ i, u i * q i j = 0) :
    ∑ i, u i * (∑ j, p j * q i j) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp_rw [mul_left_comm (u _) (p j), ← mul_sum]
  rw [h, mul_zero]

/-- Recover the residual after removing mass and first moment. -/
theorem center {ν : Type*} [Fintype ν]
    (p a m : ν → ℝ) (z t d : ℝ)
    (mass : ∑ j, p j = 1) (degree : ∑ j, p j * m j = 2*d) :
    ∑ j, p j * (a j - z - (t-z)/2 * m j) =
      (∑ j, p j * a j) - z - (t-z)*d := by
  have h (j : ν) : p j * (a j - z - (t-z)/2 * m j) =
      p j * a j - p j * z - (t-z)/2 * (p j * m j) := by ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, mass, degree]
  ring

/-- A second tangent recovers energy in any certified null direction. -/
theorem projection {ι : Type*} [Fintype ι] (w r u q : ι → ℝ)
    (hw : ∀ i, 0 < w i) (kill : ∑ i, u i * q i = 0) :
    (∑ i, (2*u i*(r i-q i) - (u i)^2/w i)) ≤ ∑ i, w i * (r i)^2 := by
  have h (i : ι) : 2*u i*(r i-q i) - (u i)^2/w i ≤
      w i * (r i)^2 - 2*(u i*q i) := by
    have hp := hw i
    have id : w i*(r i)^2 - 2*(u i*q i) - (2*u i*(r i-q i) - (u i)^2/w i) =
        (w i * r i - u i)^2 / w i := by field_simp; ring
    apply sub_nonneg.mp
    rw [id]
    exact div_nonneg (sq_nonneg _) hp.le
  refine le_trans (sum_le_sum (fun i _ => h i)) ?_
  rw [sum_sub_distrib, ← mul_sum, kill, mul_zero, sub_zero]

/-- Rounding a coefficient down is safe for nonnegative monomials. -/
theorem rounded (w u v t a x : ℝ) (hw : 0 < w) (hx : 0 ≤ x)
    (h : a*w ≤ u*(w*v-t)) : a*x ≤ (u*v-u*t/w)*x := by
  apply mul_le_mul_of_nonneg_right _ hx
  have e : u*v-u*t/w = u*(w*v-t)/w := by field_simp
  rw [e]
  exact (le_div_iff₀ hw).mpr h

/-- Total collision probability bounds the error of conditioning without replacement. -/
theorem discard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (hf : ∀ i, |f i| ≤ M) (hs : 0 < (s.card : ℝ)) (hn : 0 < (Fintype.card ι : ℝ)) :
    |(∑ i, f i)/(Fintype.card ι : ℝ) - (∑ i ∈ s, f i)/(s.card : ℝ)| ≤
      2*M*((univ \ s).card : ℝ)/Fintype.card ι := by
  let a := (∑ i ∈ s, f i)/(s.card : ℝ)
  have ha : |a| ≤ M := by
    unfold a
    rw [abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, M := sum_le_sum (fun i _ => hf i)
      _ = M * (s.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have centerS : (∑ i ∈ s, (f i-a)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold a
    field_simp
    ring
  have total : (∑ i, f i)/(Fintype.card ι : ℝ) - a =
      (∑ i ∈ univ \ s, (f i-a))/(Fintype.card ι : ℝ) := by
    have eq := sum_sdiff (f := fun i => f i-a) (show s ⊆ univ from subset_univ s)
    rw [centerS, add_zero] at eq
    rw [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
    field_simp
  rw [total, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ univ \ s, 2*M :=
      sum_le_sum (fun i _ => (abs_sub _ _).trans (by linarith only [hf i,ha]))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Of all ordered triples of axes, at most 3n² have a collision. -/
theorem repeats (ι : Type*) [Fintype ι] [DecidableEq ι] :
    let s := (univ : Finset (ι × ι × ι)).filter
      (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
    (univ \ s).card ≤ 3 * (Fintype.card ι)^2 := by
  intro s
  let u := (univ : Finset (ι × ι))
  let A := u.image (fun p => (p.1,p.1,p.2))
  let B := u.image (fun p => (p.1,p.2,p.1))
  let C := u.image (fun p => (p.1,p.2,p.2))
  have subset : univ \ s ⊆ A ∪ B ∪ C := by
    rintro ⟨x,y,z⟩ h
    simp only [s, mem_sdiff, mem_filter, mem_univ, true_and] at h
    rw [mem_union,mem_union]
    by_cases xy : x = y
    · subst y
      exact Or.inl (Or.inl (mem_image.mpr ⟨(x,z),mem_univ _,rfl⟩))
    by_cases xz : x = z
    · subst z
      exact Or.inl (Or.inr (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩))
    have yz : y = z := by by_contra ne; exact h ⟨xy,xz,ne⟩
    subst z
    exact Or.inr (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
  have ha : A.card ≤ u.card := card_image_le
  have hb : B.card ≤ u.card := card_image_le
  have hc : C.card ≤ u.card := card_image_le
  have hu : u.card = (Fintype.card ι)^2 := by simp [u,pow_two]
  have h₁ := card_le_card subset
  have h₂ := card_union_le (A ∪ B) C
  have h₃ := card_union_le A B
  omega

/-- Even and odd parts of a corner term decouple upon reversal. -/
theorem even_odd (r r' d e v b h k : ℝ) :
    let m := (d+e)/2
    let t := (d-e)/2
    2 * ((orient (r+v*d) d e b h k)^2 + (orient (r'+v*e) e d b h k)^2) =
    (r+r'+2*h+2*(v+k)*m)^2 + (r-r'+2*(v+b)*t)^2 := by
  unfold orient
  ring

theorem penalty (A L N d e a : ℝ) :
    A + L*((d-a)^2+(e-a)^2)/2 + N*(d-e)^2 =
      A + L*((d+e)/2-a)^2 + (L+4*N)*((d-e)/2)^2 := by ring

/-- No enumeration of three-faces is required for this consequence. The two
nonnegative quantities are limiting degree variance and mean square edge jump. -/
theorem stability (p v j cost score charge : ℝ)
    (hv : 0 ≤ v) (hj : 0 ≤ j)
    (energy : 10^12 * ((1-p)/20 + p/50 + 170*((p-117/200)^2 + v) + 110*j) ≤ 1024*cost)
    (lower : (1680*2^46)*p ≤ score)
    (frontier : score ≤ 69853532380292814 + (819616459129440/819616459129441)*charge)
    (price : charge ≤ 86291393953281818071958295771/(32*2^46) - 64043983856809*p - cost) :
    p + (170*v + 110*j)/125000000 < 590884047313218/1000000000000000 := by
  have hq := sq_nonneg (p-59088403/100000000)
  norm_num at energy lower frontier price hq ⊢
  linarith only [hv, hj, energy, lower, frontier, price, hq]

/-- The hypotheses are average score bounds in the limit, including
the integer inequality checked separately on the 2902 three-cubes. -/
theorem improved (p x edge tangent cost score charge : ℝ)
    (spin : (2*p-1)^2 ≤ x)
    (nonneg : 0 ≤ edge)
    (tab : -252897148908819276036597672 / (48*1000000^2) +
        12388817539348*p + 465110*x + edge ≤ tangent)
    (gram : tangent ≤ 1024*cost)
    (lower : (1680*2^46)*p ≤ score)
    (frontier : score ≤ 69853532380292814 + (819616459129440/819616459129441)*charge)
    (price : charge ≤ 86291393953281818071958295771/(32*2^46) - 64043983856809*p - cost) :
    p ≤ 8201170159775027636785121972417694068437160264192703843 / 13879491971047585860846544737173342519296000000000000000 := by
  by_cases small : p < 59088403/100000000
  · exact small.le.trans (by norm_num)
  · have hi := le_of_not_gt small
    have sq := mul_self_le_mul_self (show 0 ≤ (2*(59088403/100000000:ℝ)-1) by norm_num)
      (show 2*(59088403/100000000:ℝ)-1 ≤ 2*p-1 by linarith only [hi])
    rw [← pow_two, ← pow_two] at sq
    have reward : 128228990480288923220850031 / 64000000000000000 ≤ cost := by
      norm_num at tab sq ⊢
      linarith only [tab, gram, spin, nonneg, hi, sq]
    norm_num at lower frontier price reward ⊢
    linarith only [lower, frontier, price, reward]

end E86Affine

#print axioms E86Affine.turn
#print axioms E86Affine.residual
#print axioms E86Affine.reverse_sum
#print axioms E86Affine.pool
#print axioms E86Affine.vertex
#print axioms E86Affine.gain
#print axioms E86Affine.eliminate
#print axioms E86Affine.center
#print axioms E86Affine.projection
#print axioms E86Affine.rounded
#print axioms E86Affine.discard
#print axioms E86Affine.repeats
#print axioms E86Affine.even_odd
#print axioms E86Affine.penalty
#print axioms E86Affine.stability
#print axioms E86Affine.improved
