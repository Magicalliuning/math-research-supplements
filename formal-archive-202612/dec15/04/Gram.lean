import Mathlib

/- Two PSD sandwiches follow from two Gram realizations of the same
   Hermitian cross term. No Clifford orbit assumption is needed. -/
open Matrix
open scoped ComplexOrder
namespace Ququint
variable {m n : Type*} [Fintype m] [Fintype n] [Fintype k]

theorem two_signs (A B : Matrix m n ℂ) (S C : Matrix n n ℂ)
    (ha : Aᴴ*A = S) (hb : Bᴴ*B = S) (hc : Aᴴ*B = C) (hd : Cᴴ = C) :
    (S+C).PosSemidef ∧ (S-C).PosSemidef := by
  have hr : Bᴴ*A = C := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd]
      using congrArg Matrix.conjTranspose hc
  have p := (Matrix.posSemidef_conjTranspose_mul_self (A+B)).smul
    (show (0:ℝ) ≤ 1/2 by norm_num)
  have q := (Matrix.posSemidef_conjTranspose_mul_self (A-B)).smul
    (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ha, hb, hc, hr] at p
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ha, hb, hc, hr] at q
  have hp : (1/2 : ℝ) • (S+C+(C+S)) = S+C := by module
  have hq : (1/2 : ℝ) • (S-C-(C-S)) = S-C := by module
  exact ⟨hp ▸ p, hq ▸ q⟩

theorem tangent_kernel (A B : Matrix m n ℂ) (z : n → ℂ)
    (hz : A *ᵥ z = B *ᵥ z) :
    (Aᴴ*A-Aᴴ*B) *ᵥ z = 0 := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz, sub_self]

omit [Fintype n] in
/-- This is the polarized compression identity for a projector E. -/
theorem projection_gram (U V : Matrix m n ℂ) (E : Matrix m m ℂ)
    (he : Eᴴ = E) (hi : E*E = E) :
    (E*U)ᴴ*(E*V) = Uᴴ*E*V := by
  simp only [conjTranspose_mul, he, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Uᴴ, hi]

/-- Arithmetic for x=(J-I)a, J²=-I. In the plane coordinates J=±2. -/
theorem phases (a b j : ZMod 5) (hj : j^2 = -1) :
    let x := (j-1)*a
    (1+j)*x = -2*a ∧ (1-j)*x = 2*j*a ∧
      j*x*b = -(j+1)*a*b := by
  dsimp
  constructor
  · linear_combination a * hj
  constructor
  · linear_combination -a * hj
  · linear_combination a*b * hj


#print axioms two_signs
#print axioms tangent_kernel
#print axioms projection_gram
#print axioms phases
end Ququint

namespace Ququint
open Matrix
open scoped ComplexOrder
variable {n : Type*}

/-- Once the incidence and Fourier sums have been evaluated, the
    two positive frame lower bounds use no eigenvalue hypotheses. -/
theorem frame_floor (K L N R S E P Q I' : Matrix n n ℂ)
    (hm : K = (45:ℝ) • N + (20:ℝ) • (S-E) + (10:ℝ) • Q)
    (hp : L = (45:ℝ) • R + (20:ℝ) • (S+E) + (10:ℝ) • I' + (30:ℝ) • P)
    (hn : N.PosSemidef) (hr : R.PosSemidef) (ht : (S-E).PosSemidef)
    (hs : S.PosSemidef) (he : E.PosSemidef) (hz : P.PosSemidef) :
    (K - (10:ℝ) • Q).PosSemidef ∧ (L - (10:ℝ) • I').PosSemidef := by
  rw [hm, hp, add_sub_cancel_right, add_right_comm _ ((10:ℝ) • I'), add_sub_cancel_right]
  exact ⟨(hn.smul (by norm_num : (0:ℝ) ≤ 45)).add (ht.smul (by norm_num : (0:ℝ) ≤ 20)),
     ((hr.smul (by norm_num : (0:ℝ) ≤ 45)).add
        ((hs.add he).smul (by norm_num : (0:ℝ) ≤ 20))).add
          (hz.smul (by norm_num : (0:ℝ) ≤ 30))⟩

/-- The two identities supplied to frame_floor, with the 325 sums as inputs. -/
theorem frame_reduction (U V S₀ C₀ S E P : Matrix n n ℂ) [DecidableEq n]
   (hu : U = (45:ℝ) • S₀ + (20:ℝ) • S + (10:ℝ) • (1 : Matrix n n ℂ) + (10:ℝ) • P)
   (hv : V = (45:ℝ) • C₀ + (20:ℝ) • E + (20:ℝ) • P) :
   U - V = (45:ℝ) • (S₀-C₀) + (20:ℝ) • (S-E) + (10:ℝ) • (1-P) ∧
   U + V = (45:ℝ) • (S₀+C₀) + (20:ℝ) • (S+E) + (10:ℝ) • (1:Matrix n n ℂ) +
     (30:ℝ) • P := by
  rw [hu, hv]
  constructor <;> module

#print axioms frame_floor
#print axioms frame_reduction
end Ququint
