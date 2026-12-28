import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Beal3511Cover

open Polynomial

def k : ℤ := 3*75^5

def quad {R : Type*} [CommRing R] (c t : R) : R := t^2+11*c*t+99*c^2

def octic {R : Type*} [CommRing R] (c t : R) : R :=
  t^8+46*c*t^7+1264*c^2*t^6+22445*c^3*t^5+293210*c^4*t^4+
  2751728*c^5*t^3+19239678*c^6*t^2+88546662*c^7*t+263671875*c^8

theorem triple_fibre {R : Type*} [CommRing R] (c t : R) :
    t*(quad c t)^5+3*75^5*c^11=(t+3*c)^3*octic c t := by
  unfold quad octic
  ring

noncomputable def Q (c : ℤ) : ℤ[X] := X^2+C (11*c)*X+C (99*c^2)

noncomputable def F (c d : ℤ) : ℤ[X] := X*(Q c)^5+C d

theorem derivative_formula (c d : ℤ) :
    derivative (F c d)=C 11*((Q c)^4*(X-C (-3*c))^2) := by
  simp [F,Q,derivative_mul,derivative_pow,map_mul,map_pow]
  ring

theorem degree_F (c d : ℤ) : (F c d).natDegree=11 := by
  unfold F Q
  compute_degree!

theorem monic_F (c d : ℤ) : (F c d).Monic := by
  rw [Monic,leadingCoeff,degree_F]
  unfold F Q
  compute_degree!

theorem eval_critical (c d : ℤ) : (F c d).eval (-3*c) = d-k*c^11 := by
  simp [F,Q,k]
  ring

/-- The Sylvester determinant; the ordinary monic discriminant has the
opposite sign in degree eleven. -/
theorem resultant_formula (c d : ℤ) :
    (F c d).resultant (derivative (F c d)) 11 10=11^11*d^8*(d-k*c^11)^2 := by
  let q := Q c
  let f := F c d
  let l : ℤ[X] := X-C (-3*c)
  have df : f.natDegree≤11 := (degree_F ..).le
  have dq : q.natDegree=2 := by dsimp [q,Q]; compute_degree!
  have lc : q.leadingCoeff=1 := by rw [leadingCoeff,dq]; dsimp [q,Q]; compute_degree!
  have coeff2 : q.coeff 2=1 := by simpa only [leadingCoeff,dq] using lc
  have qq : f.resultant q 11 2=d^2 := by
    have ident : f=C d+q*(X*q^4) := by dsimp [f,F,q]; ring
    have small : (X*q^4).natDegree ≤ 9 := by dsimp [q,Q]; compute_degree!
    rw [ident,resultant_add_mul_left (C d) q (X*q^4) 11 2 (by omega) dq.le,
      resultant_C_left,coeff2]
    ring
  have q4 : q.leadingCoeff^4 ≠ 0 := by rw [lc]; decide
  have dl : (l^2).natDegree=2 := by dsimp [l]; compute_degree!
  have d4 : (q^4).natDegree=8 := by dsimp [q,Q]; compute_degree!
  have rd := resultant_mul_right f (q^4) (l^2) 11 df
  rw [resultant_pow_right f q 11 4 df q4, dq, qq, d4, dl] at rd
  have rl := resultant_X_sub_C_pow_right f (-3*c) 11 2 df
  change f.resultant (l^2) 11 2 = _ at rl
  rw [rl,show f.eval (-3*c)=d-k*c^11 from eval_critical c d] at rd
  rw [derivative_formula, resultant_C_mul_right]
  change 11^11*f.resultant (q^4*l^2) 11 10=_
  rw [rd]
  ring

theorem beal_discriminant {a b c : ℤ} (h : a^3+b^5=c^11) :
    -((F c (k*b^5)).resultant (derivative (F c (k*b^5))) 11 10) =
      -(11^11*k^10)*a^6*b^40 := by
  rw [resultant_formula,←h]
  ring

section IntegralElements

variable {L : Type*} [Field L] [CharZero L]

/-- In the quotient field only the rational integers `a,b` will be
divided out. This lemma records the integrality of the scaled vectors. -/
theorem integral_scaled (z w t r : L) (n j : ℕ) (hn : 0<n) (hj : j≤n)
    (iz : IsIntegral ℤ z) (ir : IsIntegral ℤ r) (ht : t≠0)
    (eqn : z*w^n=r*t^n) : IsIntegral ℤ (z*(w/t)^j) := by
  have e : z*(w/t)^n=r := by rw [div_pow,←mul_div_assoc,eqn,mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]
  apply IsIntegral.of_pow (n := n) hn
  have id : (z*(w/t)^j)^n=z^(n-j)*r^j := by
    calc _ = z^(n-j+j)*((w/t)^n)^j := by
          rw [Nat.sub_add_cancel hj,mul_pow]; simp only [←pow_mul,Nat.mul_comm j n]
         _ = z^(n-j)*(z*(w/t)^n)^j := by rw [pow_add,mul_pow]; ring
         _ = _ := by rw [e]
  rw [id]
  exact (iz.pow _).mul (ir.pow _)

end IntegralElements

theorem rational_root {b c : ℤ} (hb : b≠0) {r : ℚ}
    (root : aeval r (F c (k*b^5))=0) :
    ∃ v : ℤ, r=-3*(v:ℚ)^5 ∧ 25*b=v*(3*v^10-11*c*v^5+33*c^2) := by
  have ir : IsIntegral ℤ r := ⟨F c (k*b^5),monic_F ..,root⟩
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  change (t:ℚ)=r at ht
  have h : r*(quad (c:ℚ) r)^5+3*(75*(b:ℚ))^5=0 := by
    unfold F Q at root
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C] at root
    change r*(r^2+11*(c:ℚ)*r+99*(c:ℚ)^2)^5+(k:ℚ)*(b:ℚ)^5=0 at root
    unfold k at root
    push_cast at root
    dsimp [quad]
    linear_combination root
  let g := quad (c:ℚ) r
  have gn : g≠0 := by
    intro z
    change r*g^5+_=0 at h
    simp [z,show (b:ℚ)≠0 by exact_mod_cast hb] at h
  let w := 225*(b:ℚ)/g
  have pw : w^5=(-81*(t:ℤ):ℤ) := by
    dsimp [w]
    field_simp [gn]
    change r*g^5+_=0 at h
    push_cast
    rw [ht]
    linear_combination 81*h
  have iw : IsIntegral ℤ w := IsIntegral.of_pow (n := 5) (by decide) (pw ▸ isIntegral_intCast _)
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp iw
  change (u:ℚ)=w at hu
  have up : u^5 = -81*t := by exact_mod_cast (hu ▸ pw : (u:ℚ)^5=((-81*t:ℤ):ℚ))
  have prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨v,uv⟩ := prime.dvd_of_dvd_pow (show (3:ℤ) ∣ u^5 from ⟨-27*t,by rw [up]; ring⟩)
  have tv : t= -3*v^5 := by rw [uv,mul_pow] at up; linarith
  have rv : r= -3*(v:ℚ)^5 := ht ▸ (by exact_mod_cast tv)
  have line := (eq_div_iff gn).mp hu
  change (u:ℚ)*quad (c:ℚ) r=225*(b:ℚ) at line
  rw [uv,rv] at line
  push_cast at line
  dsimp [quad] at line
  refine ⟨v,rv,?_⟩
  exact_mod_cast (show 25*(b:ℚ)=(v:ℚ)*(3*v^10-11*c*v^5+33*c^2) by linear_combination -line/9)

def rootOctic {R : Type*} [CommRing R] (x d : R) : R :=
  4296875*x^8+36953125*x^7*d+140215625*x^6*d^2+306590625*x^5*d^3+
  422565000*x^4*d^4+375993750*x^3*d^5+210981100*x^2*d^6+
  68286482*x*d^7+9765625*d^8

theorem root_octic_identity {R : Type*} [CommRing R] (x d : R) :
    d^3*rootOctic x d =
      25^5*(x+d)^11-x*(25*x^2+55*x*d+33*d^2)^5 := by
  unfold rootOctic
  ring

theorem root_octic_cube {a b c v : ℤ} (e : a^3+b^5=c^11)
    (h : 25*b=v*(3*v^10-11*c*v^5+33*c^2)) (hd : c-v^5≠0) :
    ∃ w : ℤ, (c-v^5)*w=125*a ∧ rootOctic (v^5) (c-v^5)=5*w^3 := by
  let d := c-v^5
  let H := rootOctic (v^5) d
  have hb : v*(25*(v^5)^2+55*v^5*d+33*d^2)=25*b := by
    dsimp [d]
    linear_combination -h
  have E := root_octic_identity (v^5) d
  change d^3*H=_ at E
  rw [show v^5+d=c by dsimp [d]; ring,←mul_pow,hb,←e] at E
  have he : d^3*H=25^5*a^3 := by linear_combination E
  let u := (625*(a:ℚ))/(d:ℚ)
  have dn : (d:ℚ)≠0 := by exact_mod_cast hd
  have hu : u^3=((25*H:ℤ):ℚ) := by
    dsimp [u]
    push_cast
    field_simp [dn]
    have hq : (d:ℚ)^3*(H:ℚ)=25^5*(a:ℚ)^3 := by exact_mod_cast he
    linear_combination -25*hq
  have iu : IsIntegral ℤ u := IsIntegral.of_pow (n := 3) (by decide) (hu ▸ isIntegral_intCast _)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp iu
  change (n:ℚ)=u at hn
  have en : n^3=25*H := by exact_mod_cast (hn ▸ hu : (n:ℚ)^3=((25*H:ℤ):ℚ))
  have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨w,hw⟩ := p.dvd_of_dvd_pow (show (5:ℤ) ∣ n^3 from ⟨5*H,by rw [en]; ring⟩)
  have ep := (eq_div_iff dn).mp hn
  have prod : n*d=625*a := by exact_mod_cast ep
  rw [hw] at prod en
  exact ⟨w,by change d*w=125*a; linarith only [prod],
    by change H=5*w^3; linarith only [en]⟩

private def rootAt25 {R : Type*} [CommRing R] (x t : R) : R :=
  11*x^8+2365*x^7*t+224345*x^6*t^2+12263625*x^5*t^3+
  422565000*x^4*t^4+9399843750*x^3*t^5+131863187500*x^2*t^6+
  1066976281250*x*t^7+3814697265625*t^8

theorem root_octic_excludes_25 {x d w : ℤ} (hx : ¬(5:ℤ) ∣ x)
    (h : rootOctic x d=5*w^3) : ¬(25:ℤ) ∣ d := by
  rintro ⟨t,rfl⟩
  have hs : rootOctic x (25*t)=5^8*rootAt25 x t := by unfold rootOctic rootAt25; ring
  rw [hs] at h
  have hu : ¬(5:ℤ) ∣ rootAt25 x t := by
    intro dv
    have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    apply hx
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have test : ∀ u v : ZMod 5, rootAt25 u v=0 → u=0 := by decide
    apply test _ (t:ZMod 5)
    unfold rootAt25 at *
    exact_mod_cast m
  have hn : rootAt25 x t≠0 := fun z => hu (z ▸ dvd_zero _)
  have hw : w≠0 := by
    intro hw
    rw [hw] at h
    exact hn (by linarith)
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have v := congrArg (padicValInt 5) h
  rw [padicValInt.mul (by decide : (5:ℤ)^8≠0) hn,
      padicValInt.mul (by decide : (5:ℤ)≠0) (pow_ne_zero _ hw),
      padicValInt.eq_zero_of_not_dvd hu] at v
  have pw (z : ℤ) (n : ℕ) : padicValInt 5 (z^n)=n*padicValInt 5 z := by
    simp only [padicValInt,Int.natAbs_pow,padicValNat.pow]
  rw [pw,pw,show padicValInt 5 (5:ℤ)=1 from padicValInt.self (by decide)] at v
  omega

/-- The elliptic quotient associated to three conjugates of the octic root.
Here `A+B*z+z^2` is cubed modulo `z^3+p*z+q`. -/
theorem root_triple_mordell {R : Type*} [CommRing R] (A B p q : R)
    (h : 3*A^2+3*(B^2-p)*A-3*p*B^2-3*q*B+p^2=0) :
    (216*(A+B^2)*B+108*q)^2 =
      (36*(A+B^2)-12*p)^3-432*(-4*p^3-27*q^2) := by
  linear_combination -15552*(A+B^2)*h

theorem root_cardano_residue (q t : ZMod 109) (hq : q^2= -3*104) :
    t^3≠108*41-12*q := by
  have roots : ∀ s : ZMod 109, s^2= -3*104 → s=48 ∨ s= -48 := by decide
  rcases roots q hq with h | h
  · rw [h]
    exact (show ∀ z : ZMod 109, z^3≠108*41-12*48 by decide) t
  · rw [h]
    exact (show ∀ z : ZMod 109, z^3≠108*41-12*(-48) by decide) t

/-- Contraction with the sum of the eight vertices splits the
alternating cochains after reduction modulo three. -/
theorem triple_contraction {G : Type*} [AddCommGroup G]
    (u : Fin 8 → Fin 8 → Fin 8 → G) (a b c : Fin 8) :
    ((∑ i, u i b c) - (∑ i, u i a c) + (∑ i, u i a b)) +
      (∑ i, (u a b c - u i b c + u i a c - u i a b)) = 8 • u a b c := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  abel

theorem secant_quadratic_norm {R : Type*} [CommRing R] (s u a b : R)
    (hs : s^2+s+1=0) :
    (b+a*s*u)*(b+a*s^2*u)=b^2-u*a*b+u^2*a^2 := by
  linear_combination (a*b*u+a^2*u^2*(s-1))*hs

theorem seven_secants_product {R : Type*} [CommRing R] (u a x : R)
    (v b : Fin 7 → R) (h : ∀ j, u^3-v j^3=x*(b j-a)) :
    (∏ j, (u-v j)) * (∏ j, (u^2+u*v j+(v j)^2)) =
      x^7 * ∏ j, (b j-a) := by
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ j, (x*(b j-a)) := by
      apply Finset.prod_congr rfl
      intro j _
      calc
        _ = u^3-(v j)^3 := by ring
        _ = _ := h j
    _ = _ := by simp [Finset.prod_mul_distrib]

def fifthUnitResidue (z : ZMod 25) : Prop := z=1 ∨ z=7 ∨ z=18 ∨ z=24

instance (z : ZMod 25) : Decidable (fifthUnitResidue z) := by
  unfold fifthUnitResidue
  infer_instance

theorem fifth_unit_mod25 : ∀ z : ZMod 25, z^5≠0 → fifthUnitResidue (z^5) := by decide

theorem secant_exceptional_mod25 : ∀ r : ZMod 25,
    fifthUnitResidue (17*(r^2+r+1)) → fifthUnitResidue (7*(1-r^3)) → r=20 := by decide

theorem trace_error_bound (m e f b : ℝ) (hm : |m|≤8)
    (he : |e|≤b) (hf : |f|≤b) (hb : b≤1) :
    |(m+e)^2-m*(m+f)|≤25*b := by
  have h₁ : |2*m+e|≤17 := by
    calc _ ≤ |2*m|+|e| := abs_add_le ..
         _ ≤ 17 := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  calc _ = |(2*m+e)*e-m*f| := by congr 1; ring
       _ ≤ |(2*m+e)*e|+|m*f| := by simpa [sub_eq_add_neg] using abs_add_le ((2*m+e)*e) (-(m*f))
       _ = |2*m+e| * |e| + |m| * |f| := by rw [abs_mul,abs_mul]
       _ ≤ 17*b+8*b := add_le_add
         (mul_le_mul h₁ he (abs_nonneg _) (by norm_num))
         (mul_le_mul hm hf (abs_nonneg _) (by norm_num))
       _ = _ := by ring

/-- Finite reduction after substituting `25*b = v*(...)`. Here `3*a = 0`
in Z/9 exactly detects the multiples of three. -/
private theorem root_test :
    ∀ a b c v : ZMod 9, a^3+b^5=c^11 →
    25*b=v*(3*v^10-11*c*v^5+33*c^2) → 3*a=0 ∨ b=0 := by decide

theorem root_obstruction {a b c : ℤ} (hb : b≠0) (e : a^3+b^5=c^11) {r : ℚ}
    (root : aeval r (F c (k*b^5))=0) : (3:ℤ) ∣ a ∨ (9:ℤ) ∣ b := by
  obtain ⟨v,_,vb⟩ := rational_root hb root
  rcases root_test a b c v (by exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) e)
      (by exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) vb) with ha | hz
  · left
    have z : ((3*a:ℤ):ZMod 9)=0 := by simpa using ha
    obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
    exact ⟨w,by norm_num at hw; omega⟩
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

/-- The change of coordinates to the Belyi map used by Putz in Chapter 5. -/
theorem putz_coordinates {R : Type*} [CommRing R] (b c s : R) :
    let t := 3*c*(5*s-1)
    t*(quad c t)^5+3*75^5*b^5 =
      3*75^5*(b^5-c^11*(3*s^2+s+1)^5*(1-5*s)) := by
  dsimp [quad]
  ring

private def shiftedTail {R : Type*} [CommRing R] (c x : R) : R :=
  2*x^7+50*c*x^6+625*c^2*x^5+8125*c^3*x^4+62500*c^4*x^3+
    506250*c^5*x^2+2109375*c^6*x+10546875*c^7

theorem shifted_octic {R : Type*} [CommRing R] (c x : R) :
    octic c (x-3*c) = x^8+11*c*shiftedTail c x := by
  unfold octic shiftedTail
  ring

private theorem root_fibre {a b c t : ℤ} (e : a^3+b^5=c^11)
    (h : t*(quad c t)^5+k*b^5=0) :
    k*a^3=(t+3*c)^3*octic c t := by
  rw [←triple_fibre]
  unfold k at *
  linear_combination -h+3*75^5*e

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem exceptional_pair_imprimitive {b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (he : 25^5*b^5 = 11^8*c^11) : (11:ℤ) ∣ b ∧ (11:ℤ) ∣ c := by
  have v := congrArg (padicValInt 11) he
  rw [padicValInt.mul (by decide : (25:ℤ)^5 ≠ 0) (pow_ne_zero _ hb),
      padicValInt.mul (by decide : (11:ℤ)^8 ≠ 0) (pow_ne_zero _ hc)] at v
  have pw (z : ℤ) (n : ℕ) : padicValInt 11 (z^n)=n*padicValInt 11 z := by
    simp only [padicValInt,Int.natAbs_pow,padicValNat.pow]
  rw [pw,pw,pw,pw,padicValInt.eq_zero_of_not_dvd (by decide : ¬ (11:ℤ) ∣ 25),
      show padicValInt 11 (11:ℤ)=1 from padicValInt.self (by decide)] at v
  constructor
  · by_contra h
    rw [padicValInt.eq_zero_of_not_dvd h] at v
    omega
  · by_contra h
    rw [padicValInt.eq_zero_of_not_dvd h] at v
    omega

private theorem cube_val (x : ℤ) : padicValInt 11 (x^3)=3*padicValInt 11 x := by
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private theorem unit_tail : ∀ c : ZMod 11, c≠0 → c*(10546875*c^7)≠0 := by decide

/-- If 11 divides the cube base, the triple fibre prevents a rational
root: the octic cofactor contributes exactly one extra factor of 11. -/
theorem no_root_of_eleven_dvd_cube {a b c : ℤ} (ha : a≠0) (hc : ¬(11:ℤ) ∣ c)
    (da : (11:ℤ) ∣ a) (e : a^3+b^5=c^11) {r : ℚ}
    (root : aeval r (F c (k*b^5))=0) : False := by
  have ir : IsIntegral ℤ r := ⟨F c (k*b^5),monic_F ..,root⟩
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  change (t:ℚ)=r at ht
  rw [←ht] at root
  simp only [F,Q,map_add,map_mul,map_pow,aeval_X,aeval_C] at root
  have eqt : t*(quad c t)^5+k*b^5=0 := by
    unfold quad
    change (t:ℚ)*((t:ℚ)^2+11*(c:ℚ)*(t:ℚ)+99*(c:ℚ)^2)^5+(k:ℚ)*(b:ℚ)^5=0 at root
    exact_mod_cast root
  let x := t+3*c
  have h := root_fibre e eqt
  change k*a^3=x^3*octic c t at h
  rw [show t=x-3*c by dsimp [x]; ring,shifted_octic] at h
  have ak : k*a^3≠0 := mul_ne_zero (by decide) (pow_ne_zero _ ha)
  have xn : x≠0 := fun z => ak (by simpa [z] using h)
  obtain ⟨d,hd⟩ := da
  have hxz : (x:ZMod 11)^11=0 := by
    have az := (ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mpr (show (11:ℤ) ∣ a from ⟨d,hd⟩)
    have hm : (k:ZMod 11)*(a:ZMod 11)^3 =
        (x:ZMod 11)^3*((x:ZMod 11)^8+11*(c:ZMod 11)*(shiftedTail c x:ℤ)) := by
      exact_mod_cast congrArg (Int.castRingHom (ZMod 11)) h
    simpa [az, show (11:ZMod 11)=0 by decide,←pow_add] using hm.symm
  have xzero : (x:ZMod 11)=0 := by
    exact (show ∀ z : ZMod 11, z^11=0 → z=0 by decide) x hxz
  have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp xzero
  obtain ⟨w,hw⟩ := dx
  let u := 11^7*w^8+c*shiftedTail c x
  have hu : x^8+11*c*shiftedTail c x=11*u := by
    dsimp [u]
    rw [hw]
    ring
  rw [hu] at h
  have nc : (c:ZMod 11)≠0 := fun z => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c 11).mp z)
  have nu : ¬(11:ℤ) ∣ u := by
    intro du
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mpr du
    dsimp [u,shiftedTail] at hz
    rw [hw] at hz
    push_cast at hz
    exact unit_tail c nc (by simpa [show (11:ZMod 11)=0 by decide,
      show (19487171:ZMod 11)=0 by decide] using hz)
  have un : u≠0 := fun z => nu (z ▸ dvd_zero _)
  have hv := congrArg (padicValInt 11) h
  rw [padicValInt.mul (by decide : k≠0) (pow_ne_zero _ ha),
    padicValInt.mul (pow_ne_zero _ xn) (mul_ne_zero (by decide) un),
    padicValInt.mul (by decide : (11:ℤ)≠0) un,
    padicValInt.eq_zero_of_not_dvd (by decide : ¬(11:ℤ) ∣ k),
    padicValInt.eq_zero_of_not_dvd nu, cube_val, cube_val,
    show padicValInt 11 (11:ℤ)=1 from padicValInt.self (by decide)] at hv
  omega

/-- At a good prime dividing `c`, Frobenius permutes the eleven roots
of a binomial by an affine map on the exponents of a primitive 11th root. -/
theorem affine_three_steps :
    ∀ m d x : ZMod 11, m*(m*(m*x+d)+d)+d=x → m*x+d=x := by decide

theorem affine_transposition :
    ∀ m d x : ZMod 11, m*(m*x+d)+d=x → m*x+d≠x → m= -1 := by decide

theorem affine_two_fixed {m d x y : ZMod 11} (h : x≠y)
    (hx : m*x+d=x) (hy : m*y+d=y) : m=1 ∧ d=0 := by
  have nz : x-y≠0 := sub_ne_zero.mpr h
  have eqn : (m-1)*(x-y)=0 := by linear_combination hx-hy
  have hm := (show ∀ s t : ZMod 11, t≠0 → (s-1)*t=0 → s=1 by decide) m (x-y) nz eqn
  exact ⟨hm,by simpa [hm] using hx⟩

private def unitRootCount (p : ℕ) [NeZero p] (u : ZMod p) : ℕ :=
  (Finset.univ.filter fun t : ZMod p => t*(quad 1 t)^5+(k:ZMod p)*u=0).card

theorem seven_unit_roots : ∀ u : ZMod 7, u≠0 → u≠1 → unitRootCount 7 u≤2 := by decide

theorem thirtyone_unit_roots : ∀ u : ZMod 31, u≠0 → u≠1 → unitRootCount 31 u≤2 := by decide

theorem seven_quadratic : ∀ t : ZMod 7, quad 1 t≠0 := by decide

#print axioms beal_discriminant
#print axioms exceptional_pair_imprimitive
#print axioms integral_scaled
#print axioms root_obstruction
#print axioms root_octic_cube
#print axioms root_octic_excludes_25
#print axioms root_triple_mordell
#print axioms root_cardano_residue
#print axioms triple_contraction
#print axioms secant_quadratic_norm
#print axioms seven_secants_product
#print axioms fifth_unit_mod25
#print axioms secant_exceptional_mod25
#print axioms trace_error_bound
#print axioms no_root_of_eleven_dvd_cube
#print axioms affine_three_steps
#print axioms affine_transposition
#print axioms affine_two_fixed
#print axioms seven_unit_roots
#print axioms thirtyone_unit_roots
end Beal3511Cover
