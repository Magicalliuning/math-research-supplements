import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Beal3511Elliptic

/-- At an ordered pair of real roots, the sign test for Shukla's conic is exact. -/
theorem real_root_pair_conic (a b s t : ℝ) (hst : s < t) :
    (∃ u v : ℝ, a*u^2-b*v^2=t-s) ↔ 0 < a ∨ b < 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    by_contra! hn
    have ha := mul_nonpos_of_nonpos_of_nonneg hn.1 (sq_nonneg u)
    have hb := mul_nonneg hn.2 (sq_nonneg v)
    linarith
  · rintro (ha | hb)
    · refine ⟨Real.sqrt ((t-s)/a), 0, ?_⟩
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hst.le) ha.le)]
      calc
        _ = ((t-s)/a)*a := by ring
        _ = t-s := div_mul_cancel₀ _ ha.ne'
    · refine ⟨0, Real.sqrt ((t-s)/(-b)), ?_⟩
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hst.le) (neg_nonneg.mpr hb.le))]
      calc
        _ = ((t-s)/(-b))*(-b) := by ring
        _ = t-s := div_mul_cancel₀ _ (neg_ne_zero.mpr hb.ne)

/-- The four consecutive translates have a nonsingular pairing matrix as soon as
one of the two cyclic pairings is nonzero. -/
theorem cyclic_pairing_kernel : ∀ s t x y z w : ZMod 2, (s ≠ 0 ∨ t ≠ 0) →
    s*y+t*z+t*w=0 → s*x+s*z+t*w=0 → t*x+s*y+s*w=0 → t*x+t*y+s*z=0 →
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by decide

/-- Imposing conjugate coordinates on an ordered root-pair conic. -/
theorem unordered_conic_trace {R : Type*} [CommRing R] (s t d p q : R) :
    (s+t*d)*(p+q*d)^2 - (s-t*d)*(p-q*d)^2 =
      d*(2*t*(p^2+d^2*q^2)+4*s*p*q) := by ring

theorem unordered_conic_norm {R : Type*} [CommRing R] (s t d p q : R) :
    (2*t*p+2*s*q)^2 - 4*(s+t*d)*(s-t*d)*q^2 =
      2*t*(2*t*(p^2+d^2*q^2)+4*s*p*q) := by ring

/-- The four coefficients for one edge in the transfer for a sum of two halves. -/
theorem two_halves_trace_edge {K : Type*} [CommRing K]
    (r s rj sj u v j k delta : K) :
    (r+rj)*(s+sj)*(u*r*s-v*rj*sj) +
        delta*(j*(s+sj)+k*(r+rj)+j*k*(u*r*s-v*rj*sj)) =
      (u*r^2*s^2-v*rj^2*sj^2 + delta*(j*k*u*r*s+j*s+k*r)) +
      rj*((u*s^2-v*sj^2)*r+delta*k) +
      sj*((u*r^2-v*rj^2)*s+delta*j) +
      rj*sj*((u-v)*r*s-delta*j*k*v) := by ring

/-- The sign in the two-half transfer is positive only for two even masks. -/
theorem two_halves_parity (m n : Bool) :
    (-1 : ℤ) + (if m then -1 else 1) + (if n then -1 else 1) +
        (if m then -1 else 1) * (if n then -1 else 1) =
      2 * (if m || n then -1 else 1) := by
  cases m <;> cases n <;> decide

def fibre {R : Type*} [CommRing R] (c u : R) := 3*u^11-11*c*u^6+33*c^2*u

/-- Translation about any root exhibits the common factor 11 in the
intermediate coefficients and the square in the linear coefficient. -/
theorem translated_fibre {R : Type*} [CommRing R] (c r t : R) :
    fibre c (r+t) - fibre c r =
      3*t^11 + 33*(r^5-c)^2*t + 11*t^2*(
        15*r^9 + 45*r^8*t + 90*r^7*t^2 + 126*r^6*t^3 + 126*r^5*t^4 +
        90*r^4*t^5 + 45*r^3*t^6 + 15*r^2*t^7 + 3*r*t^8 -
        c*(15*r^4 + 20*r^3*t + 15*r^2*t^2 + 6*r*t^3 + t^4)) := by
  unfold fibre
  ring

theorem sixth_power_mod_eleven : ∀ a : ZMod 11, a^6=1 ↔ a=1 ∨ a= -1 := by decide

set_option maxRecDepth 8192 in
/-- The norm of the secant between consecutive roots of the quintic orbit at 1181. -/
theorem quintic_secant_norm_obstruction : ∀ w : ZMod 1181, w^5 ≠ 882 := by
  intro w h
  let _ : Fact (Nat.Prime 1181) := ⟨by decide⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : ZMod 1181)^5 ≠ 882) h
  have hf : w^(5*236) = 1 := ZMod.pow_card_sub_one_eq_one hw
  rw [pow_mul, h] at hf
  exact (by decide : (882 : ZMod 1181)^236 ≠ 1) hf

/-- The quadratic secant, once it is a fifth power, yields a point on a fixed genus-two curve. -/
theorem fifth_secant_genus_two {K : Type*} [Field K] [CharZero K]
    {u w a b v z : K} (hv : v ≠ 0)
    (hd : 3*z^5 = u^2+u*w+w^2) (hc : u^3-w^3 = v^5*(b-a)) :
    27*((z^5*(u+w))/v^5)^2 = 108*(z^3/v^2)^5-(b-a)^2 := by
  have h : 3*z^5*(u-w) = v^5*(b-a) := by rw [hd, ← hc]; ring
  have h₀ : 27*z^10*(u+w)^2 = 108*z^15-(v^5*(b-a))^2 := by
    rw [← h]
    linear_combination -36*z^10*hd
  calc
    _ = 27*z^10*(u+w)^2/v^10 := by ring
    _ = (108*z^15-(v^5*(b-a))^2)/v^10 := by rw [h₀]
    _ = _ := by field_simp [hv]

theorem tame_nonic_residue :
    ∀ η : ZMod 25, -(11^6)+2^11*3^6*η=0 ↔ η=8 := by decide

def firstSum {R : Type*} [CommRing R] (r : R) :=
  1+r+r^2+r^3+r^4+r^5+r^6+r^7+r^8+r^9+r^10

def secondSum {R : Type*} [CommRing R] (r : R) := 1+r+r^2+r^3+r^4+r^5

def quartic {R : Type*} [CommRing R] (y : R) := 25*y^4+64*y^3+6*y^2-52*y-7

/-- The same cubic in the ordinate passes through all five cyclotomic boundary points. -/
theorem cyclotomic_boundary_divisor {R : Type*} [CommRing R] (y : R) :
    (11*(y+2)*(y^2-1))^2 + 11*(y^2-4)*quartic y =
      396*(y+2)*(y^5+y^4-4*y^3-3*y^2+3*y+1) := by
  unfold quartic
  ring

/-- The irreducible quadratic divisor used in the minus-eleven twist descent. -/
theorem minus_eleven_twist_divisor {R : Type*} [CommRing R] (y : R)
    (hy : y^2+y-1=0) :
    (11*(2*y+1)*(y+3))^2 = 121*(y^2-4)*quartic y := by
  unfold quartic
  linear_combination -(3025*y^4+4719*y^3-13552*y^2-22385*y-2299)*hy

theorem opposite_fibre_roots {L : Type*} [Field L] [CharZero L] {u c b : L}
    (hu : u ≠ 0) (hp : fibre c u = 25*b) (hm : fibre c (-u) = 25*b) :
    u^10 = -11*c^2 ∧ 25*b = -11*c*u^6 := by
  unfold fibre at hp hm
  constructor
  · apply (mul_left_cancel₀ hu)
    linear_combination (hp - hm) / 6
  · linear_combination -(hp + hm) / 2

theorem opposite_fibre_parameter {R : Type*} [CommRing R] {u c b : R}
    (hu : u^10 = -11*c^2) (hb : 25*b = -11*c*u^6) :
    25^5*b^5 = 11^8*c^11 := by
  calc
    25^5*b^5 = (25*b)^5 := by ring
    _ = (-11*c*u^6)^5 := by rw [hb]
    _ = (-11*c)^5*(u^10)^3 := by ring
    _ = 11^8*c^11 := by rw [hu]; ring

theorem exceptional_nonic_no_root : ∀ t : ZMod 13,
    t^9+3*t^8+7*t^7+5*t^6+12*t^5+8*t^4+6*t^3+11*t^2+t+6 ≠ 0 := by decide

theorem divided_difference {R : Type*} [CommRing R] (r c u : R) :
    fibre c (r*u)-fibre c u =
      u*(r-1)*(3*(u^5)^2*firstSum r-11*c*u^5*secondSum r+33*c^2) := by
  unfold fibre firstSum secondSum
  ring

theorem quadratic_discriminant {L : Type*} [Field L] {r : L} (hr : r≠0) :
    121*(secondSum r)^2-396*firstSum r =
      -11*(r-1)^2*r^4*quartic (r+1/r) := by
  unfold firstSum secondSum quartic
  field_simp
  ring

/-- Clearing the ordinate using the secant relation extends its formula to `c = 0`. -/
theorem secant_ordinate_numerator {L : Type*} [Field L] {r c u : L}
    (hu : u ≠ 0) (hr : r ≠ 1) (eq : fibre c (r*u) = fibre c u) :
    (6*firstSum r*u^5 - 11*c*secondSum r)*u^5 =
      c*(11*secondSum r*u^5 - 66*c) := by
  have hz := (divided_difference r c u).symm.trans (sub_eq_zero.mpr eq)
  have hq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hr))
  linear_combination 2*hq

/-- The eleven-root expansion at 3 uses a unit derivative in the root coordinate. -/
theorem cubic_place_derivative {R : Type*} [CommRing R] (u t : R) :
    11*u^10 - 66*t*u^5 + 99*t^2 = 11*(u^5-3*t)^2 := by ring

/-- On a nonzero fibre, an ordered pair of distinct roots gives a point
on the untwisted ordered-pair quartic. -/
theorem pair_point {L : Type*} [Field L] {r c u : L}
    (hu : u≠0) (hr : r≠0) (hd : r≠1) (hc : c≠0)
    (eq : fibre c (r*u)=fibre c u) :
    let s := (6*firstSum r*u^5-11*c*secondSum r)/(c*(r-1)*r^2)
    s^2 = -11*quartic (r+1/r) := by
  dsimp only
  have hz := (divided_difference r c u).symm.trans (sub_eq_zero.mpr eq)
  have hq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hd))
  have h := quadratic_discriminant hr
  let f := quartic (r+1/r)
  change _ = -11*(r-1)^2*r^4*f at h
  change _ = -11*f
  field_simp [hc,hr,sub_ne_zero.mpr hd]
  linear_combination 12*firstSum r*hq+c^2*h

/-- Swapping the two roots negates this numerator after normalization. -/
theorem swap_point {L : Type*} [Field L] {r c u : L}
    (hr : r≠0) (hd : r≠1) (hc : c≠0) :
    (6*firstSum (1/r)*(r*u)^5-11*c*secondSum (1/r)) /
        (c*(1/r-1)*(1/r)^2) =
      -(6*firstSum r*u^5-11*c*secondSum r)/(c*(r-1)*r^2) := by
  have hn : 1/r-1≠0 := by
    intro h
    have e := (div_eq_iff hr).mp (sub_eq_zero.mp h)
    exact hd (by simpa using e.symm)
  unfold firstSum secondSum
  field_simp [hr,hc,hn,sub_ne_zero.mpr hd,sub_ne_zero.mpr (Ne.symm hd)]
  ring

theorem genus_two_point {L : Type*} [Field L] {r s : L}
    (hr : r≠0) (hs : s^2= -11*quartic (r+1/r)) :
    ((r-1/r)*s)^2= -11*((r+1/r)^2-4)*quartic (r+1/r) := by
  rw [mul_pow,hs]
  field_simp
  ring

theorem quintic_coordinates {L : Type*} [Field L] {x : L} (hx : x≠1) :
    let y := 2*(x+1)/(x-1)
    (-11*(y^2-4)*quartic y)*(x-1)^6 =
      16*(-11*x*(825*x^4+2860*x^3+2310*x^2+396*x+9)) := by
  dsimp [quartic]
  field_simp [sub_ne_zero.mpr hx]
  ring

/-- In an unramified quadratic residue lift choose a trace-zero generator
e with e^2=d. Every lift of m*e has the form m*e+5(h+j*e).
The two coordinates below are those of (y^2+11)^5 modulo 25. -/
private def fifthReal {R : Type*} [CommRing R] (A B d : R) :=
  A^5+10*A^3*B^2*d+5*A*B^4*d^2

private def fifthImag {R : Type*} [CommRing R] (A B d : R) :=
  5*A^4*B+10*A^2*B^3*d+B^5*d^2

private theorem fifth_lift (t s : ZMod 25) : (t+5*s)^5=t^5 := by
  calc _ = t^5+25*(s*t^4+10*s^2*t^3+50*s^3*t^2+125*s^4*t+125*s^5) := by ring
       _ = _ := by simp [show (25:ZMod 25)=0 by decide]

theorem quadratic_lift_antitrace (h j m d : ZMod 25) :
    let a := 5*h
    let b := m+5*j
    let A := a^2+d*b^2+11
    let B := 2*a*b
    (5*a-11)*fifthImag A B d+5*b*fifthReal A B d =
      5*m*(d*m^2+11)^5 := by
  dsimp only
  let t := d*m^2+11
  let e := 5*h^2+d*(2*m*j+5*j^2)
  let g := 2*h*(m+5*j)
  have hA : (5*h)^2+d*(m+5*j)^2+11=t+5*e := by dsimp [t,e]; ring
  have hB : 2*(5*h)*(m+5*j)=5*g := by dsimp [g]; ring
  have z : (5:ZMod 25)*5=0 := by decide
  have z2 : (5*g)^2=0 := by rw [mul_pow]; simp [show (5:ZMod 25)^2=0 by decide]
  have z3 : (5*g)^3=0 := by rw [pow_succ,z2,zero_mul]
  have z4 : (5*g)^4=0 := by rw [pow_succ,z3,zero_mul]
  have z5 : (5*g)^5=0 := by rw [pow_succ,z4,zero_mul]
  have hlin : ∀ A : ZMod 25, 5*A*(5*g)=0 := by
    intro A
    calc 5*A*(5*g)=(5*5)*(A*g) := by ring
         _ = 0 := by rw [z,zero_mul]
  have hb : 5*(m+5*j)=5*m := by
    calc 5*(m+5*j)=5*m+(5*5)*j := by ring
         _ = 5*m := by rw [z,zero_mul,add_zero]
  rw [hA,hB]
  unfold fifthImag fifthReal
  rw [z2,z3,z4,z5,fifth_lift,hlin,hb]
  simp [t]

theorem five_lift_nonsquare_cases : ∀ d m : ZMod 25,
    ((d:ZMod 25)=3 ∧ m=1 ∨ d=3 ∧ m= -1 ∨ d=7 ∧ m=1 ∨ d=7 ∧ m= -1) →
    5*m*(d*m^2+11)^5≠0 := by decide

def centreTail {R : Type*} [CommRing R] (h : R) : R :=
  275+825*h+1320*h^2+1375*h^3+990*h^4+495*h^5+165*h^6+33*h^7+3*h^8

theorem scaled_triple_fibre {R : Type*} [CommRing R] (q z m : R) :
    fibre 1 (1+q*z)-25*(1+q^3*m)=
      q^3*(z^3*centreTail (q*z)-25*m) := by
  unfold fibre centreTail
  ring

theorem scaled_pair_numerator {R : Type*} [CommRing R] (h a b l θ : R) :
    l*((1+2*h*a)+(1+2*h*b))^2 - θ*((1+2*h*a)-(1+2*h*b))^2 =
      4*(l*(1+h*(a+b))^2-θ*h^2*(a-b)^2) := by ring

theorem seven_fiftyfive : ∀ c w : ZMod 7,
    55*c^11*w^3= -1 → c=1 ∨ c= -1 := by decide

theorem thirteen_inert : ∀ c : ZMod 13, c≠0 →
    (¬∃ w : ZMod 13, 55*c^11*w^3= -1) → c^4≠3 := by decide

theorem thirteen_four : ∀ a s : ZMod 13, s≠0 →
    a^3+(4*s^11)^5=(s^5)^11 → (s^5)^4=9 := by decide

theorem thirteen_seven : ∀ a s : ZMod 13, s≠0 →
    a^3+(7*s^11)^5=(s^5)^11 → (s^5)^4=3 := by decide

def ratioTrace {L : Type*} [Field L] (r : L) := r + r⁻¹

theorem three_ratios {L : Type*} [Field L] {r t : L} (hr : r ≠ 0) (ht : t ≠ 0) :
    (ratioTrace r)^2 + (ratioTrace t)^2 + (ratioTrace (r*t))^2 =
      ratioTrace r * ratioTrace t * ratioTrace (r*t) + 4 := by
  unfold ratioTrace
  field_simp [hr, ht]
  ring

theorem markoff_value {R : Type*} [CommRing R] {r s t : R}
    (h : r^2+s^2+t^2 = r*s*t+4) :
    (-2-r)*(-2-s)*(-2-t) = -(r+s+t+2)^2 := by
  linear_combination h

theorem elliptic_short_forward {L : Type*} [Field L] [CharZero L] {u w : L}
    (hu : u ≠ 0) (hw : w^2 = 33*quartic (2+u)) :
    let X := (330*(w+165)+50820*u)/u^2
    let Y := ((X^2-108900*825)*u-50820*X-54450*8712)/330
    Y^2 = (X+10890)^3-2874960*(X+10890)+1739350800 := by
  dsimp only
  let X := (330*(w+165)+50820*u)/u^2
  have hX : X*u^2=330*(w+165)+50820*u := by dsimp [X]; field_simp
  have hW : (X*u^2-50820*u-54450)^2=108900*(33*quartic (2+u)) := by
    rw [hX]
    linear_combination 108900*hw
  have hQ : (X^2-108900*825)*u^2-
      2*(50820*X+54450*8712)*u+
      50820^2-108900*(X+32670)=0 := by
    apply (mul_eq_zero.mp (show u^2*((X^2-108900*825)*u^2-
      2*(50820*X+54450*8712)*u+50820^2-108900*(X+32670))=0 by
        unfold quartic at hW
        linear_combination hW)).resolve_left (pow_ne_zero _ hu)
  change (((X^2-108900*825)*u-50820*X-54450*8712)/330)^2 =
    (X+10890)^3-2874960*(X+10890)+1739350800
  field_simp
  linear_combination (X^2-108900*825)*hQ

theorem sum_pair_offsets {R : Type*} [CommRing R] (s t v : R) :
    (3+s)*(3+2*s+t)-9*(1+s+t+v) = 2*s^2+s*t-6*t-9*v := by ring

theorem centre_factor_first_terms {R : Type*} [CommRing R] (z : R) :
    (1-3*z)*centreTail z =
      275-z^2*(1155+2585*z+3135*z^2+2475*z^3+
        1320*z^4+462*z^5+96*z^6+9*z^7) := by
  unfold centreTail
  ring

/-- The polynomial identity giving the pullback of dx/(2Y) as -dh/(2w). -/
theorem short_differential {R : Type*} [CommRing R] (h w : R)
    (hw : w^2=27225+50820*h+32670*h^2+8712*h^3+825*h^4) :
    let N := 330*(w+165)+50820*h
    let D := 50820+65340*h+26136*h^2+3300*h^3
    165*(330*h*D+2*w*(50820*h-2*N))+
      N^2-108900*825*h^4-50820*N*h-54450*8712*h^3 = 0 := by
  dsimp
  linear_combination -108900*hw

theorem mixed_trace_residues : ∀ e : ZMod 3, e ≠ 0 →
    -e*(2*e-1) = 0 ∨ -e*(2*e-1) = 2 := by decide

theorem dyadic_integrand {R : Type*} [CommRing R] (H : R) :
    33 * quartic (2+2*H) = 165^2 + 8*H*(12705+16335*H+8712*H^2+1650*H^3) := by
  unfold quartic
  ring

theorem reciprocal_pair_numerator {L : Type*} [Field L] {u v c : L}
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v) (hc : c ≠ 0) :
    let r := u/v
    let h := r+1/r-2
    ((6*firstSum r*v^5-11*c*secondSum r)/(c*(r-1)*r^2))/h^2 =
      (6*(u^10+u^9*v+u^8*v^2+u^7*v^3+u^6*v^4+u^5*v^5+
          u^4*v^6+u^3*v^7+u^2*v^8+u*v^9+v^10)-
       11*c*(u^5+u^4*v+u^3*v^2+u^2*v^3+u*v^4+v^5))/(c*(u-v)^5) := by
  dsimp only
  have hh : u/v+1/(u/v)-2=(u-v)^2/(u*v) := by field_simp; ring
  rw [hh, show u/v-1=(u-v)/v by field_simp]
  unfold firstSum secondSum
  field_simp [hu,hv,hc,sub_ne_zero.mpr hd]
  ring

theorem trace_classes_disjoint : ∀ k : ZMod 9,
    (k=2 ∨ k=8) → ¬(k=0 ∨ k=6 ∨ k=1 ∨ k=5) := by decide

def thirdPreimage {R : Type*} [CommRing R] (x : R) : R :=
  let a : R := -2874960
  let b : R := 1739350800
  let d := 3*x^4+6*a*x^2+12*b*x-a^2
  let g := x^6+5*a*x^4+20*b*x^3-5*a^2*x^2-4*a*b*x-8*b^2-a^3
  (x-1936)*d^2 - 8*(x^3+a*x+b)*g

theorem preimage_integral {R : Type*} [CommRing R] (x : R) :
    ∃ z : R, thirdPreimage x = 3^0*(x^9+3*z) := by
  refine ⟨-42046010456208728506859520000
      +149284759904295613931520000*x
      -235134359034329677824000*x^2
      +227945708280525312000*x^3
      -120013535423232000*x^4
      +1836754444800*x^5
      +11131845120*x^6
      +11499840*x^7
      -5808*x^8, ?_⟩
  unfold thirdPreimage
  ring

theorem preimage_first {R : Type*} [CommRing R] (x : R) :
    ∃ z : R, thirdPreimage (3*x) = 3^9*(x^9+2+3*z) := by
  refine ⟨-2136158637210218386773334
      +22753354656957112320000*x
      -107514567459684352000*x^2
      +312682727408128000*x^3
      -493882861824000*x^4
      +22675980800*x^5
      +412290560*x^6
      +1277760*x^7
      -1936*x^8, ?_⟩
  unfold thirdPreimage
  ring

theorem preimage_last {R : Type*} [CommRing R] (x : R) :
    ∃ z : R, thirdPreimage (3+9*x) = 3^14*(2+3*z) := by
  refine ⟨-8697582242517914909277
      +278262488824745472595*x
      -3947388234876295068*x^2
      +34523047890118268*x^3
      -164587750991826*x^4
      +25176448746*x^5
      +1263542100*x^6
      +11360556*x^7
      -52191*x^8
      +27*x^9, ?_⟩
  unfold thirdPreimage
  ring

#print axioms preimage_integral
#print axioms real_root_pair_conic
#print axioms cyclic_pairing_kernel
#print axioms unordered_conic_trace
#print axioms unordered_conic_norm
#print axioms two_halves_trace_edge
#print axioms two_halves_parity
#print axioms preimage_first
#print axioms preimage_last
#print axioms pair_point
#print axioms cyclotomic_boundary_divisor
#print axioms minus_eleven_twist_divisor
#print axioms opposite_fibre_roots
#print axioms opposite_fibre_parameter
#print axioms exceptional_nonic_no_root
#print axioms secant_ordinate_numerator
#print axioms cubic_place_derivative
#print axioms swap_point
#print axioms genus_two_point
#print axioms quintic_coordinates
#print axioms quadratic_lift_antitrace
#print axioms five_lift_nonsquare_cases
#print axioms scaled_triple_fibre
#print axioms scaled_pair_numerator
#print axioms seven_fiftyfive
#print axioms thirteen_four
#print axioms thirteen_seven
#print axioms three_ratios
#print axioms markoff_value
#print axioms elliptic_short_forward
#print axioms short_differential
#print axioms sum_pair_offsets
#print axioms mixed_trace_residues
#print axioms dyadic_integrand
#print axioms reciprocal_pair_numerator
#print axioms trace_classes_disjoint
#print axioms quintic_secant_norm_obstruction
#print axioms fifth_secant_genus_two
end Beal3511Elliptic
