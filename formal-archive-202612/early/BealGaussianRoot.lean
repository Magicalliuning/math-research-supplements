import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BealGaussianCoordinate

namespace BealGaussianRoot

private theorem unit_four {a b : ℤ} (h : a^2+b^2=1) : (⟨a,b⟩ : GaussianInt)^4=1 := by
  have aa : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have bb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨amin,amax⟩ := aa
  obtain ⟨bmin,bmax⟩ := bb
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem associated_root {x y c n : ℕ} (cop : x.Coprime y) (oc : Odd c)
    (eqn : x^2+y^2=c^n) :
    ∃ d : GaussianInt, Associated (d^n) (⟨x,y⟩ : GaussianInt) := by
  let z : GaussianInt := ⟨x,y⟩
  have zn : z.norm=(c:ℤ)^n := by
    have h : (x:ℤ)^2+(y:ℤ)^2=(c:ℤ)^n := by exact_mod_cast eqn
    simpa [z,Zsqrtd.norm_def,pow_two] using h
  have add : z+star z=((2*x : ℕ):GaussianInt) := by
    ext <;> simp [z]
    ring
  have prod : z*star z=(c:GaussianInt)^n := by
    rw [← Zsqrtd.norm_eq_mul_conj,zn]
    push_cast
    rfl
  have cx : x.Coprime (c^n) := by
    rw [← eqn,pow_two x]
    exact (Nat.coprime_mul_left_add_right x _ x).mpr (cop.pow_right 2)
  have cc : (2*x).Coprime (c^n) := (Nat.coprime_two_left.mpr oc.pow).mul_left cx
  obtain ⟨a,b,hab⟩ := (cc.cast : IsCoprime ((2*x : ℕ) : GaussianInt) ((c^n : ℕ) : GaussianInt))
  have cz : IsCoprime z (star z) := by
    refine ⟨a+b*star z,a,?_⟩
    calc _ = a*(z+star z)+b*(z*star z) := by ring
         _ = 1 := by rw [add,prod]; simpa using hab
  exact exists_associated_pow_of_mul_eq_pow' cz prod

/-- A primitive square sum equal to any odd base to an odd power
has an exact Gaussian root with that base as its norm. -/
theorem root {x y c n : ℕ} (cop : x.Coprime y) (oc : Odd c) (hn : Odd n)
    (eqn : x^2+y^2=c^n) :
    ∃ w : GaussianInt, w^n=⟨x,y⟩ ∧ w.norm=(c : ℤ) := by
  let z : GaussianInt := ⟨x,y⟩
  have zn : z.norm=(c:ℤ)^n := by
    have h : (x:ℤ)^2+(y:ℤ)^2=(c:ℤ)^n := by exact_mod_cast eqn
    simpa [z,Zsqrtd.norm_def,pow_two] using h
  obtain ⟨d,u,du⟩ := associated_root cop oc eqn
  have un := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) (u:GaussianInt)).mpr u.isUnit
  have u4 : (u:GaussianInt)^4=1 := by
    apply unit_four (a := (u:GaussianInt).re) (b := (u:GaussianInt).im)
    simpa [Zsqrtd.norm_def,pow_two] using un
  have absorb : ((u:GaussianInt)^n)^n=(u:GaussianInt) := by
    obtain ⟨k,rfl⟩ := hn
    rw [← pow_mul,show (2*k+1)*(2*k+1)=4*(k*k+k)+1 by ring,pow_succ,pow_mul,u4,one_pow,one_mul]
  let w := d*(u:GaussianInt)^n
  have pw : w^n=z := by simpa only [w,mul_pow,absorb] using du
  refine ⟨w,pw,hn.pow_injective ?_⟩
  have h := congrArg (Zsqrtd.normMonoidHom (d := -1)) pw
  rw [map_pow] at h
  exact h.trans zn

private theorem real_divides (w : GaussianInt) {n : ℕ} (hn : Odd n) :
    w.re ∣ (w^n).re := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a*(w.re^2-w.im^2)-2*w.im*(w^(2*k+1)).im,?_⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,pow_two (a := w),
      Zsqrtd.re_mul,Zsqrtd.re_mul,Zsqrtd.im_mul,ha]
    ring

/-- No primality restriction on `c`. The odd square coordinate can
itself be any odd positive integer. -/
theorem height {x b c s n : ℕ} (ox : Odd x) (eb : Even b) (hb : 0<b)
    (cop : x.Coprime b) (oc : Odd c) (hn : Odd n) (eqn : x^2+(b^s)^2=c^n) :
    2^(2*s)<c := by
  obtain ⟨w,pw,nw⟩ := root (cop.pow_right s) oc hn eqn
  have r := real_divides w hn
  rw [pw] at r
  change w.re ∣ (x:ℤ) at r
  have oddx : Odd (x:ℤ) := by exact_mod_cast ox
  have oddr : Odd w.re := by
    rcases Int.even_or_odd w.re with h | h
    · obtain ⟨j,hj⟩ := h.trans_dvd r
      obtain ⟨i,hi⟩ := oddx
      omega
    · exact h
  have pair : w.re^2+w.im^2=(c:ℤ) := by simpa [Zsqrtd.norm_def,pow_two] using nw
  have eveni : Even w.im := by
    rcases Int.even_or_odd w.im with h | h
    · exact h
    · have evenSum : Even (w.re^2+w.im^2) := oddr.pow.add_odd h.pow
      rw [pair] at evenSum
      have oc' : Odd (c:ℤ) := by exact_mod_cast oc
      exact (Int.not_even_iff_odd.mpr oc' evenSum).elim
  apply BealGaussianCoordinate.height w oddr eveni hn eb hb
  · apply Nat.cast_injective (R := ℤ)
    simpa only [Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs] using pair
  · rw [pw]
    exact Int.natAbs_natCast _

#print axioms height

theorem original {a b c x y z : ℕ} (oa : Odd a) (eb : Even b) (hb : 0 < b)
    (cop : a.Coprime b) (ex : Even x) (ey : Even y) (hy : 0 < y) (oz : Odd z)
    (eqn : a^x+b^y=c^z) : 2^y<c := by
  have oc := (Nat.odd_pow_iff oz.pos.ne').mp
    (eqn ▸ (oa.pow (n := x)).add_even (eb.pow_of_ne_zero hy.ne'))
  obtain ⟨i,xi⟩ := ex
  obtain ⟨j,yj⟩ := ey
  have ax : a^x=(a^i)^2 := by rw [← pow_mul]; congr 1; omega
  have by' : b^y=(b^j)^2 := by rw [← pow_mul]; congr 1; omega
  rw [ax,by'] at eqn
  have h := height (oa.pow (n := i)) eb hb (cop.pow_left i) oc oz eqn
  simpa only [show y=2*j by omega] using h

#print axioms original

private theorem oriented {x y c n : ℕ} (cop : x.Coprime y) (oc : Odd c)
    (hn : 0<n) (eqn : x^2+y^2=c^n) :
    ∃ w : GaussianInt, Odd w.re ∧ Even w.im ∧ w.norm=(c:ℤ) ∧
      w^(n*4)=(⟨x,y⟩ : GaussianInt)^4 := by
  let z : GaussianInt := ⟨x,y⟩
  have zn : z.norm=(c:ℤ)^n := by
    have h : (x:ℤ)^2+(y:ℤ)^2=(c:ℤ)^n := by exact_mod_cast eqn
    simpa [z,Zsqrtd.norm_def,pow_two] using h
  obtain ⟨d,u,du⟩ := associated_root cop oc eqn
  have un := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) (u:GaussianInt)).mpr u.isUnit
  have normprod := congrArg (Zsqrtd.normMonoidHom (d := -1)) du
  rw [map_mul,map_pow] at normprod
  change d.norm^n*(u:GaussianInt).norm=z.norm at normprod
  rw [un,mul_one,zn] at normprod
  have dn := (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide) d) (Int.natCast_nonneg c) hn.ne').mp normprod
  have u4 : (u:GaussianInt)^4=1 := unit_four (a := (u:GaussianInt).re) (b := (u:GaussianInt).im)
    (by simpa [Zsqrtd.norm_def,pow_two] using un)
  have fourth : d^(n*4)=z^4 := by
    have h : (d^n*(u:GaussianInt))^4=z^4 := congrArg (fun t : GaussianInt => t^4) du
    rw [mul_pow,u4,mul_one] at h
    exact (pow_mul ..).trans h
  have oddSum : Odd (d.re^2+d.im^2) := by
    have co : Odd (c:ℤ) := by exact_mod_cast oc
    rw [← dn] at co
    simpa [Zsqrtd.norm_def,pow_two] using co
  rcases Int.even_or_odd d.re with er | or'
  · have oi : Odd d.im := by
      apply Int.not_even_iff_odd.mp
      intro ei
      exact (Int.not_even_iff_odd.mpr oddSum) ((er.pow_of_ne_zero (by decide : 2≠0)).add
        (ei.pow_of_ne_zero (by decide : 2≠0)))
    let i : GaussianInt := ⟨0,1⟩
    refine ⟨i*d,?_,?_,?_,?_⟩
    · simpa [i,Zsqrtd.re_mul] using oi.neg
    · simpa [i,Zsqrtd.im_mul] using er
    · rw [Zsqrtd.norm_mul,dn,show i.norm=1 by decide,one_mul]
    · rw [mul_pow,show i^(n*4)=1 by rw [Nat.mul_comm,pow_mul,show i^4=1 by decide,one_pow],one_mul]
      exact fourth
  · refine ⟨d,or',?_,dn,fourth⟩
    apply Int.not_odd_iff_even.mp
    intro oi
    exact (Int.not_even_iff_odd.mpr oddSum) (or'.pow.add_odd oi.pow)

/-- The two-adic valuation of the output exponent accounts for the whole
loss in the Gaussian height inequality, for every odd or even exponent. -/
theorem all_exponents {x b c s j : ℕ} (e : ℕ) (hj : Odd j)
    (eb : Even b) (hb : 0<b) (cop : x.Coprime b) (oc : Odd c)
    (eqn : x^2+(b^s)^2=c^(2^e*j)) : 2^(2*s)<2^(2*e)*c := by
  have hn : 0<2^e*j := Nat.mul_pos (by positivity) hj.pos
  obtain ⟨w,hr,hi,nw,fourth⟩ := oriented (cop.pow_right s) oc hn eqn
  obtain ⟨d,od,f⟩ := BealGaussianCoordinate.quotient_with_two_part w hr hi hj (e+2)
  have exp : 2^(e+2)*j=2^e*j*4 := by rw [pow_add]; ring
  rw [exp,fourth] at f
  push_cast at f
  let z : GaussianInt := ⟨x,b^s⟩
  have fourdiv : (4:ℤ)*(2:ℤ)^s ∣ (z^4).im := by
    obtain ⟨k,hk⟩ := pow_dvd_pow_of_dvd eb.two_dvd s
    have natc : (b:ℤ)^s=2^s*k := by exact_mod_cast hk
    refine ⟨(k:ℤ)*x*((x:ℤ)^2-((b:ℤ)^s)^2),?_⟩
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,pow_two (a := z),pow_two (a := z*z),
      Zsqrtd.im_mul,Zsqrtd.re_mul,z]
    rw [natc]; ring
  change _ ∣ ((⟨x,b^s⟩ : GaussianInt)^4).im at fourdiv
  rw [f,pow_add] at fourdiv
  have dz : (2:ℤ)^s ∣ 2^e*w.im*d := by
    obtain ⟨a,ha⟩ := fourdiv
    exact ⟨a,by nlinarith only [ha]⟩
  have div := Int.natAbs_dvd_natAbs.mpr dz
  simp only [Int.natAbs_mul,Int.natAbs_pow] at div
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (Int.natAbs_odd.mpr od).not_two_dvd_nat).pow_left s
  have wi : 0<w.im.natAbs := by
    by_contra! zero
    have w0 : w.im=0 := Int.natAbs_eq_zero.mp (by omega)
    -- In this case every power is real and so is the fourth power of z.
    -- It can be real for nonzero coordinates only on the two diagonals.
    rw [w0,mul_zero,zero_mul] at f
    have imag : (4:ℤ)*x*(b:ℤ)^s*((x:ℤ)^2-((b:ℤ)^s)^2)=0 := by
      convert f using 1
      simp only [show (4:ℕ)=2*2 by decide,pow_mul,pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul]
      ring
    have xp : 0<x := by
      by_contra! hx
      have x0 : x=0 := by omega
      rw [x0] at cop
      have beq := (Nat.coprime_zero_left b).mp cop
      rw [beq] at eb
      exact (by decide : ¬Even (1:ℕ)) eb
    have square : (x:ℤ)^2=((b:ℤ)^s)^2 := by
      rcases mul_eq_zero.mp imag with a | a
      · exact False.elim ((by positivity : (4:ℤ)*x*(b:ℤ)^s≠0) a)
      · exact sub_eq_zero.mp a
    have equal : x^2=(b^s)^2 := by exact_mod_cast square
    have sumEven : Even (c^(2^e*j)) := eqn ▸ ⟨x^2,by omega⟩
    exact (oc.pow.not_two_dvd_nat sumEven.two_dvd)
  have scale : 2^s ≤ 2^e*w.im.natAbs :=
    Nat.le_of_dvd (Nat.mul_pos (by positivity) wi) (cp.dvd_of_dvd_mul_right div)
  have pair : w.re.natAbs^2+w.im.natAbs^2=c := by
    have p : w.re^2+w.im^2=(c:ℤ) := by simpa [Zsqrtd.norm_def,pow_two] using nw
    apply Nat.cast_injective (R := ℤ)
    simpa only [Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs] using p
  have rp : 0<w.re.natAbs := Int.natAbs_pos.mpr (fun z => by simp [z] at hr)
  calc 2^(2*s) = (2^s)^2 := by rw [←pow_mul,Nat.mul_comm]
       _ ≤ (2^e*w.im.natAbs)^2 := Nat.pow_le_pow_left scale 2
       _ = 2^(2*e)*w.im.natAbs^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm e 2]
       _ < _ := Nat.mul_lt_mul_of_pos_left (by have := Nat.pow_pos (n := 2) rp; omega) (by positivity)

#print axioms all_exponents

theorem original_all {a b c x y j : ℕ} (e : ℕ) (hj : Odd j) (oa : Odd a) (eb : Even b)
    (hb : 0 < b) (cop : a.Coprime b) (ex : Even x) (ey : Even y) (hy : 0<y)
    (eqn : a^x+b^y=c^(2^e*j)) : 2^y<4^e*c := by
  have hn := Nat.mul_pos (Nat.pow_pos (n := e) (by decide : 0<2)) hj.pos
  have oc := (Nat.odd_pow_iff hn.ne').mp
    (eqn ▸ (oa.pow (n := x)).add_even (eb.pow_of_ne_zero hy.ne'))
  obtain ⟨i,xi⟩ := ex
  obtain ⟨k,yk⟩ := ey
  have ax : a^x=(a^i)^2 := by rw [← pow_mul]; congr 1; omega
  have by' : b^y=(b^k)^2 := by rw [← pow_mul]; congr 1; omega
  rw [ax,by'] at eqn
  have bnd := all_exponents e hj eb hb (cop.pow_left i) oc eqn
  rw [show y=2*k by omega,show (4:ℕ)=2^2 by decide,←pow_mul]
  exact bnd

#print axioms original_all

end BealGaussianRoot
