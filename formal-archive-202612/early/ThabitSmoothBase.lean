import ThabitJointCertificate
import ThabitPrefixFermat
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Powerset

/-! Small prime bases from distinct products of small primes. -/
namespace ThabitSmoothBase
open Finset

/-- Different products of `t` distinct small primes give different residues when
all these integer products are less than the modulus. -/
theorem base_from_subsets {r d Y t : ℕ} (hr : r.Prime) (hd : 0<d) (hY : Y^t<r)
    (hcount : d < (Nat.primeCounting Y).choose t) :
    ∃ a, a.Prime ∧ a ≤ Y ∧ (a:ZMod r)^d ≠ 1 := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  by_contra! allsmall
  let S := (Nat.primesLE Y).powersetCard t
  let roots := Polynomial.nthRootsFinset d (1:ZMod r)
  let value (s : Finset ℕ) := ∏ x ∈ s, x
  have size (s : ↥S) : value s < r := by
    obtain ⟨hsub,hs⟩ := mem_powersetCard.mp s.property
    have b : (∏ x ∈ s.val, x) ≤ ∏ _ ∈ s.val, Y := by
      gcongr with i hi
      exact Nat.le_of_mem_primesLE (hsub hi)
    simpa only [prod_const,hs] using b.trans_lt (by simpa only [prod_const,hs] using hY)
  let f (s : ↥S) : ↥roots := ⟨(value s:ℕ), by
    apply (Polynomial.mem_nthRootsFinset hd _).mpr
    dsimp only [value]; rw [Nat.cast_prod,←prod_pow]
    apply prod_eq_one
    intro i hi
    have h := Nat.mem_primesLE.mp ((mem_powersetCard.mp s.property).1 hi)
    exact allsmall i h.2 h.1⟩
  have recovers (s v : ↥S) (he : value s = value v) : s.val ⊆ v.val := by
    intro i hi
    have hip := Nat.prime_of_mem_primesLE ((mem_powersetCard.mp s.property).1 hi)
    have hdiv : i ∣ value v := he ▸ (Finset.dvd_prod_of_mem (fun i : ℕ => i) hi : i ∣ value s)
    obtain ⟨j,hj,hij⟩ := (hip.prime.dvd_finsetProd_iff (fun x:ℕ => x)).mp hdiv
    rwa [(Nat.prime_dvd_prime_iff_eq hip (Nat.prime_of_mem_primesLE ((mem_powersetCard.mp v.property).1 hj))).mp hij]
  have inj : Function.Injective f := by
    intro s v he
    have eq := congrArg (fun a : ↥roots => a.val.val) he
    change ((value s:ℕ):ZMod r).val = ((value v:ℕ):ZMod r).val at eq
    rw [ZMod.val_natCast_of_lt (size s),ZMod.val_natCast_of_lt (size v)] at eq
    exact Subtype.ext (Finset.Subset.antisymm (recovers s v eq) (recovers v s eq.symm))
  have low : S.card ≤ roots.card := by simpa using Fintype.card_le_of_injective f inj
  have high : roots.card ≤ d := by
    dsimp only [roots]; rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  exact (not_lt_of_ge (low.trans high)) (by simpa [S,Nat.primesLE_card_eq_primeCounting] using hcount)

private theorem prime_count_dyadic (h : ℕ) :
    2^h ≤ h+1+h*Nat.primeCounting (2^h) := by
  let N := 2^h
  have hn : 0<N := Nat.two_pow_pos _
  have lcm : Nat.lcmUpto N ≤ N^(Nat.primeCounting N) := by
    rw [Nat.lcmUpto_eq_prod_pow_log,←Nat.primesLE_card_eq_primeCounting,←Finset.prod_const]
    gcongr with i _
    exact Nat.pow_log_le_self _ hn.ne'
  have slope : N+1 ≤ 2^(h+1) := by dsimp only [N]; rw [pow_succ]; omega
  have bound := (Chebyshev.two_pow_le_mul_lcmUpto N).trans (Nat.mul_le_mul slope lcm)
  change 2^N ≤ 2^(h+1)*(2^h)^Nat.primeCounting N at bound
  rw [←pow_mul,←pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp bound

private theorem choose_lower {c t m : ℕ} (ht : 0<t) (hm : (c+1)*t ≤ m) :
    c^t ≤ m.choose t := by
  have hp : 0<t^t := pow_pos ht _
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc
    t^t*c^t = (t*c)^t := (mul_pow ..).symm
    _ ≤ (m+1-t)^t := Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul,Nat.mul_comm c t] at hm; omega) _
    _ ≤ m.descFactorial t := m.pow_sub_le_descFactorial t
    _ = t.factorial*m.choose t := Nat.descFactorial_eq_factorial_mul_choose ..
    _ ≤ t^t*m.choose t := Nat.mul_le_mul_right _ (Nat.factorial_le_pow t)

private theorem log_room {j : ℕ} (hj : 14 ≤ j) : (j+4)*(j+8) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; nlinarith

/-- For each exponent above the certified prefix, the third prime admits a
nontrivial base among the primes at most `256*n^2`. -/
theorem small_base {n : ℕ} (hn : 16384 ≤ n)
    (hr : (9*2^(2*n-1)-1).Prime) :
    let p := ThabitNumber.thabitNumber (n-1)
    let r := 9*2^(2*n-1)-1
    ∃ a, a.Prime ∧ a ≤ 256*n^2 ∧ (a:ZMod r)^(2*(p+2)) ≠ 1 := by
  let j := Nat.log 2 n
  let h := j+4
  let X := 2^h
  let Y := 2^(2*h)
  let t := n/h
  let m := Nat.primeCounting Y
  have hj : 14 ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hpos : 0<h := by dsimp [h]; omega
  have xj : 2^j ≤ n := Nat.pow_log_le_self _ (by omega)
  have hn2 : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have Xeq : X = 16*2^j := by dsimp only [X,h]; rw [pow_add]; ring
  have Xlow : 8*n ≤ X := by rw [pow_succ] at hn2; omega
  have Xup : X ≤ 16*n := by omega
  have Xpos : 0<X := Nat.two_pow_pos _
  have Yeq : Y = X^2 := by dsimp [Y,X]; rw [Nat.mul_comm 2 h,pow_mul]
  have room : h*(h+4) ≤ n := (log_room hj).trans xj
  have tlo : h+4 ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using room)
  have ht : h*t ≤ n := by simpa [Nat.mul_comm] using Nat.div_mul_le_self n h
  have remn : n < h*t+h := by
    have e := Nat.mod_add_div n h; have u := Nat.mod_lt n hpos; dsimp only [t]; omega
  have positive : 0<t := by omega
  have hlen : h ≤ n := by nlinarith [room]
  have hc : (2*X+1)*t ≤ m := by
    have est := prime_count_dyadic (2*h)
    change Y ≤ 2*h+1+2*h*m at est
    rw [Yeq] at est
    by_contra! small
    have up := Nat.mul_le_mul_left (2*h) (Nat.succ_le_of_lt small)
    have s1 := Nat.mul_le_mul_left (2*X+1) ht
    have s2 := Nat.mul_le_mul_left X Xlow
    nlinarith only [est,up,s1,s2,Xlow,hlen,Xpos,hpos,hn]
  have choices := choose_lower positive hc
  let p := ThabitNumber.thabitNumber (n-1)
  let d := 2*(p+2)
  let r := 9*2^(2*n-1)-1
  have dpos : 0<d := by dsimp [d]; omega
  have sh : d < 2^(n+3) := by
    dsimp only [d,p,ThabitNumber.thabitNumber]
    rw [pow_add]; have u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.sub_le n 1)
    have v : 2^1 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at *; omega
  have expcount : n+3 ≤ (h+1)*t := by rw [Nat.add_mul,one_mul]; omega
  have count : d < m.choose t := by
    apply sh.trans_le
    apply (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) expcount).trans
    rw [pow_mul,pow_succ]; simpa [X,Nat.mul_comm] using choices
  have big : Y^t < r := by
    change (2^(2*h))^t < 9*2^(2*n-1)-1
    rw [←pow_mul]
    have small := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2*h*t ≤ 2*n by nlinarith only [ht])
    have plus : 2^(2*n) = 2^(2*n-1)*2 := by conv_lhs => rw [show 2*n=2*n-1+1 by omega,pow_succ]
    have := Nat.two_pow_pos (2*n-1); omega
  obtain ⟨a,ha,hy,hw⟩ := base_from_subsets hr dpos big count
  refine ⟨a,ha,hy.trans ?_,hw⟩
  rw [Yeq]; nlinarith only [Nat.pow_le_pow_left Xup 2]

private theorem quadratic_le_pow {n : ℕ} (hn : 32≤n) : 256*n^2 ≤ 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have he : n.succ-1 = (n-1)+1 := by omega
    rw [he,pow_succ (2:ℕ) (n-1)]; have hmul := Nat.mul_le_mul_left n (show 3≤n by omega)
    change 256*(n+1)^2 ≤ _; nlinarith only [ih,hmul,hn]

/-- Exact reduction of the upstream existence statement to a joint modular test
whose permitted prime bases are polynomial in the exponent. -/
theorem exists_iff_quadratic :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
        (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 32768, let p := ThabitNumber.thabitNumber (n-1)
        p.Prime ∧ ∃ a, a.Prime ∧ a ≤ 256*n^2 ∧ ThabitJointCertificate.modularTest p a := by
  have size (n : ℕ) (hn : 32768<n) :
      5 ≤ ThabitNumber.thabitNumber (n-1) ∧ 256*n^2 ≤ ThabitNumber.thabitNumber (n-1)+3 := by
    have h := quadratic_le_pow (show 32≤n by omega)
    have h' : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold ThabitNumber.thabitNumber; omega
  constructor
  · rintro ⟨n,hn,hp,hq,hr⟩
    have h := ThabitPrefixFermat.witness_gt_32768 hn ⟨hp,hq,hr⟩
    obtain ⟨a,ha,hsize,hw⟩ := small_base (n:=n) (by omega) hr
    obtain ⟨eqQ,eqR⟩ := ThabitJointCertificate.thabit_values n hn
    rw [eqR] at hw hr
    rw [eqQ] at hq
    exact ⟨n,h,hp,a,ha,hsize,ThabitJointCertificate.modularTest_of_escaping hp (size n h).1 hq hr ha.two_le (hsize.trans (size n h).2) hw⟩
  · rintro ⟨n,h,hp,a,ha,_,cert⟩
    have hn : 7<n := by omega
    exact ⟨n,hn,hp,(ThabitJointCertificate.thabit_shape n hn).mpr
      (ThabitJointCertificate.primes_of_modularTest hp (size n h).1 ha.pos cert)⟩

#print axioms small_base
#print axioms exists_iff_quadratic
end ThabitSmoothBase
