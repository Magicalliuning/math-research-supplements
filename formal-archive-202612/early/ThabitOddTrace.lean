import ThabitEvenTrace

/-! A common Lucas seed from the power of two dividing `n+1`, for the odd admissible exponents. -/
namespace ThabitOddTrace
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)
open ThabitLucas (traceTest)

def twoPart (n : ℕ) : ℕ := 2^padicValNat 2 (n+1)

def seed (n : ℕ) : ℕ := 4*2^(twoPart n)+2

private theorem reduce_exp {a k d : ℕ} (h : a^k ≡ 1 [MOD d]) (t : ℕ) :
    a^t ≡ a^(t%k) [MOD d] := by
  conv_lhs => rw [← Nat.mod_add_div t k,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using (h.pow (t/k)).mul_left (a^(t%k))

private theorem neg_character {A M k : ℕ} {c : ℤ} (hA : A%4=1) (ho : Odd M) (hk : Odd k)
    (hc : J(c | A)=1) (he : c*(M:ℤ) ≡ -(k:ℤ) [ZMOD A]) (hres : J((A:ℤ) | k)= -1) :
    J((A:ℤ) | M)= -1 := by
  have ao : Odd A := Nat.odd_iff.mpr (by omega)
  have neg := jacobiSym.mod_right (-1) ao
  change J(-1 | A)=J(-1 | A%4) at neg
  rw [hA] at neg; norm_num at neg
  have sym := jacobiSym.mod_left' he
  rw [show -(k:ℤ)=(-1)*(k:ℤ) by ring,jacobiSym.mul_left,jacobiSym.mul_left,hc,neg,
    one_mul,one_mul,←jacobiSym.quadratic_reciprocity_one_mod_four hA hk,hres] at sym
  exact (jacobiSym.quadratic_reciprocity_one_mod_four hA ho).trans sym

private theorem member_eight {e : ℕ} (he : 3≤e) : thabitNumber e % 8=7 := by
  have := Nat.pow_dvd_pow 2 he
  change 8 ∣ (2:ℕ)^e at this
  unfold thabitNumber; have := Nat.two_pow_pos e; omega

private theorem shape {n : ℕ} (h4 : n%4=3) :
    let m := twoPart n
    let t := (n+1).divMaxPow 2
    t*m=n+1 ∧ Odd t ∧ 4∣m ∧ 4 ≤ m := by
  let a := padicValNat 2 (n+1)
  let m := twoPart n
  let t := (n+1).divMaxPow 2
  have fac : t*m=n+1 := Nat.divMaxPow_mul_pow_padicValNat 2 (n+1)
  have nod : ¬2∣t := Nat.not_dvd_divMaxPow (by decide) (by omega)
  have oddT : Odd t := Nat.odd_iff.mpr (by omega)
  have a2 : 2≤a := by
    by_contra! h
    rcases (show a=0 ∨ a=1 by omega) with u|u <;> change t*2^a=n+1 at fac <;> rw [u] at fac <;> norm_num at fac <;> omega
  have md : 4∣m := Nat.pow_dvd_pow 2 a2
  have m4 : 4 ≤ m := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a2
  exact ⟨fac,oddT,md,m4⟩

private theorem four_of_eight {x : ℕ} (h : x%8=1) : x%4=1 := by omega

private theorem odd_of_seven {x : ℕ} (h : x%8=7) : Odd x := Nat.odd_iff.mpr (by omega)

private theorem residues {m a : ℕ} (hma : m=2^a) (md : 4∣m) (m4 : 4 ≤ m) :
    let A : ℕ := 2^m+1
    A%4=1 ∧ Odd A ∧ J((A:ℤ) | 7)= -1 ∧ J((A:ℤ) | 5)= -1 ∧ J(2 | A)=1 := by
  let A : ℕ := 2^m+1
  have A8 : A%8=1 := by
    have d : 8∣(2:ℕ)^m := Nat.pow_dvd_pow 2 (by omega : 3 ≤ m)
    dsimp only [A]; omega
  have Ao : Odd A := Nat.odd_iff.mpr (by omega)
  have A5 : A%5=2 := by
    have c := reduce_exp (by decide : (2:ℕ)^4 ≡ 1 [MOD 5]) m
    rw [Nat.mod_eq_zero_of_dvd md,pow_zero] at c
    change 2^m%5=1 at c; dsimp only [A]; omega
  have m3 : m%3=1 ∨ m%3=2 := by
    have c := reduce_exp (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]) a
    change 2^a%3=2^(a%2)%3 at c
    rw [←hma] at c
    rcases (show a%2=0 ∨ a%2=1 by omega) with u|u <;> rw [u] at c <;> norm_num at c <;> omega
  have A7 : A%7=3 ∨ A%7=5 := by
    have c := reduce_exp (by decide : (2:ℕ)^3 ≡ 1 [MOD 7]) m
    change 2^m%7=2^(m%3)%7 at c
    rcases m3 with u|u <;> rw [u] at c <;> norm_num at c <;> dsimp only [A] <;> omega
  have at7 : J((A:ℤ) | 7)= -1 := by
    have h := jacobiSym.mod_left (A:ℤ) 7
    rw [h]; change J((A:ℤ)%7 | 7)= -1
    change J((A:ℤ)%(7:ℕ) | 7)= -1; rw [←Int.natCast_mod]; rcases A7 with h|h <;> rw [h] <;> norm_num
  have at5 : J((A:ℤ) | 5)= -1 := by
    have h := jacobiSym.mod_left (A:ℤ) 5
    rw [h]; change J((A:ℤ)%5 | 5)= -1
    change J((A:ℤ)%(5:ℕ) | 5)= -1; rw [←Int.natCast_mod,A5]; norm_num
  have h2 : J(2 | A)=1 := by
    rw [jacobiSym.mod_right 2 Ao]; change J(2 | A%8)=1; rw [A8]; norm_num
  exact ⟨four_of_eight A8,Ao,at7,at5,h2⟩

/-- The Fermat number `2^m+1`, with `m` the two-part of `n+1`, is a Jacobi
nonresidue of both consecutive members for every `n = 3 mod 4`, `n ≥ 7`. -/
theorem fermat_characters {n : ℕ} (hn : 7≤n) (h4 : n%4=3) :
    let A : ℕ := 2^(twoPart n)+1
    J((A:ℤ) | thabitNumber (n-1))= -1 ∧ J((A:ℤ) | thabitNumber n)= -1 := by
  let a := padicValNat 2 (n+1)
  let m := twoPart n
  let t := (n+1).divMaxPow 2
  let A : ℕ := 2^m+1
  obtain ⟨fac,oddT,md,m4⟩ := shape h4
  change t*m=n+1 at fac
  obtain ⟨A4,Ao,at7,at5,h2⟩ := residues (m:=m) (a:=a) rfl md m4
  have base : (2:ℤ)^m ≡ -1 [ZMOD A] := by
    apply Int.modEq_iff_dvd.mpr; refine ⟨-1,?_⟩; dsimp [A]; ring
  have neg := base.pow t
  rw [←pow_mul, Nat.mul_comm m t,fac,oddT.neg_one_pow] at neg
  have castK (e : ℕ) : (thabitNumber e:ℤ)=3*(2:ℤ)^e-1 := by
    have pos := Nat.two_pow_pos e; simp [thabitNumber,Nat.cast_sub (show 1≤3*2^e by omega)]
  have cp : 4*(thabitNumber (n-1):ℤ) ≡ -7 [ZMOD A] := by
    have h := (neg.mul_left 3).sub_right 4
    rw [show n+1=(n-1)+2 by omega,pow_add] at h
    convert h using 1 <;> (try rw [castK]) <;> ring
  have cq : 2*(thabitNumber n:ℤ) ≡ -5 [ZMOD A] := by
    have h := (neg.mul_left 3).sub_right 2
    rw [pow_succ] at h
    convert h using 1 <;> (try rw [castK]) <;> ring
  have P := member_eight (by omega : 3 ≤ n-1)
  have Q := member_eight (by omega : 3 ≤ n)
  exact ⟨neg_character A4 (odd_of_seven P) (by decide : Odd 7)
    (jacobiSym.at_four Ao) cp at7, neg_character A4 (odd_of_seven Q) (by decide : Odd 5) h2 cq at5⟩

/-- Both adjacent tests can use the same explicit initial value even on `n = 71 mod 72`. -/
theorem shared {n : ℕ} (hn : 7≤n) (h4 : n%4=3) :
    ThabitSmallSeeds.Admissible (seed n) (thabitNumber (n-1)) ∧
    ThabitSmallSeeds.Admissible (seed n) (thabitNumber n) := by
  have f := fermat_characters hn h4
  have good {e : ℕ} (he : 3≤e) (hf : J(((2^(twoPart n)+1:ℕ):ℤ) | thabitNumber e)= -1) :
      ThabitSmallSeeds.Admissible (seed n) (thabitNumber e) := by
    have em := member_eight he
    have odd : Odd (thabitNumber e) := Nat.odd_iff.mpr (by omega)
    have h2 : J(2 | thabitNumber e)=1 := by
      rw [jacobiSym.mod_right 2 odd]; change J(2 | thabitNumber e%8)=1; rw [em]; norm_num
    have plus : (seed n:ℤ)+2=4*((2^(twoPart n)+1:ℕ):ℤ) := by unfold seed; push_cast; ring
    have minus : (seed n:ℤ)-2=4*(2:ℤ)^(twoPart n) := by unfold seed; push_cast; ring
    change J((seed n:ℤ)+2 | thabitNumber e)= -1 ∧ J((seed n:ℤ)-2 | thabitNumber e)=1
    rw [plus,minus,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four odd,hf,jacobiSym.pow_left,h2,one_pow]; decide
  exact ⟨good (by omega) f.1,good (by omega) f.2⟩

theorem pair_iff {n : ℕ} (hn : 9≤n) (h4 : n%4=3) :
    let p := thabitNumber (n-1)
    let q := thabitNumber n
    (p.Prime ∧ q.Prime) ↔ traceTest n (seed n:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q] := by
  obtain ⟨a,b⟩ := shared (by omega : 7≤n) h4
  exact ThabitEvenTrace.pair_iff_of_admissible hn a b

/-- The surviving exponents have an explicit common initial value for their first two tests. -/
def pairSeed (n : ℕ) : ℕ := if n%4=0 then 3 else seed n

/-- The three prime conditions are decided by two terminal residues for all surviving classes. -/
theorem triple_iff {n : ℕ} (hn : 7<n) :
    let p := thabitNumber (n-1)
    let q := thabitNumber n
    let r := ThabitLucas.third n
    (p.Prime ∧ q.Prime ∧ r.Prime) ↔ 9≤n ∧ n%3≠0 ∧ (n%4=0 ∨ n%4=3) ∧
      traceTest n (pairSeed n:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q] ∧
      traceTest (2*n-1) (ThabitSmallSeeds.lastSeed n:ZMod r)=0 := by
  let p := thabitNumber (n-1)
  let q := thabitNumber n
  let r := ThabitLucas.third n
  have test (hn9 : 9≤n) (h3 : n%3≠0) (h4 : n%4=0 ∨ n%4=3) :
      (p.Prime ∧ q.Prime) ↔ traceTest n (pairSeed n:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q] := by
    rcases h4 with h|h
    · simpa only [pairSeed,if_pos h,Nat.cast_ofNat] using ThabitEvenTrace.pair_iff hn9 h3 h
    · simpa only [pairSeed,if_neg (show n%4≠0 by omega)] using pair_iff hn9 h
  have last (hn9 : 9≤n) (h3 : n%3≠0) (h4 : n%4=0 ∨ n%4=3) : r.Prime ↔
      traceTest (2*n-1) (ThabitSmallSeeds.lastSeed n:ZMod r)=0 := by
    have c := (ThabitSmallSeeds.characters hn9 h3 h4).2.2
    obtain ⟨hl,ho,hb⟩ := ThabitLucas.lucas_shape_bounds (by omega : 4≤2*n-1)
      (by decide : 1≤9) (by decide : 9≤9) (N:=r) rfl
    exact ⟨fun h => ThabitLucas.zero_of_prime h rfl (by omega) c.1 c.2,
      ThabitLucas.prime_of_zero hl ho (by omega) hb⟩
  constructor
  · rintro ⟨hp,hq,hr⟩
    obtain ⟨hn9,h3,h4,_⟩ := (ThabitSmallSeeds.triple_iff hn).mp ⟨hp,hq,hr⟩
    exact ⟨hn9,h3,h4,(test hn9 h3 h4).mp ⟨hp,hq⟩,(last hn9 h3 h4).mp hr⟩
  · rintro ⟨hn9,h3,h4,hpair,hr⟩
    obtain ⟨hp,hq⟩ := (test hn9 h3 h4).mpr hpair
    exact ⟨hp,hq,(last hn9 h3 h4).mpr hr⟩

/-- Explicit pair seeds at the two candidates in the verified frontier interval. -/
theorem frontier_pair_seeds : pairSeed 26139959=1026 ∧ pairSeed 26140324=3 := by decide +kernel

#print axioms triple_iff
#print axioms frontier_pair_seeds
#print axioms fermat_characters
#print axioms pair_iff
end ThabitOddTrace
