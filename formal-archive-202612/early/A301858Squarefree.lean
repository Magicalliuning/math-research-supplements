import A301858Prime

/-! The non-squarefree part of A301858.R1.H2. This is a constructive
special case of G. Pall's odd-square-divisor theorem (1933), also stated
as Theorem C by Grosswald, A. Calloway and J. Calloway (1959). -/
namespace A301858Squarefree
open A301858Prime

private theorem nat_binary {n : ℕ} (rep : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) :
    ∃ u v : ℕ, n=u^2+v^2 := by
  obtain ⟨u,v,h⟩ := rep
  refine ⟨u.natAbs,v.natAbs,?_⟩
  have cast : (n:ℤ)=(u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2 := by simpa using h
  exact_mod_cast cast

/-- Removing a nonzero square preserves representation as a sum of two squares. -/
theorem cancel_square {d s : ℕ} (hd : d≠0) (hs : s≠0)
    (rep : ∃ u v : ℕ, d^2*s=u^2+v^2) : ∃ u v : ℕ, s=u^2+v^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro r hr rm
  have prime := Nat.prime_of_mem_primeFactors hr
  let : Fact r.Prime := ⟨prime⟩
  have hp : r ∈ (d^2*s).primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _,mul_ne_zero (pow_ne_zero _ hd) hs⟩
  have hev := Nat.eq_sq_add_sq_iff.mp rep r hp rm
  rw [padicValNat.mul (pow_ne_zero 2 hd) hs,padicValNat.pow] at hev
  rw [Nat.even_iff] at hev ⊢
  omega

/-- Euler's integral quaternion rotation sends one sign of (a,b,0) to a
triple with no zero coordinates and multiplies its norm by q². -/
theorem rotate_odd_pair {q a b w x y z : ℤ}
    (norm : w^2+x^2+y^2+z^2=q) (qo : q%2=1) (ao : a%2=1) (bo : b%2=1)
    (pairL : 0 < w^2+z^2) (pairR : 0 < x^2+y^2) :
    PositiveThree (q^2*(a^2+b^2)) := by
  let A := w^2+x^2-y^2-z^2
  let B := 2*(x*y-w*z)
  let C := 2*(x*y+w*z)
  let D := w^2-x^2+y^2-z^2
  let E := 2*(x*z-w*y)
  let F := 2*(y*z+w*x)
  have epos : 0 < E^2+F^2 := by
    calc
      0 < 4*((w^2+z^2)*(x^2+y^2)) := by positivity
      _ = E^2+F^2 := by dsimp [E,F]; ring
  have Z : E*a+F*b≠0 ∨ E*a+F*(-b)≠0 := by
    by_contra! both
    have ea : E*a=0 := by nlinarith only [both.1,both.2]
    have fb : F*b=0 := by nlinarith only [both.1,both.2]
    have ez : E=0 := (mul_eq_zero.mp ea).resolve_right (by omega)
    have fz : F=0 := (mul_eq_zero.mp fb).resolve_right (by omega)
    simp [ez,fz] at epos
  have rotate (v : ℤ) (vo : v%2=1) (vs : v^2=b^2) (good : E*a+F*v≠0) :
      PositiveThree (q^2*(a^2+b^2)) := by
    refine ⟨A*a+B*v,C*a+D*v,E*a+F*v,?_,?_,good,?_⟩
    · have eq : A*a+B*v=q*a+2*((x*y-w*z)*v-(y^2+z^2)*a) := by
        dsimp [A,B]; rw [←norm]; ring
      have h : (q*a)%2=1 := by rw [Int.mul_emod,qo,ao]; decide
      omega
    · have eq : C*a+D*v=q*v+2*((x*y+w*z)*a-(x^2+z^2)*v) := by
        dsimp [C,D]; rw [←norm]; ring
      have h : (q*v)%2=1 := by rw [Int.mul_emod,qo,vo]; decide
      omega
    · rw [←vs,←norm]
      dsimp [A,B,C,D,E,F]
      ring
  exact Z.elim (rotate b bo rfl) (rotate (-b) (by omega) (by ring))

private theorem two_blocks {q : ℕ} (prime : q.Prime) :
    ∃ w x y z : ℕ, w^2+x^2+y^2+z^2=q ∧ 0 < w^2+z^2 ∧ 0 < x^2+y^2 := by
  obtain ⟨w,x,y,z,h⟩ := Nat.sum_four_squares q
  have both (a b : ℕ) (e : a^2+b^2=q) : 0 < a ∧ 0 < b := by
    have no := (Nat.prime_iff.mp prime).not_isSquare
    constructor
    · by_contra! hn
      have : a=0 := by omega
      exact no ⟨b,by simpa [this,pow_two] using e.symm⟩
    · by_contra! hn
      have : b=0 := by omega
      exact no ⟨a,by simpa [this,pow_two] using e.symm⟩
  by_cases hL : 0 < w^2+z^2
  · by_cases hR : 0 < x^2+y^2
    · exact ⟨w,x,y,z,h,hL,hR⟩
    · have e : w^2+z^2=q := by omega
      obtain ⟨hw,hz⟩ := both w z e
      exact ⟨w,z,0,0,by simpa using e,by positivity,by positivity⟩
  · have e : x^2+y^2=q := by omega
    obtain ⟨hx,hy⟩ := both x y e
    exact ⟨x,y,0,0,by simpa using e,by positivity,by positivity⟩

/-- Every odd binary-represented number with an odd prime square divisor
satisfies the ternary conclusion. Neither a size bound nor a congruence
condition modulo twelve is needed. -/
theorem nonsquarefree {n : ℕ} (odd : Odd n) (ns : ¬Squarefree n)
    (rep : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) : PositiveThree (2*(n:ℤ)) := by
  rw [Nat.squarefree_iff_prime_squarefree] at ns
  push Not at ns
  obtain ⟨q,hq,d⟩ := ns
  obtain ⟨s,he⟩ := d
  have hqS : n=q^2*s := by simpa [pow_two] using he
  have od : Odd (q*q*s) := he ▸ odd
  rw [Nat.odd_mul,Nat.odd_mul] at od
  have os := Nat.odd_iff.mp od.2
  obtain ⟨u,v,hu⟩ := cancel_square hq.ne_zero (by omega : s≠0) (hqS ▸ nat_binary rep)
  obtain ⟨w,x,y,z,hn,hL,hR⟩ := two_blocks hq
  have oddsum : (u+v)%2=1 := by
    have chk : ∀ i j : ZMod 2, i^2+j^2=1 → i+j=1 := by decide +kernel
    have s1 : (s:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff s 1 2).mpr os
    have hz := congrArg (fun t : ℕ => (t:ZMod 2)) hu
    push_cast at hz
    have sum := chk u v (hz.symm.trans s1)
    apply (ZMod.natCast_eq_natCast_iff (u+v) 1 2).mp
    simpa using sum
  have aodd : ((u:ℤ)+v)%2=1 := by exact_mod_cast oddsum
  have bodd : ((u:ℤ)-v)%2=1 := by omega
  have qr : (q:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp od.1.1
  have rot := rotate_odd_pair (a:=(u:ℤ)+v) (b:=(u:ℤ)-v) (q:=(q:ℤ))
    (w:=(w:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ))
    (by exact_mod_cast hn) qr aodd bodd (by exact_mod_cast hL) (by exact_mod_cast hR)
  have srep : (s:ℤ)=(u:ℤ)^2+(v:ℤ)^2 := by exact_mod_cast hu
  have nr : (n:ℤ)=(q:ℤ)^2*(s:ℤ) := by exact_mod_cast hqS
  have eq : 2*(n:ℤ)=(q:ℤ)^2*(((u:ℤ)+v)^2+((u:ℤ)-v)^2) := by rw [nr,srep]; ring
  rwa [eq]


private theorem five_mod_twelve_not_square {n : ℕ} (hm : n%12=5) : ¬ IsSquare n := by
  rintro ⟨x,hx⟩
  have bad : (x*x)%3=2 := by omega
  rw [Nat.mul_mod] at bad
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;> rw [h] at bad <;> contradiction

/-- For an odd squarefree binary norm, every prime factor splits modulo four. -/
theorem prime_factors_one {n : ℕ} (odd : Odd n) (sf : Squarefree n)
    (bin : ∃ u v : ℕ, n=u^2+v^2) : ∀ p ∈ n.primeFactors, p%4=1 := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have p2 : p≠2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd pd
    have := Nat.odd_iff.mp odd
    omega
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have fact := Nat.factorization_eq_one_of_squarefree sf pp pd
  rw [Nat.factorization_def _ pp] at fact
  by_contra no
  have even := Nat.eq_sq_add_sq_iff.mp bin p hp (by omega)
  rw [fact] at even
  exact (by decide : ¬ Even 1) even

def SquarefreeH2 : Prop :=
  ∀ n : ℕ, ¬ n.Prime → 65 < n → n%12=5 → Squarefree n →
    (∀ p ∈ n.primeFactors, p%4=1) → PositiveThree (2*(n:ℤ))

/-- All the remaining H2 inputs are squarefree products of distinct primes
congruent to one modulo four. For them the binary representation is automatic. -/
theorem H2_iff_squarefree_split : OMA.R_oeis_a301858_R1.H2 ↔ SquarefreeH2 := by
  constructor
  · intro h n np hb hm _ split
    obtain ⟨u,v,he⟩ := (Nat.eq_sq_add_sq_iff (n:=n)).mpr (by
      intro p hp no
      have := split p hp
      omega)
    exact h n np (five_mod_twelve_not_square hm) hb hm ⟨u,v,by exact_mod_cast he⟩
  · intro h n np _ hb hm rep
    have odd : Odd n := Nat.odd_iff.mpr (by omega)
    by_cases sf : Squarefree n
    · exact h n np hb hm sf (prime_factors_one odd sf (nat_binary rep))
    · exact nonsquarefree odd sf rep

/-- A family in a residue class missed by all five prior fixed-reflection
filters; its squarefree part 29 has no nonzero ternary representation of 58. -/
def missedFamily (k : ℕ) : ℕ := 10469*(1+1021020*k)^2

theorem missedFamily_strictMono : StrictMono missedFamily := by
  intro i j hij
  dsimp [missedFamily]
  gcongr

theorem missedFamily_mod (k : ℕ) : missedFamily k ≡ 10469 [MOD 1021020] := by
  have em : 1+1021020*k ≡ 1 [MOD 1021020] := by change (1+1021020*k)%1021020=1%1021020; omega
  simpa [missedFamily] using (Nat.ModEq.refl 10469).mul (em.pow 2)

theorem missedFamily_rep (k : ℕ) : PositiveThree (2*(missedFamily k:ℤ)) := by
  let r : ℤ := 1+1021020*(k:ℤ)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨137*r,45*r,12*r,by positivity,by positivity,by positivity,?_⟩
  dsimp [missedFamily,r]
  ring

theorem missedFamily_fails_all_five (k : ℕ) :
    ∀ q ∈ ([5,7,11,13,17] : List ℕ), ¬ IsSquare (-(2*(missedFamily k:ZMod q))) := by
  intro q hq
  have fix : q ∣ 1021020 ∧ ¬ IsSquare (-(2*(10469:ZMod q))) := by
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have cc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((missedFamily_mod k).of_dvd fix.1)
  rw [cc]
  exact fix.2

theorem no_three_for_58 : ¬ PositiveThree 58 := by
  rintro ⟨a,b,c,ha,hb,hc,he⟩
  have eq : a.natAbs^2+b.natAbs^2+c.natAbs^2=58 := by
    zify
    simpa using he.symm
  have bound (x : ℕ) (h : x^2 ≤ 58) : x < 8 := by
    by_contra! hh
    have e := Nat.pow_le_pow_left hh 2
    omega
  have table : ∀ i j l : Fin 8, i.val≠0 → j.val≠0 → l.val≠0 →
      i.val^2+j.val^2+l.val^2≠58 := by decide +kernel
  exact table ⟨a.natAbs,bound _ (by omega)⟩ ⟨b.natAbs,bound _ (by omega)⟩
    ⟨c.natAbs,bound _ (by omega)⟩ (by simpa) (by simpa) (by simpa) eq

theorem missedFamily_H2_inputs (k : ℕ) :
    ¬(missedFamily k).Prime ∧ ¬IsSquare (missedFamily k) ∧ 65 < missedFamily k ∧
      missedFamily k%12=5 ∧ ∃ u v : ℤ, (missedFamily k:ℤ)=u^2+v^2 := by
  have hm := (missedFamily_mod k).of_dvd (by decide : 12 ∣ 1021020)
  have hm' : missedFamily k%12=5 := by exact hm
  have base : 1 ≤ (1+1021020*k)^2 := Nat.one_le_pow _ _ (by omega)
  have big : 65 < missedFamily k := by dsimp [missedFamily]; omega
  have dv : 19 ∣ missedFamily k :=
    ⟨551*(1+1021020*k)^2,by dsimp [missedFamily]; ring⟩
  have np : ¬ (missedFamily k).Prime := by
    intro prime
    have := (Nat.dvd_prime prime).mp dv
    omega
  refine ⟨np,five_mod_twelve_not_square hm',big,hm',38*(1+1021020*(k:ℤ)),95*(1+1021020*(k:ℤ)),?_⟩
  dsimp [missedFamily]
  ring

end A301858Squarefree

#print axioms A301858Squarefree.cancel_square
#print axioms A301858Squarefree.rotate_odd_pair
#print axioms A301858Squarefree.nonsquarefree
#print axioms A301858Squarefree.prime_factors_one
#print axioms A301858Squarefree.H2_iff_squarefree_split
#print axioms A301858Squarefree.missedFamily_strictMono
#print axioms A301858Squarefree.missedFamily_mod
#print axioms A301858Squarefree.missedFamily_rep
#print axioms A301858Squarefree.missedFamily_fails_all_five
#print axioms A301858Squarefree.no_three_for_58
#print axioms A301858Squarefree.missedFamily_H2_inputs

