import ThabitDeterministicLucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev

/-! Simultaneous behavior of bounded Jacobi symbols along an explicit progression
of exponents. In particular a bounded list of natural Lucas seeds cannot supply
the required positive-argument nonresidue for the first number at every exponent. -/
namespace ThabitJacobiEscape
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)

private theorem congr_character {a : ℕ} {x y : ℤ} (h : (x : ZMod a) = y) :
    J(x | a) = J(y | a) := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' ..).mp h)

private theorem odd_characters {a p q r : ℕ} (ha : Odd a)
    (hp : p % 8 = 7) (hq : q % 8 = 7) (hr : r % 8 = 7)
    (hfirst : 4 * (p : ZMod a) = -1) (hrest : 4 * (r : ZMod a) = q) :
    J((a : ℤ) | p) = 1 ∧ J((a : ℤ) | q) = J((a : ℤ) | r) := by
  have first := congr_character (a:=a) (x:=4*(p:ℤ)) (y:= -1) (by push_cast; exact hfirst)
  have rest := congr_character (a:=a) (x:=4*(r:ℤ)) (y:=(q:ℤ)) (by push_cast; exact hrest)
  rw [jacobiSym.mul_left,jacobiSym.at_four ha,one_mul] at first rest
  have opa : a%2=1 := Nat.odd_iff.mp ha
  have neg := jacobiSym.mod_right (-1) ha
  change J(-1 | a) = J(-1 | a%4) at neg
  rcases (show a%4=1 ∨ a%4=3 by omega) with h | h
  · rw [h] at neg; norm_num at neg
    rw [jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega)),
      jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega)),
      jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))]
    exact ⟨first.trans neg,rest.symm⟩
  · rw [h] at neg; norm_num at neg
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h (by omega : p%4=3),
      jacobiSym.quadratic_reciprocity_three_mod_four h (by omega : q%4=3),
      jacobiSym.quadratic_reciprocity_three_mod_four h (by omega : r%4=3),first,neg]
    exact ⟨by decide,congrArg Neg.neg rest.symm⟩

private theorem two_char {p : ℕ} (hp : p%8=7) : J(2 | p)=1 := by
  rw [jacobiSym.mod_right 2 (Nat.odd_iff.mpr (by omega) : Odd p)]
  change J(2 | p%8)=1
  rw [hp]; norm_num

private theorem shape_mod_eight {c e : ℕ} (hc : 0<c) (he : 3≤e) : (c*2^e-1)%8=7 := by
  have hd : 8 ∣ (2:ℕ)^e := Nat.pow_dvd_pow 2 he
  have h := dvd_mul_of_dvd_right hd c
  have hs := Nat.mul_pos hc (Nat.two_pow_pos e)
  omega

private theorem characters_of_common_period {n B : ℕ} (hn : 7<n)
    (all_divisors : ∀ k, 0<k → k≤B → k ∣ n+1) : ∀ a, 0<a → a≤B →
    J((a:ℤ) | thabitNumber (n-1))=1 ∧ J((a:ℤ) | thabitNumber n)=J((a:ℤ) | ThabitLucas.third n) := by
  let p := thabitNumber (n-1)
  let q := thabitNumber n
  let r := ThabitLucas.third n
  have hp : p%8=7 := shape_mod_eight (by decide : 0<3) (by omega : 3≤n-1)
  have hq : q%8=7 := shape_mod_eight (by decide : 0<3) (by omega : 3≤n)
  have hr : r%8=7 := shape_mod_eight (by decide : 0<9) (by omega : 3≤2*n-1)
  change ∀ a, 0<a → a≤B → J((a:ℤ) | p)=1 ∧ J((a:ℤ) | q)=J((a:ℤ) | r)
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro apos small
    by_cases odd : Odd a
    · have dt : a.totient ∣ n+1 := all_divisors _ (Nat.totient_pos.mpr apos) ((Nat.totient_le a).trans small)
      obtain ⟨k,hk⟩ := dt
      have per := (Nat.ModEq.pow_totient odd.coprime_two_left).pow k
      rw [one_pow,←pow_mul,←hk] at per
      have z : (2:ZMod a)^(n+1)=1 := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr per
      let x := (2:ZMod a)^(n-1)
      have four : 4*x=1 := by rw [show n+1=(n-1)+2 by omega,pow_add] at z; linear_combination z
      have pv : (p:ZMod a)=3*x-1 := by
        dsimp [p,thabitNumber,x]; rw [Nat.cast_sub (by have := Nat.two_pow_pos (n-1); omega)]; push_cast; rfl
      have qv : (q:ZMod a)=6*x-1 := by
        dsimp [q,thabitNumber]; rw [Nat.cast_sub (by have := Nat.two_pow_pos n; omega)]; push_cast
        conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
        dsimp [x]; ring
      have rv : (r:ZMod a)=18*x^2-1 := by
        dsimp [r,ThabitLucas.third]; rw [Nat.cast_sub (by have := Nat.two_pow_pos (2*n-1); omega)]; push_cast
        rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]; dsimp [x]; ring
      apply odd_characters odd hp hq hr
      · rw [pv]; linear_combination 3*four
      · rw [rv,qv]; linear_combination (18*x+3)*four
    · have half := ih (a/2) (by omega) (by have := Nat.odd_iff.not.mp odd; omega) (by omega)
      have split : (a:ℤ)=2*((a/2:ℕ):ℤ) := by have := Nat.odd_iff.not.mp odd; omega
      rw [split,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,
        two_char hp,two_char hq,two_char hr,one_mul,one_mul,one_mul]
      exact half

/-- For any bound `B` and any lower endpoint `N`, a common exponent makes every
positive base through `B` have Jacobi symbol `+1` on the first number, and equal
Jacobi symbols on the other two. -/
theorem simultaneous_escape_on_exceptional_class (B N : ℕ) : ∃ n > N, 7 < n ∧ n % 72 = 71 ∧ ∀ a, 0<a → a≤B →
    J((a:ℤ) | thabitNumber (n-1))=1 ∧ J((a:ℤ) | thabitNumber n)=J((a:ℤ) | ThabitLucas.third n) := by
  let m := (72*(N+10))*B.factorial
  have multiple : 72 ∣ m := ⟨(N+10)*B.factorial,by dsimp [m]; ring⟩
  have hm : N+10 ≤ m := by
    have h : 72*(N+10) ≤ m := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    omega
  let n := m-1
  have hn : n+1=m := by dsimp [n]; omega
  refine ⟨n,by omega,by omega,by omega,characters_of_common_period (by omega) ?_⟩
  intro k hk hB; rw [hn]; exact dvd_mul_of_dvd_right (Nat.dvd_factorial hk hB) _

/-- The exceptional exponents can be chosen with `log(n+1)` at most a fixed
multiple of the entire interval of indistinguishable positive bases. -/
theorem logarithmic_escape {B : ℕ} (hB : 72≤B) :
    ∃ n, B≤n+1 ∧ n%72=71 ∧ Real.log ((n+1:ℕ):ℝ)≤(Real.log 4+4)*B ∧ ∀ a, 0<a → a≤B →
      J((a:ℤ) | thabitNumber (n-1))=1 ∧ J((a:ℤ) | thabitNumber n)=J((a:ℤ) | ThabitLucas.third n) := by
  let m := Nat.lcmUpto B
  have pos : 0 < m := Nat.lcmUpto_pos _
  have divides (d : ℕ) (hd : 0<d) (hu : d≤B) : d ∣ m := by
    apply Finset.dvd_lcm (f:=id) (s:=Finset.Icc 1 B) (b:=d)
    exact Finset.mem_Icc.mpr ⟨hd,hu⟩
  have lower := Nat.le_of_dvd pos (divides B (by omega) le_rfl)
  have h72 := divides 72 (by decide) hB
  let n := m-1
  have eqn : n+1=m := by dsimp [n]; omega
  refine ⟨n,by omega,by omega,?_,characters_of_common_period (by omega) ?_⟩
  · rw [eqn]; change Real.log (Nat.lcmUpto B) ≤ _
    rw [←Chebyshev.psi_eq_log_lcmUpto]; exact Chebyshev.psi_le_const_mul_self (by positivity)
  · intro k hk hu; rw [eqn]; exact divides k hk hu

theorem simultaneous_escape (B N : ℕ) : ∃ n > N, 7 < n ∧ ∀ a, 0<a → a≤B →
    J((a:ℤ) | thabitNumber (n-1))=1 ∧ J((a:ℤ) | thabitNumber n)=J((a:ℤ) | ThabitLucas.third n) := by
  obtain ⟨n,hn,h7,_,h⟩ := simultaneous_escape_on_exceptional_class B N
  exact ⟨n,hn,h7,h⟩

/-- A finite bound on natural Lucas seeds misses the required `s+2` character
at arbitrarily large exponents. -/
theorem bounded_seeds_escape (S N : ℕ) : ∃ n > N, 7 < n ∧ ∀ s ≤ S,
    J((s:ℤ)+2 | thabitNumber (n-1))=1 := by
  obtain ⟨n,hn,h7,all⟩ := simultaneous_escape (S+2) N
  exact ⟨n,hn,h7,fun s hs => by exact_mod_cast (all (s+2) (by omega) (by omega)).1⟩

#print axioms logarithmic_escape
#print axioms simultaneous_escape_on_exceptional_class
#print axioms simultaneous_escape
#print axioms bounded_seeds_escape
end ThabitJacobiEscape
