import ThabitDeterministicLucas
import ThabitPrimeSieve

/-! A small set of Lucas initial values for Thābit's rule. Only the first
member on the class `n = -1 mod 72` uses an exponent-dependent initial value. -/
namespace ThabitSmallSeeds
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)
open ThabitLucas (third traceTest)

def firstFixed (n : ℕ) : ℕ :=
  if n % 4 = 0 then 3 else if n % 8 = 3 then 66 else if n % 3 = 1 then 5 else 290

def first (n : ℕ) : ℕ :=
  if n % 72 = 71 then 4 * 2^((n-2)/3)+2 else firstFixed n

def lastSeed (n : ℕ) : ℕ :=
  if n%2=1 then 3 else if n%3=2 then 5 else 11

private def modulus : ℕ := 256*9*5*7*13*17*73
private abbrev DataOK (s M : ℕ) :=
  2 ≤ s ∧ 4*(s+2) ∣ modulus ∧ 4*(s-2) ∣ modulus ∧
  J(((s+2:ℕ):ℤ) | M%(4*(s+2)))= -1 ∧ J(((s-2:ℕ):ℤ) | M%(4*(s-2)))=1

def Admissible (s M : ℕ) : Prop := J((s:ℤ)+2 | M)= -1 ∧ J((s:ℤ)-2 | M)=1

private theorem lift_char {s M N : ℕ} (h : DataOK s M) (ho : Odd N)
    (eq : N ≡ M [MOD modulus]) : Admissible s N := by
  obtain ⟨hs,da,db,ha,hb⟩ := h
  have lower (k : ℕ) (d : 4*k ∣ modulus) : J((k:ℤ) | N)=J((k:ℤ) | M%(4*k)) := by
    rw [jacobiSym.mod_right' k ho,show N%(4*k)=M%(4*k) from eq.of_dvd d]
  simpa only [Admissible,Nat.cast_add,Nat.cast_sub hs,Nat.cast_ofNat] using
    And.intro ((lower _ da).trans ha) ((lower _ db).trans hb)

private theorem period (e j : ℕ) (he : 8≤e) : 2^(e+72*j) ≡ 2^e [MOD modulus] := by
  have base : 2^(e+72) ≡ 2^e [MOD modulus] := by
    have h := (show (2:ℕ)^80 ≡ 2^8 [MOD modulus] by decide).mul_right (2^(e-8))
    rw [←pow_add,←pow_add] at h
    convert h using 1 <;> congr 1 <;> omega
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using (Nat.ModEq.refl (2^e) : 2^e ≡ 2^e [MOD modulus])
  | succ j ih =>
    have H := ih.mul_right (2^72)
    rw [←pow_add,←pow_add] at H
    exact (show e+72*(j+1)=e+72*j+72 by omega) ▸ H.trans base

private theorem member_congr {c e : ℕ} (hc : 0<c) (he : 8≤e) (j : ℕ) :
    c*2^(e+72*j)-1 ≡ c*2^e-1 [MOD modulus] := by
  apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel (Nat.mul_pos hc (Nat.two_pow_pos _))] using (period e j he).mul_left c

private theorem odd_member (c e : ℕ) (hc : 0<c) (he : 1≤e) : Odd (c*2^e-1) := by
  have h : 2 ∣ (2:ℕ)^e := Nat.pow_dvd_pow 2 he
  have d := dvd_mul_of_dvd_right h c
  have pos := Nat.mul_pos hc (Nat.two_pow_pos e)
  exact Nat.odd_iff.mpr (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rows : ∀ i : Fin 72, let n:=9+i.val
    n%3≠0 → (n%4=0 ∨ n%4=3) →
    (n%72≠71 → DataOK (firstFixed n) (thabitNumber (n-1))) ∧
    DataOK 3 (thabitNumber n) ∧ DataOK (lastSeed n) (third n) := by decide +kernel

private theorem cube_seed {n : ℕ} (hn : n % 72 = 71) : first n = ThabitLucas.firstSeed (n-1) := by
  let e := n-1
  let m := (e-1).divMaxPow 3
  let j := padicValNat 3 (e-1)
  have congr9 : e%9=7 := by dsimp [e]; omega
  have fac : m*3^j=e-1 := Nat.divMaxPow_mul_pow_padicValNat 3 (e-1)
  have nodiv : ¬ 3 ∣ m := Nat.not_dvd_divMaxPow (by decide) (by omega)
  have jone : j=1 := by
    cases hj : j with
    | zero => rw [hj,pow_zero,mul_one] at fac; omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [hj,pow_succ,pow_succ] at fac
        have d : 9 ∣ e-1 := ⟨m*3^k,by rw [←fac]; ring⟩
        omega
  rw [jone,pow_one] at fac
  unfold first ThabitLucas.firstSeed
  change (if n%72=71 then 4*2^((n-2)/3)+2 else firstFixed n)=
    4*2^(if e%4=0 then 2 else if e%8=2 then 4 else m)+2
  rw [if_pos hn,if_neg (by dsimp [e]; omega : e%4≠0),if_neg (by dsimp [e]; omega : e%8≠2)]
  rw [show (n-2)/3=m by dsimp [e] at fac; omega]

/-- The same initial value `3` works for the second number throughout the
admissible classes. One of the two other initial values equals `3` as well. -/
theorem characters {n : ℕ} (hn : 9≤n) (h3 : n%3≠0) (h4 : n%4=0 ∨ n%4=3) :
    Admissible (first n) (thabitNumber (n-1)) ∧ Admissible 3 (thabitNumber n) ∧
    Admissible (lastSeed n) (third n) := by
  let j := (n-9)/72
  let b := 9+(n-9)%72
  have b9 : 9≤b := by dsimp [b]; omega
  have eqn : n=b+72*j := by dsimp [b,j]; omega
  have e2 : 2*n-1=(2*b-1)+72*(2*j) := by omega
  have p := member_congr (by decide : 0<3) (by omega : 8≤b-1) j
  rw [←show n-1=b-1+72*j by omega] at p
  have q := member_congr (by decide : 0<3) (by omega : 8≤b) j
  rw [←eqn] at q
  have r := member_congr (by decide : 0<9) (by omega : 8≤2*b-1) (2*j)
  rw [←e2] at r
  have w := rows ⟨(n-9)%72,Nat.mod_lt _ (by decide)⟩ (by change b%3≠0; omega)
    (by change b%4=0 ∨ b%4=3; omega)
  change (b%72≠71 → DataOK (firstFixed b) (thabitNumber (b-1))) ∧ DataOK 3 (thabitNumber b) ∧ DataOK (lastSeed b) (third b) at w
  have f : firstFixed n=firstFixed b := by unfold firstFixed; rw [show n%4=b%4 by omega,show n%8=b%8 by omega,show n%3=b%3 by omega]
  have l : lastSeed n=lastSeed b := by unfold lastSeed; rw [show n%2=b%2 by omega,show n%3=b%3 by omega]
  refine ⟨?_,lift_char w.2.1 (odd_member _ _ (by decide) (by omega)) q,?_⟩
  · by_cases x : n%72=71
    · rw [cube_seed x]; exact ThabitLucas.first_seed_characters (by omega)
    · rw [first,if_neg x,f]; exact lift_char (w.1 (by omega)) (odd_member _ _ (by decide) (by omega)) p
  · rw [l]; exact lift_char w.2.2 (odd_member _ _ (by decide) (by omega)) r

private theorem first_iff {e s : ℕ} (he : 4≤e) (hc : Admissible s (thabitNumber e)) :
    (thabitNumber e).Prime ↔ traceTest e (s:ZMod (thabitNumber e))=0 := by
  obtain ⟨hl,ho,hb⟩ := ThabitLucas.lucas_shape_bounds he (by decide : 1≤3) (by decide : 3≤9) (N:=thabitNumber e) rfl
  exact ⟨fun h => ThabitLucas.zero_of_prime_three h rfl (by omega) hc.1 hc.2,
    ThabitLucas.prime_of_zero hl ho (by omega) hb⟩

/-- When the exponent is even, the first two indices share seed 3. When it is
odd, the last two share it. -/
theorem shared_three {n : ℕ} (h4 : n%4=0 ∨ n%4=3) :
    (n%2=0 → first n=3) ∧ (n%2=1 → lastSeed n=3) := by
  constructor
  · intro h; simp [first,firstFixed,show n%72≠71 by omega,show n%4=0 by omega]
  · intro h; simp [lastSeed,h]

/-- These are the initial values for the two concrete survivors of the interval sieve. -/
theorem frontier_seeds : (first 26139959 = 4*2^8713319+2 ∧ lastSeed 26139959=3) ∧
    (first 26140324=3 ∧ lastSeed 26140324=11) := by
  refine ⟨⟨?_,by decide⟩,⟨by decide,by decide⟩⟩
  rw [first,if_pos (by decide)]

/-- The three zero tests, including the conditions at 3 and 5 on the exponent. -/
def passes (n : ℕ) : Prop := 9≤n ∧ n%3≠0 ∧ (n%4=0 ∨ n%4=3) ∧
  traceTest (n-1) (first n : ZMod (thabitNumber (n-1)))=0 ∧
  traceTest n (3:ZMod (thabitNumber n))=0 ∧ traceTest (2*n-1) (lastSeed n:ZMod (third n))=0

/-- The exact upstream triple criterion for every exponent above seven. -/
theorem triple_iff {n : ℕ} (hn : 7<n) :
    ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) ↔ passes n := by
  have iff_at (hn9 : 9≤n) (h3 : n%3≠0) (h4 : n%4=0 ∨ n%4=3) := characters hn9 h3 h4
  have simplify_at (hn9 : 9≤n) (h3 : n%3≠0) (h4 : n%4=0 ∨ n%4=3) :
      ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (third n).Prime) ↔
      traceTest (n-1) (first n : ZMod (thabitNumber (n-1)))=0 ∧ traceTest n (3:ZMod (thabitNumber n))=0 ∧
        traceTest (2*n-1) (lastSeed n:ZMod (third n))=0 := by
    obtain ⟨a,b,c⟩ := iff_at hn9 h3 h4
    rw [first_iff (by omega) a,first_iff (by omega) b]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    obtain ⟨hl,ho,hb⟩ := ThabitLucas.lucas_shape_bounds (by omega : 4≤2*n-1) (by decide : 1≤9) (by decide : 9≤9) (N:=third n) rfl
    exact ⟨fun h => ThabitLucas.zero_of_prime h rfl (by omega) c.1 c.2,ThabitLucas.prime_of_zero hl ho (by omega) hb⟩
  constructor
  · intro h
    have hn9 : 9≤n := by
      by_contra! x; have id : n=8 := by omega
      exact (by decide +kernel : ¬(thabitNumber 8).Prime) (id ▸ h.2.1)
    have mem := ThabitPrimeSieve.necessary_mod_sixty hn h.1 h.2.1 h.2.2
    simp only [ThabitPrimeSieve.residues60,List.mem_cons,List.not_mem_nil,or_false] at mem
    have h3 : n%3≠0 := by omega
    have h4 : n%4=0 ∨ n%4=3 := by omega
    exact ⟨hn9,h3,h4,(simplify_at hn9 h3 h4).mp h⟩
  · rintro ⟨h9,h3,h4,h⟩; exact (simplify_at h9 h3 h4).mpr h

#print axioms characters
#print axioms triple_iff
end ThabitSmallSeeds
