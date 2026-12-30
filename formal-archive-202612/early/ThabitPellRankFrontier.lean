import ThabitPellRoughOrder

/-! Finite order certificates at the two large candidate exponents. -/
namespace ThabitPellRankFrontier
open ThabitPellRanks

private def product : ℕ → ℕ
  | 0 => 1
  | k+1 => product k * rankTerm (k+1)

private theorem term_dvd {j B : ℕ} (hj : 0<j) (hle : j ≤ B) : rankTerm j ∣ product B := by
  induction B with
  | zero => omega
  | succ B ih =>
    by_cases h : j=B+1
    · subst j; exact dvd_mul_left ..
    · exact (ih (by omega)).trans (dvd_mul_right ..)

/-- Coprimality with one product excludes every local order in the prefix. -/
theorem local_order_gt {p B d : ℕ} (hd : d.Prime) (hdr : d ∣ 2*p*(p+2)+1)
    (hc : (product B).Coprime (2*p*(p+2)+1)) :
    B < orderOf (((2*p+1:ℕ):ZMod d)^2) := by
  let _ : Fact d.Prime := ⟨hd⟩
  let q : ZMod d := ((2*p+1:ℕ):ZMod d)
  have h0 := (ZMod.natCast_eq_zero_iff ..).mpr hdr
  push_cast at h0
  have prod : q*(q+2)=1 := by dsimp [q]; push_cast; linear_combination 2*h0
  have nz : q≠0 := by rintro h; simp [h] at prod
  have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨d-1,by have := hd.one_lt; omega,
    ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 nz)⟩).orderOf_pos
  change B < orderOf (q^2); by_contra! low
  have hit := (rankTerm_iff (j:=orderOf (q^2)) hd hdr).mpr (dvd_refl _)
  exact hd.not_dvd_one (hc ▸ Nat.dvd_gcd (hit.trans (term_dvd pos low)) hdr)

private def pow2Mod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | bits + 1, e =>
    let x := pow2Mod d bits (e / 2)
    (x * x * (if e % 2 = 0 then 1 else 2)) % d

private theorem pow2Mod_spec (d bits e : ℕ) (he : e < 2 ^ bits) :
    pow2Mod d bits e ≡ 2 ^ e [MOD d] := by
  induction bits generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pow2Mod, Nat.ModEq]
  | succ bits ih =>
    have half : e / 2 < 2 ^ bits := by rw [pow_succ] at he; omega
    have sq := (ih (e / 2) half).mul (ih (e / 2) half)
    change (_ % d) ≡ _ [MOD d]
    by_cases even : e % 2 = 0
    · simp only [if_pos even, mul_one]
      calc
        _ ≡ _ [MOD d] := Nat.mod_modEq ..
        _ ≡ _ [MOD d] := sq
        _ = 2 ^ e := by rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · simp only [if_neg even]
      calc
        _ ≡ _ [MOD d] := Nat.mod_modEq ..
        _ ≡ _ [MOD d] := sq.mul_right 2
        _ = 2 ^ e := by rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def copCheck (n : ℕ) := (product 256).Coprime (9*2^(2*n-1)-1)

private theorem check_of_residue (n : ℕ) (hn : 2*n-1<2^26)
    (H : (product 256).Coprime (9*pow2Mod (product 256) 26 (2*n-1)+(product 256)-1)) : copCheck n := by
  let D := product 256
  have pos : 0<D := by decide +kernel
  have E := ((pow2Mod_spec D 26 (2*n-1) hn).mul_left 9)
  have E' : 9*pow2Mod D 26 (2*n-1)+D-1 ≡ 9*2^(2*n-1)-1 [MOD D] := by
    apply Nat.ModEq.add_right_cancel' 1
    have hp := Nat.two_pow_pos (2*n-1)
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D) |>.add_left _).trans (by simpa using E)
  change D.gcd _=1; change D.gcd _=1 at H
  rwa [Nat.gcd_comm, ←E'.gcd_eq,Nat.gcd_comm]

set_option maxRecDepth 16384 in
private theorem checked : copCheck 26139959 ∧ copCheck 26140324 := by
  constructor <;> apply check_of_residue _ (by decide) <;> decide +kernel

/-- Any prime divisor of either surviving third number has local squared-middle
order greater than 256. The proof checks both product gcds in the kernel. -/
theorem frontier_order_gt {n d : ℕ} (hn : n=26139959 ∨ n=26140324) (hd : d.Prime)
    (hdr : d ∣ 9*2^(2*n-1)-1) :
    256 < orderOf ((ThabitNumber.thabitNumber n : ZMod d)^2) := by
  have h7 : 7<n := by omega
  obtain ⟨q,r⟩ := ThabitJointCertificate.thabit_values n h7
  have hc : copCheck n := hn.elim (fun h => h ▸ checked.1) (fun h => h ▸ checked.2)
  unfold copCheck at hc; rw [r] at hdr hc; rw [q]
  exact local_order_gt hd hdr hc

#print axioms frontier_order_gt
private def modulus (s : ℕ) := s*Nat.factorialBinarySplitting 65536
private def cofactorCheck (e s : ℕ) : Prop :=
  (3*pow2Mod (modulus s) 26 e+1).gcd (modulus s)=s

private theorem rough_part {e s : ℕ} (he : e<2^26) (positive : 0<s) (hc : cofactorCheck e s) :
    ∃ c, 3*2^e+1=s*c ∧ ∀ l : ℕ, l.Prime → l ≤ 65536 → ¬l ∣ c := by
  let m := 3*2^e+1
  let D := modulus s
  have modEq := ((pow2Mod_spec D 26 e he).mul_left 3).add_right 1
  have G : m.gcd D = s := modEq.gcd_eq.symm.trans hc
  have ds : s ∣ m := G ▸ Nat.gcd_dvd_left m D
  obtain ⟨c,sc⟩ := ds
  refine ⟨c,sc,?_⟩
  intro l hl hB hdiv
  have fac := Nat.dvd_factorial hl.pos hB
  have dm : s*l ∣ m := by rw [sc]; exact Nat.mul_dvd_mul_left s hdiv
  have dD : s*l ∣ D := by
    change s*l ∣ s*Nat.factorialBinarySplitting 65536
    rw [←Nat.factorial_eq_factorialBinarySplitting]; exact Nat.mul_dvd_mul_left s fac
  have dv := Nat.dvd_gcd dm dD
  rw [G] at dv
  have le := Nat.le_of_dvd positive dv
  have gt := Nat.mul_lt_mul_of_pos_left hl.one_lt positive
  omega

set_option maxRecDepth 16384 in
private theorem cofactor_checks : cofactorCheck 26139958 7 ∧ cofactorCheck 26140323 25 := by
  constructor <;> unfold cofactorCheck <;> decide +kernel

set_option maxRecDepth 8192 in
/-- On either surviving exponent, the primality of the first term and a successful
long Pell test force a prime above 65,536 into the local order at *every* prime
divisor of the third number. -/
theorem frontier_large_order_factor {n d : ℕ} (hn : n=26139959 ∨ n=26140324)
    (hp : (ThabitNumber.thabitNumber (n-1)).Prime) (hd : d.Prime)
    (hdr : d ∣ 9*2^(2*n-1)-1) :
    let p := ThabitNumber.thabitNumber (n-1)
    9*2^(2*n-1)-1 ∣ ThabitPellTest.pellTrace (p*(p+2)) →
    ∃ l : ℕ, l.Prime ∧ 65536 < l ∧ l ∣ orderOf ((ThabitNumber.thabitNumber n:ZMod d)^2) ∧ l ∣ d-1 := by
  let p := ThabitNumber.thabitNumber (n-1)
  change 9*2^(2*n-1)-1 ∣ ThabitPellTest.pellTrace (p*(p+2)) → _
  intro full
  obtain ⟨q,r⟩ := ThabitJointCertificate.thabit_values n (by omega)
  have ord := frontier_order_gt hn hd hdr
  rw [r] at hdr full; rw [q] at ord ⊢
  have val : p+2=3*2^(n-1)+1 := by dsimp [p,ThabitNumber.thabitNumber]; have := Nat.two_pow_pos (n-1); omega
  have big : 65536<p := by
    have z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤ n-1 by omega)
    change 65536 ≤ 2^(n-1) at z; omega
  have sc : ∃ s c : ℕ, 0<s ∧ s ≤ 25 ∧ p+2=s*c ∧ ∀ l : ℕ, l.Prime → l ≤ 65536 → ¬l∣c := by
    rw [val]; rcases hn with h|h <;> subst n
    · rw [show 26139959-1=26139958 by decide]
      obtain ⟨c,hc,res⟩ := rough_part (s:=7) (e:=26139958) (by decide) (by decide) cofactor_checks.1
      exact ⟨7,c,by decide,by decide,hc,res⟩
    · rw [show 26140324-1=26140323 by decide]
      obtain ⟨c,hc,res⟩ := rough_part (s:=25) (e:=26140323) (by decide) (by decide) cofactor_checks.2
      exact ⟨25,c,by decide,by decide,hc,res⟩
  obtain ⟨s,c,sp,ss,hs,hrough⟩ := sc
  apply ThabitPellRoughOrder.large_order_factor hp big hs hrough hd hdr full (hp.odd_of_ne_two (by omega))
  intro hit
  have dv := (rankTerm_iff hd hdr).mp hit
  have le := Nat.le_of_dvd sp dv; omega

#print axioms frontier_large_order_factor
end ThabitPellRankFrontier
