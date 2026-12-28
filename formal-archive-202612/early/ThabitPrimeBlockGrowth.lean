import ThabitUnitaryBlock

/-! At a large prime exponent, enlarge one exact coprime divisor block and preserve an admissible period. -/
namespace ThabitPrimeBlockGrowth
open ThabitRoughComposite (tripleAt)

private theorem one_case {p x : ℕ} (hx : 0 < x) (diff : ¬x≡1 [MOD p]) :
    ∃ d, d.Prime ∧ d∣x ∧ ¬d≡1 [MOD p] := by
  by_contra! all
  apply diff; clear diff
  induction x using induction_on_primes with
  | zero => omega
  | one => rfl
  | prime_mul q y hq ih =>
    have a := all q hq (dvd_mul_right ..)
    have b := ih (Nat.pos_of_mul_pos_left hx) (fun d hd h => all d hd (dvd_mul_of_dvd_right h q))
    simpa using a.mul b

/-- `A` is the product of the exact prime powers already retained. The new block
has strictly more distinct primes and can be fixed on a prime-index progression. -/
theorem grow {p A u : ℕ} (hp : p.Prime) (big : 17 < p) (i : Fin 3)
    (base : A=1 ∨ 17<A) (size : A^2<p) (pos : 0 < u) (cop : A.Coprime u)
    (eq : tripleAt p i=A*u) (rough : ∀ d, d.Prime → d∣tripleAt p i → 17<d) :
    ∃ B w : ℕ, 17<B ∧ 0<w ∧ tripleAt p i=B*w ∧ B.Coprime w ∧
      A.primeFactors.card<B.primeFactors.card ∧ p.Coprime ((B^2).totient) := by
  have ap : 0 < A := by rcases base with h|h <;> omega
  have ax : A<p := (show A≤A^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right A ap).trans_lt size
  have val := ThabitPrimeIndices.seed_residues hp big i
  have lim : 1<(![2,5,17] i : ℕ) ∧ (![2,5,17] i : ℕ)≤17 := by fin_cases i <;> decide
  have fresh : ∃ d, d.Prime ∧ d∣tripleAt p i ∧ ¬d∣A ∧ ¬p∣d-1 := by
    rcases base with h|h
    · subst A
      have different : ¬tripleAt p i≡1 [MOD p] := by intro bad; have := (val.symm.trans bad).eq_of_lt_of_lt (by omega) (by omega); omega
      obtain ⟨d,hd,dv,ex⟩ := one_case (show 0<tripleAt p i by simpa [eq] using pos) different
      exact ⟨d,hd,dv,hd.not_dvd_one,fun bad => ex (((Nat.modEq_iff_dvd' hd.pos).mpr bad).symm)⟩
    · exact ThabitEligibleDivisor.fresh hp h ax i pos cop eq
  obtain ⟨d,hd,hit,miss,eligible⟩ := fresh
  have dp : d≠p := by
    rintro rfl; have z := Nat.modEq_zero_iff_dvd.mpr hit
    have := (val.symm.trans z).eq_of_lt_of_lt (by omega) (by omega); omega
  have duc : d∣u := (hd.dvd_mul.mp (eq ▸ hit)).resolve_left miss
  obtain ⟨j,w,nd,split⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' d hd.ne_one
  have jp : 0 < j := by
    by_contra! h
    have z : j=0 := by omega
    rw [z,pow_zero,one_mul] at split
    exact nd (split ▸ duc)
  have wp : 0 < w := by
    by_contra! h
    have z : w=0 := by omega
    rw [z,mul_zero] at split
    omega
  let B := A*d^j
  have bd : d∣B := dvd_mul_of_dvd_right (dvd_pow_self d jp.ne') A
  have bp : 0 < B := Nat.mul_pos ap (Nat.pow_pos hd.pos)
  have cA : A.Coprime d := (hd.coprime_iff_not_dvd.mpr miss).symm
  refine ⟨B,w,(rough d hd hit).trans_le (Nat.le_of_dvd bp bd),wp,?_,?_,?_,?_⟩
  · rw [eq,split]; dsimp [B]; ring
  · have aw := cop.of_dvd_right (show w∣u by rw [split]; exact dvd_mul_left ..)
    exact aw.mul_left ((hd.coprime_iff_not_dvd.mpr nd).pow_left _)
  · apply Finset.card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Nat.primeFactors_mono (show A∣B from dvd_mul_right ..) bp.ne',?_⟩
    intro same; have mem := Nat.mem_primeFactors.mpr ⟨hd,bd,bp.ne'⟩; rw [←same] at mem; exact miss (Nat.mem_primeFactors.mp mem).2.1
  · have ca : p.Coprime (A^2).totient := hp.coprime_iff_not_dvd.mpr (fun dv =>
      (not_le_of_gt ((Nat.totient_le (A^2)).trans_lt size)) (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pow_pos ap)) dv))
    have cd : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun dv => dp ((Nat.prime_dvd_prime_iff_eq hp hd).mp dv).symm)
    dsimp [B]; rw [mul_pow,Nat.totient_mul (((cA.pow_right j).pow_left 2).pow_right 2)]
    rw [←pow_mul,Nat.totient_prime_pow hd (Nat.mul_pos jp (by decide))]
    exact ca.mul_right ((cd.pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr eligible))

#print axioms grow
end ThabitPrimeBlockGrowth
