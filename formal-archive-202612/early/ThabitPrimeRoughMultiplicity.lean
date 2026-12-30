import ThabitPrimeBlockGrowth
import ThabitPrimeIndexTransport

/-! Simultaneous unbounded counts of distinct large prime factors at prime exponents. -/
namespace ThabitPrimeRoughMultiplicity
open ThabitRoughComposite (tripleAt)
open ThabitShiftedPrimePeriod (period)

private def State (L k N : ℕ) : Prop := ∃ p>N, p.Prime ∧ 17<p ∧ L<p ∧ L∣p+1 ∧
  ∀ i : Fin 3, ∃ A u : ℕ, (A=1 ∨ 17<A) ∧ A^2<p ∧ 0<u ∧ A.Coprime u ∧ tripleAt p i=A*u ∧ k≤A.primeFactors.card

private theorem build (B k N : ℕ) : State (period (max B 18)) k N := by
  let L := period (max B 18)
  have Lpos : 0 < L := ThabitShiftedPrimePeriod.period_pos _
  change State L k N
  induction k with
  | zero =>
    let _ : NeZero L := ⟨Lpos.ne'⟩
    obtain ⟨p,large,prime,cls⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q:=L) (a:=-1) (by simp) (L+N+18)
    have dv : L∣p+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [cls]; ring)
    refine ⟨p,by omega,prime,by omega,by omega,dv,fun i => ⟨1,tripleAt p i,Or.inl rfl,by simpa using (show 1<p by omega),
      (ThabitPrimeIndexTransport.properties (by omega) i).1,by simp,by simp,Nat.zero_le _⟩⟩
  | succ k ih =>
    obtain ⟨p,above,prime,big,modBound,cls,data⟩ := ih
    choose A u start size pos cop shape count using data
    have rough (i : Fin 3) (d : ℕ) (hd : d.Prime) (dv : d∣tripleAt p i) : 17<d := by
      have h := ThabitShiftedPrimePeriod.rough_on_class (k:=max B 18) (by omega : 7<p) cls hd (ThabitPrimeIndexTransport.product_dvd i dv)
      omega
    choose block w large wpos eq cop' growth admissible using fun i =>
      ThabitPrimeBlockGrowth.grow prime big i (start i) (size i) (pos i) (cop i) (shape i) (rough i)
    let E (i : Fin 3) := ((block i)^2).totient
    let T := L*(E 0*E 1*E 2)
    have ep (i : Fin 3) : 0 < E i := Nat.totient_pos.mpr (Nat.pow_pos (by have := large i; omega))
    have tp : 0 < T := Nat.mul_pos Lpos (Nat.mul_pos (Nat.mul_pos (ep 0) (ep 1)) (ep 2))
    have pc : p.Coprime L := prime.coprime_iff_not_dvd.mpr (fun d => modBound.not_ge (Nat.le_of_dvd Lpos d))
    have pt : p.Coprime T := pc.mul_right (((admissible 0).mul_right (admissible 1)).mul_right (admissible 2))
    obtain ⟨q,bound,qp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (N+p+L+(block 0)^2+(block 1)^2+(block 2)^2) tp.ne' pt
    have lq : L∣q+1 := (((cong.of_dvd (show L∣T from dvd_mul_right ..)).add_right 1).dvd_iff dvd_rfl).mpr cls
    refine ⟨q,by omega,qp,by omega,by omega,lq,?_⟩
    intro i
    have ed : E i ∣ T := by
      apply dvd_mul_of_dvd_right _ L; fin_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
      · exact dvd_mul_left ..
    have bd : block i∣tripleAt p i := ⟨w i,eq i⟩
    have bo : Odd (block i) := Nat.coprime_two_left.mp (((ThabitPrimeIndexTransport.properties (by omega : 7<p) i).2.coprime_two_left).of_dvd_right bd)
    have step := ThabitPrimeIndexTransport.advance (by omega : 7<p) (by omega : p<q) (bo.pow (n:=2)) (cong.of_dvd ed) i
    rw [eq i] at step
    obtain ⟨v,hv,cv⟩ := ThabitUnitaryBlock.preserve (cop' i) step.2 step.1
    have nz := (ThabitPrimeIndexTransport.properties (by omega : 7<q) i).1
    have vp : 0 < v := by
      by_contra! h
      have zero : v=0 := by omega
      rw [hv,zero,mul_zero] at nz; omega
    have bs : (block i)^2<q := by
      fin_cases i
      · change (block 0)^2<q; omega
      · change (block 1)^2<q; omega
      · change (block 2)^2<q; omega
    exact ⟨block i,v,Or.inr (large i),bs,vp,cv,hv,(count i).trans_lt (growth i)⟩

/-- No matter how large the requested factor cutoff and multiplicity, there are
arbitrarily large prime exponents satisfying both conditions on all three entries. -/
theorem prime_exponents (B k N : ℕ) : ∃ p>N, p.Prime ∧ 7<p ∧
    ∀ i : Fin 3, k≤(tripleAt p i).primeFactors.card ∧ ∀ d, d.Prime → d∣tripleAt p i → B<d := by
  obtain ⟨p,above,prime,big,_,cls,data⟩ := build B k N
  refine ⟨p,above,prime,by omega,fun i => ?_⟩
  obtain ⟨A,u,_,_,_,_,eq,ct⟩ := data i
  have dv : A∣tripleAt p i := ⟨u,eq⟩
  have mono := Nat.primeFactors_mono dv (ThabitPrimeIndexTransport.properties (by omega : 7<p) i).1.ne'
  refine ⟨ct.trans (Finset.card_le_card mono),fun d hd h => ?_⟩
  exact (le_max_left B 18).trans_lt (ThabitShiftedPrimePeriod.rough_on_class (by omega : 7<p) cls hd (ThabitPrimeIndexTransport.product_dvd i h))

/-- The same divisor counts hold throughout a reduced residue class, so the
prime-index examples can also be selected inside one fixed progression. -/
theorem reduced_class (B k N : ℕ) : ∃ p>N, ∃ M>0, p.Prime ∧ p.Coprime M ∧
    ∀ n>p, n≡p [MOD M] → ∀ i : Fin 3, k≤(tripleAt n i).primeFactors.card ∧
      ∀ d, d.Prime → d∣tripleAt n i → B<d := by
  let L := period (max B 18)
  have lp : 0 < L := ThabitShiftedPrimePeriod.period_pos _
  obtain ⟨p,pN,pp,pbig,lbound,cls,data⟩ := build B k N
  choose A u start small pos cop eq count using data
  have ap (i : Fin 3) : 0 < A i := by rcases start i with h|h <;> omega
  have aDv (i : Fin 3) : A i ∣ tripleAt p i := ⟨u i,eq i⟩
  let E (i : Fin 3) := (A i).totient
  let M := L*(E 0*E 1*E 2)
  have ep (i : Fin 3) : 0 < E i := Nat.totient_pos.mpr (ap i)
  have mp : 0 < M := Nat.mul_pos lp (Nat.mul_pos (Nat.mul_pos (ep 0) (ep 1)) (ep 2))
  have pl : p.Coprime L := pp.coprime_iff_not_dvd.mpr (fun dv => lbound.not_ge (Nat.le_of_dvd lp dv))
  have pe (i : Fin 3) : p.Coprime (E i) := by
    have sm : A i<p := (show A i≤(A i)^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (ap i)).trans_lt (small i)
    exact pp.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt ((Nat.totient_le _).trans_lt sm)) (Nat.le_of_dvd (ep i) dv))
  refine ⟨p,pN,M,mp,pp,pl.mul_right (((pe 0).mul_right (pe 1)).mul_right (pe 2)),?_⟩
  intro n large same i
  have ed : E i ∣ M := by
    apply dvd_mul_of_dvd_right _ L; fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..
  have odd : Odd (A i) := Nat.coprime_two_left.mp (((ThabitPrimeIndexTransport.properties (by omega : 7<p) i).2.coprime_two_left).of_dvd_right (aDv i))
  have step := (ThabitPrimeIndexTransport.advance (by omega : 7<p) large odd (same.of_dvd ed) i).1
  have ad := (step.dvd_iff dvd_rfl).mpr (aDv i)
  have mono := Nat.primeFactors_mono ad (ThabitPrimeIndexTransport.properties (by omega : 7<n) i).1.ne'
  have hl : L ∣ n+1 := (((same.of_dvd (show L∣M from dvd_mul_right ..)).add_right 1).dvd_iff dvd_rfl).mpr cls
  refine ⟨(count i).trans (Finset.card_le_card mono),fun d hd dv => ?_⟩
  exact (le_max_left B 18).trans_lt (ThabitShiftedPrimePeriod.rough_on_class (by omega : 7<n) hl hd (ThabitPrimeIndexTransport.product_dvd i dv))

#print axioms reduced_class
#print axioms prime_exponents
end ThabitPrimeRoughMultiplicity
