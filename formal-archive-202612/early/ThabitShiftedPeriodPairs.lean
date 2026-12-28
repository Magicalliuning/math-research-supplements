import ThabitShiftedPrimePeriod

/-! Bound the log of the lcm of the prime predecessors by a sum over prime pairs
q and mq+1. Higher prime powers contribute at most the Chebyshev difference. -/
namespace ThabitShiftedPeriodPairs
open Finset Nat Real Chebyshev
open ThabitShiftedPrimePeriod (period)

private theorem divides_lcmUpto (k : ℕ) : period k ∣ Nat.lcmUpto k := by
  apply Finset.lcm_dvd
  intro p hp
  have h := Finset.mem_filter.mp hp
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by have := h.2.two_le; omega,by have := Finset.mem_range.mp h.1; omega⟩)

private theorem occurs {k q : ℕ} (prime : q.Prime) (dv : q ∣ period k) :
    ∃ p ≤ k, p.Prime ∧ q ∣ p-1 := by
  let S := (Finset.range (k+1)).filter Nat.Prime
  have all : period k ∣ ∏ p ∈ S, (p-1) := Finset.lcm_dvd (fun p hp => Finset.dvd_prod_of_mem _ hp)
  obtain ⟨p,mem,hit⟩ := (prime.prime.dvd_finsetProd_iff _).mp (dv.trans all)
  have h := Finset.mem_filter.mp mem
  exact ⟨p,by have := Finset.mem_range.mp h.1; omega,h.2,hit⟩

noncomputable def pairs (k b : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE k).filter fun q => b < q ∧ ∃ m ∈ Finset.Icc 1 (k/(b+1)), (m*q+1).Prime

private theorem support {k b q : ℕ} (mem : q ∈ (period k).primeFactors) :
    q ∈ Nat.primesLE b ∪ pairs k b := by
  have qp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨p,pk,pp,m,hm⟩ := occurs qp (Nat.dvd_of_mem_primeFactors mem)
  by_cases low : q≤b
  · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨low,qp⟩)
  · have pbig := pp.two_le
    have mp : 0 < m := by
      by_contra! z
      have mz : m = 0 := by omega
      simp [mz] at hm
      omega
    have lt : q≤k := (Nat.le_of_dvd (by omega : 0<p-1) ⟨m,hm⟩).trans (by omega)
    have mb : m*(b+1) ≤ k := (Nat.mul_le_mul_left m (by omega : b+1≤q)).trans (by rw [Nat.mul_comm,←hm]; omega)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨lt,qp⟩,by omega,m,Finset.mem_Icc.mpr ⟨mp,(Nat.le_div_iff_mul_le (by omega)).mpr mb⟩,by rwa [Nat.mul_comm,←hm,Nat.sub_add_cancel pp.one_le]⟩)

private theorem log_bound {d k : ℕ} (pos : 0<d) (dv : d∣Nat.lcmUpto k) :
    Real.log d ≤ psi k - theta k + ∑ q ∈ d.primeFactors, Real.log q := by
  let absent := Nat.primesLE k \ d.primeFactors
  have sub : d.primeFactors ⊆ Nat.primesLE k := Nat.primeFactors_lcmUpto k ▸ Nat.primeFactors_mono dv (Nat.lcmUpto_ne_zero k)
  have prop {q : ℕ} (h : q∈absent) : q∈Nat.primesLE k := (Finset.mem_sdiff.mp h).1
  have abspos : 0<∏ q ∈ absent,q := Finset.prod_pos fun q h => (Nat.prime_of_mem_primesLE (prop h)).pos
  have cop : d.Coprime (∏ q ∈ absent,q) := Nat.coprime_prod_right_iff.mpr (by
    intro q h
    have qp := Nat.prime_of_mem_primesLE (prop h)
    exact (qp.coprime_iff_not_dvd.mpr (fun hd => (Finset.mem_sdiff.mp h).2 (qp.mem_primeFactors hd pos.ne'))).symm)
  have da : (∏ q ∈ absent,q) ∣ Nat.lcmUpto k :=
    (Finset.prod_dvd_prod_of_subset absent (Nat.primesLE k) id (fun _ h => prop h)).trans (Nat.primorial_dvd_lcmUpto k)
  have le := Nat.le_of_dvd (Nat.lcmUpto_pos k) (cop.mul_dvd_of_dvd_of_dvd dv da)
  have hlog := Real.log_le_log (by exact_mod_cast Nat.mul_pos pos abspos) (by exact_mod_cast le : ((d*(∏ q ∈ absent,q):ℕ):ℝ) ≤ Nat.lcmUpto k)
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast pos.ne') (by exact_mod_cast abspos.ne'),Nat.cast_prod,Real.log_prod (by intro q h; exact_mod_cast (Nat.prime_of_mem_primesLE (prop h)).ne_zero),←psi_eq_log_lcmUpto] at hlog
  have eq := Finset.sum_sdiff (f:=fun q : ℕ => Real.log q) sub
  change (∑ q ∈ absent,Real.log q)+(∑ q ∈ d.primeFactors,Real.log q)=_ at eq
  rw [theta_eq_sum_primesLE_log]; linarith

theorem upper (k b : ℕ) : Real.log (period k) ≤ psi k - theta k + theta b + (pairs k b).card*Real.log k := by
  classical
  have h := log_bound (ThabitShiftedPrimePeriod.period_pos k) (divides_lcmUpto k)
  have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => Real.log q) (fun q h => support (k:=k) (b:=b) h) (fun q _ _ => Real.log_natCast_nonneg q)
  have disj : Disjoint (Nat.primesLE b) (pairs k b) := Finset.disjoint_left.mpr (fun q hq h => (Finset.mem_filter.mp h).2.1.not_ge (Nat.le_of_mem_primesLE hq))
  rw [Finset.sum_union disj] at u
  have pair : ∑ q ∈ pairs k b,Real.log q ≤ (pairs k b).card*Real.log k := by
    calc _ ≤ ∑ _q ∈ pairs k b, Real.log k := Finset.sum_le_sum (fun q hq => Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos) (by exact_mod_cast Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1))
         _ = _ := by simp
  rw [theta_eq_sum_primesLE_log b]; linarith

#print axioms upper
end ThabitShiftedPeriodPairs
