import BabaiSeressMultipleForks
import BabaiSeressBlockDiameter
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Finding a sparse power by counting prime divisibilities point by point -/

namespace BabaiSeressPeriodIncidence

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressIsolatedCycles
  BabaiSeressConjectures
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A point is exceptional if the budgeted integer misses its period, or if its
period uses more than `t` of the selected primes. -/
noncomputable def exceptional (g : Perm X) (P : Finset ℕ) (E t : ℕ) : Finset X :=
  univ.filter fun x =>
    let r := minimalPeriod (g : X → X) x
    ¬r ∣ E ∨ t < (P.filter fun p => p ∣ r).card

/-- The number of prime tests that move a point, including the case that its
period does not divide the reference integer at all. -/
def weight (P : Finset ℕ) (E r : ℕ) := if r∣E then (P.filter fun p => p∣r).card else P.card

theorem sparse_of_weight (g : alternatingGroup X) (P : Finset ℕ) {E : ℕ}
    (pos : 0<E) (some : P.Nonempty)
    (primes : ∀ p ∈ P, p.Prime ∧ p ∣ orderOf g)
    (budget : 4*(∑ x : X, weight P E (minimalPeriod (g.val : X → X) x)) ≤ P.card*Fintype.card X) :
    ∃ p ∈ P, (g^(ordCompl[p] E))≠1 ∧
      4*((g^(ordCompl[p] E)).val.support.card) ≤ Fintype.card X := by
  classical
  let r (x : X) := minimalPeriod (g.val : X → X) x
  let moves (p : ℕ) (x : X) := ¬r x ∣ ordCompl[p] E
  have take (p : ℕ) : (g^(ordCompl[p] E)).val.support = univ.filter (moves p) := by
    ext x
    simp only [Perm.mem_support,mem_filter,mem_univ,true_and,Subgroup.coe_pow]
    change ¬(g.val^_) x=x ↔ ¬r x ∣ _
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,Equiv.Perm.coe_pow]; rfl
  have non (p : ℕ) (hp : p∈P) : g^(ordCompl[p] E)≠1 := fun h =>
    Nat.not_dvd_ordCompl (primes p hp).1 pos.ne' ((primes p hp).2.trans (orderOf_dvd_of_pow_eq_one h))
  by_contra! no
  have lower := sum_lt_sum_of_nonempty some (fun p hp => no p hp (non p hp))
  simp only [take,sum_const,nsmul_eq_mul,←mul_sum] at lower
  have col (x : X) : (P.filter fun p => moves p x).card ≤ weight P E (r x) := by
    unfold weight
    split_ifs with dv
    · apply card_le_card; intro p hp
      obtain ⟨pm,hin⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pm,by
        by_contra miss; exact hin (Nat.dvd_ordCompl_of_dvd_not_dvd dv miss)⟩
    · exact card_filter_le ..
  have count : (∑ p ∈ P, (univ.filter (moves p)).card) =
      ∑ x : X, (P.filter fun p => moves p x).card := by
    simp only [card_filter]; rw [sum_comm]
  have upper := sum_le_sum (s := univ) (fun x _ => col x)
  rw [←count] at upper
  exact lower.not_ge ((Nat.mul_le_mul_left 4 upper).trans budget)

theorem sparse_prime_complement (g : alternatingGroup X) (P : Finset ℕ) {E t : ℕ}
    (pos : 0<E) (some : P.Nonempty) (enough : 8*t≤P.card)
    (primes : ∀ p ∈ P, p.Prime ∧ p ∣ orderOf g)
    (few : 8*(exceptional g.val P E t).card ≤ Fintype.card X) :
    ∃ p ∈ P, (g^(ordCompl[p] E))≠1 ∧
      4*((g^(ordCompl[p] E)).val.support.card) ≤ Fintype.card X := by
  classical
  apply sparse_of_weight g P pos some primes
  let F := exceptional g.val P E t
  let r (x : X) := minimalPeriod (g.val : X → X) x
  have col (x : X) : weight P E (r x) ≤ t+(if x∈F then P.card else 0) := by
    by_cases hx : x∈F
    · rw [if_pos hx]; apply le_trans _ (Nat.le_add_left ..)
      unfold weight; split_ifs <;> first | exact card_filter_le .. | rfl
    · have good : r x ∣ E ∧ (P.filter fun p => p∣r x).card≤t := by
        simpa [F,exceptional,r,not_or] using hx
      simpa [weight,good.1,hx] using good.2
  have upper := sum_le_sum (s := univ) (fun x _ => col x)
  rw [sum_add_distrib] at upper
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,univ_inter] at upper
  have h₁ := Nat.mul_le_mul_left (Fintype.card X) enough
  have h₂ := Nat.mul_le_mul_right P.card few
  change 8*F.card*P.card ≤ _ at h₂
  change 4*(∑ x, weight P E (r x))≤_
  nlinarith only [upper,h₁,h₂]

/-- The same anchor works for every permutation prescribed on the small tuple.
Both factors come from one odd-order class and have the specified action on the pins. -/
theorem prescribe_differences {I M : Type*} [Fintype I] [Fintype M]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤) (pin : M ↪ X)
    (a : Perm M) {m : ℕ} (mo : Odd m) (three : 3∣m) (period : a^m=1)
    (room : Fintype.card M+3*Fintype.card I+2≤Fintype.card X)
    (u : I ↪ Rest pin) :
    let n := Fintype.card X
    let k := Fintype.card I
    let j := Fintype.card M
    let B := 2*n^(j+2*k)+m*n^(j+3*k+1)
    ∃ c : alternatingGroup X, Odd (orderOf c) ∧ Short S B c ∧
      (∀ i, c.val (pin i)=pin (a i)) ∧ ∀ σ : Perm I, ∃ b : alternatingGroup X,
      IsConj c b ∧ Short S B b ∧ (∀ i, b.val (pin i)=pin (a i)) ∧
      (∀ i, (c⁻¹*b).val (u i)=(u (σ i)).val) ∧ orderOf σ ∣ orderOf (c⁻¹*b) := by
  classical
  obtain ⟨g,go,get,_⟩ := BabaiSeressMultipleForks.tuple_differences (I := I) gen pin a mo three period room
  have size : Fintype.card (Rest pin)=Fintype.card X-Fintype.card M := by
    rw [Fintype.card_subtype_compl (fun x => x∈univ.map pin),Fintype.card_coe,card_map,card_univ]
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (show Fintype.card I≤Fintype.card (Rest u) by
    rw [Fintype.card_subtype_compl (fun x => x∈univ.map u),Fintype.card_coe,card_map,card_univ,size]; omega)
  let v := e.trans (Embedding.subtype _)
  have sep (i j : I) : u i≠v j := fun eq => (e j).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  obtain ⟨c,gc,cc,cp,hit⟩ := get u v sep
  have ord : orderOf g=orderOf c := by
    obtain ⟨h,hh⟩ := gc; exact SemiconjBy.orderOf_eq h.val hh
  refine ⟨c,ord ▸ go,cc,cp,fun σ => ?_⟩
  obtain ⟨b,gb,bc,bp,action⟩ := get u (σ.toEmbedding.trans v) (fun i j => sep i (σ j))
  have diff (i : I) : (c⁻¹*b).val (u i)=(u (σ i)).val := by
    apply c.val.injective; change c.val (c.val.symm (b.val (u i)))=_
    rw [apply_symm_apply,action,hit]; rfl
  exact ⟨b,gc.symm.trans gb,bc,bp,diff,
    BabaiSeressMarkedSquare.order_dvd_of_pins (u.trans (Embedding.subtype _)) _ σ diff⟩

/-- All prime powers up to `A * floor(log₂ n)` may be included in a single
polynomial-size exponent, even when the number of distinct periods grows. -/
theorem logarithmic_lcm (A n : ℕ) (pos : 0<n) :
    Nat.lcmUpto (A*Nat.log 2 n) ≤ n^(10*A) := by
  let k := A*Nat.log 2 n
  have cost := Chebyshev.psi_le_const_mul_self (x := (k : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at cost
  have ln : Real.log 4+4≤10*Real.log 2 := by
    have eq : Real.log 4=2*Real.log 2 := by
      convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
    rw [eq]; linarith [Real.log_two_gt_d9]
  have bound := Nat.pow_log_le_self 2 pos.ne'
  have logs := Real.log_le_log (show 0<((2:ℝ)^Nat.log 2 n) by positivity)
    (show (2:ℝ)^Nat.log 2 n≤n by exact_mod_cast bound)
  rw [Real.log_pow] at logs
  have Epos : 0<(Nat.lcmUpto k : ℝ) := by exact_mod_cast Nat.lcmUpto_pos k
  have Npos : 0<(n:ℝ) := by exact_mod_cast pos
  have done : (Nat.lcmUpto k : ℝ) ≤ (n:ℝ)^(10*A) := by
    apply (Real.log_le_log_iff Epos (pow_pos Npos _)).mp
    rw [Real.log_pow]
    calc
      _ ≤ (Real.log 4+4)*(k:ℝ) := cost
      _ ≤ (10*Real.log 2)*(k:ℝ) := mul_le_mul_of_nonneg_right ln (by positivity)
      _ = (10*A:ℕ)*((Nat.log 2 n:ℝ)*Real.log 2) := by dsimp [k]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left logs (by positivity)
  exact_mod_cast done

theorem period_dvd_lcm_iff {r K : ℕ} (hr : 0<r) (hK : 0<K) :
    r ∣ Nat.lcmUpto K ↔ ∀ p ∈ r.primeFactors, p^(r.factorization p)≤K := by
  rw [←Nat.factorization_le_iff_dvd hr.ne' (Nat.lcmUpto_ne_zero K)]
  constructor
  · intro h p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    apply (Nat.le_log_iff_pow_le pp.one_lt hK.ne').mp
    simpa only [←Nat.factorization_lcmUpto K pp] using h p
  · intro h p
    by_cases hp : p∈r.primeFactors
    · have pp := Nat.prime_of_mem_primeFactors hp
      rw [Nat.factorization_lcmUpto K pp]
      exact (Nat.le_log_iff_pow_le pp.one_lt hK.ne').mpr (h p hp)
    · have zero : r.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
      simp only [zero,Nat.zero_le]

/-- The cutoff applies to individual prime powers. A point's full period can
be much larger than the cutoff. Both the element and the successful power
are measured in the original alphabet. -/
theorem diameter_of_smooth_periods (A B : ℕ) : ∃ C : ℕ, ∀ n : ℕ,
    0<A*Nat.log 2 n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
    ∀ g : alternatingGroup (Fin n), Short S (n^B) g →
    ∀ (P : Finset ℕ) (t : ℕ), P.Nonempty → 8*t≤P.card → P⊆(orderOf g).primeFactors →
    8*(univ.filter (fun x : Fin n =>
      let r := minimalPeriod (g.val : Fin n → Fin n) x
      (∃ p ∈ r.primeFactors, A*Nat.log 2 n < p^(r.factorization p)) ∨
        t < (P.filter fun p => p∣r).card)).card ≤ n →
    ∃ e : ℕ, e≤n^(10*A) ∧ g^e≠1 ∧ Short S (n^(B+10*A)) (g^e) ∧
      4*(g^e).val.support.card≤n ∧ (cayleyGraph S).diam≤n^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} (B+10*A)
  refine ⟨C,fun n cutoff S gen g gc P t some enough primes few => ?_⟩
  have np : 0<n := by by_contra! z; obtain rfl := Nat.eq_zero_of_le_zero z; simp at cutoff
  let E := Nat.lcmUpto (A*Nat.log 2 n)
  have periodPos (x : Fin n) : 0 < minimalPeriod (g.val : Fin n → Fin n) x := by
    apply Nat.pos_of_dvd_of_pos _ (orderOf_pos g.val)
    apply isPeriodicPt_iff_minimalPeriod_dvd.mp
    change g.val^[orderOf g.val] x=x; rw [← Perm.coe_pow,pow_orderOf_eq_one]; rfl
  have few' : 8*(exceptional g.val P E t).card≤Fintype.card (Fin n) := by
    simpa only [exceptional,E,Fintype.card_fin,period_dvd_lcm_iff (periodPos _) cutoff,
      not_forall,Classical.not_imp,exists_prop,not_le] using few
  obtain ⟨p,_,non,small⟩ := sparse_prime_complement g P (Nat.lcmUpto_pos _) some enough
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (primes hp),Nat.dvd_of_mem_primeFactors (primes hp)⟩) few'
  let e := ordCompl[p] E
  have cap : e≤n^(10*A) := (Nat.ordCompl_le E p).trans (logarithmic_lcm A n np)
  have powCost (j : ℕ) : Short S (n^B*j) (g^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [pow_succ,Nat.mul_succ] using short_mul ih gc
  have cost : Short S (n^(B+10*A)) (g^e) := by
    rw [pow_add]; exact short_mono (Nat.mul_le_mul_left _ cap) (powCost _)
  exact ⟨e,cap,non,cost,by simpa using small,by
    simpa using (finish (Fin n) S gen (by simpa using np) _ non (by simpa using cost) (Or.inl small))⟩

/-- A single difference, selected before `E`, `t` and the subset of primes,
works for all comparisons. The integers up to which powers are tested are
measured in the original generating set. -/
theorem diameter_or_exceptional_periods (k D : ℕ) : ∃ C : ℕ,
    ∀ n : ℕ, 46≤n → 12+3*k≤n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S=⊤ → ∀ pin : Fin 7 ⊕ Fin 3 ↪ Fin n, ∀ u : Fin k ↪ Rest pin,
    ∃ c : alternatingGroup (Fin n), Odd (orderOf c) ∧ ∀ σ : Perm (Fin k),
      ∃ b : alternatingGroup (Fin n), IsConj c b ∧
        (∀ i, c.val (pin (.inl i))=pin (.inl (finRotate 7 i))) ∧
        (∀ i, c.val (pin (.inr i))=pin (.inr (finRotate 3 i))) ∧
        (∀ i, b.val (pin i)=c.val (pin i)) ∧
        let d := c⁻¹*b
        Short S (n^(12+3*k)) d ∧ (∀ i, d.val (u i)=(u (σ i)).val) ∧
        ((cayleyGraph S).diam≤n^C ∨ ∀ (E t : ℕ) (P : Finset ℕ),
          0<E → E≤n^D → P.Nonempty → 8*t≤P.card → P⊆(orderOf σ).primeFactors →
            n<8*(exceptional d.val P E t).card) := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} (12+3*k+D)
  refine ⟨C,fun n large room S gen pin u => ?_⟩
  let a := (finRotate 7).sumCongr (finRotate 3)
  have period : a^21=1 := by
    have p : finRotate 7^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,show finRotate 7^7=1 by decide,one_pow]
    have q : finRotate 3^21=1 := by rw [show (21:ℕ)=3*7 by decide,pow_mul,show finRotate 3^3=1 by decide,one_pow]
    change ((sumCongrHom _ _) (finRotate 7,finRotate 3))^21=1
    rw [←map_pow,show (finRotate 7,finRotate 3)^21=1 from Prod.ext p q,map_one]
  obtain ⟨c,odd,cc,cp,choose⟩ := prescribe_differences gen pin a (by decide : Odd 21)
    (by decide) period (by simp; omega) u
  refine ⟨c,odd,fun σ => ?_⟩
  obtain ⟨b,conj,bc,bp,hits,order⟩ := choose σ
  let d := c⁻¹*b
  have both := short_mul (short_inv cc) bc
  simp only [Fintype.card_fin,Fintype.card_sum] at both
  have cost : Short S (n^(12+3*k)) d := by
    apply short_mono _ both
    have h := Nat.pow_le_pow_right (by omega : 0<n) (show 7+3+2*k ≤ 7+3+3*k+1 by omega)
    calc
      _ ≤ 46*n^(7+3+3*k+1) := by omega
      _ ≤ n*n^(7+3+3*k+1) := Nat.mul_le_mul_right _ large
      _ = n^(12+3*k) := by rw [←pow_succ']; congr 1; omega
  refine ⟨b,conj,fun i => cp (.inl i),fun i => cp (.inr i),
    fun i => (bp i).trans (cp i).symm,cost,hits,?_⟩
  by_cases easy : (cayleyGraph S).diam≤n^C
  · exact Or.inl easy
  right; intro E t P pos within some enough primes
  by_contra! few
  obtain ⟨p,_,non,small⟩ := sparse_prime_complement d P pos some enough
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (primes hp),
      (Nat.dvd_of_mem_primeFactors (primes hp)).trans order⟩) (by rw [Fintype.card_fin]; exact few)
  have powers (e : ℕ) : Short S (n^(12+3*k)*e) (d^e) := by
    induction e with
    | zero => intro x; simp
    | succ e ih => simpa only [pow_succ,Nat.mul_succ] using short_mul ih cost
  have bound : n^(12+3*k)*(ordCompl[p] E)≤n^(12+3*k+D) := by
    rw [pow_add n (12+3*k) D]; exact Nat.mul_le_mul_left _ ((Nat.ordCompl_le E p).trans within)
  apply easy
  simpa using (finish (Fin n) S gen (by simp; omega) _ non
    (by simpa using short_mono bound (powers _)) (Or.inl (by simpa using small)))

end BabaiSeressPeriodIncidence

#print axioms BabaiSeressPeriodIncidence.sparse_prime_complement
#print axioms BabaiSeressPeriodIncidence.sparse_of_weight
#print axioms BabaiSeressPeriodIncidence.prescribe_differences
#print axioms BabaiSeressPeriodIncidence.logarithmic_lcm
#print axioms BabaiSeressPeriodIncidence.period_dvd_lcm_iff
#print axioms BabaiSeressPeriodIncidence.diameter_of_smooth_periods
#print axioms BabaiSeressPeriodIncidence.diameter_or_exceptional_periods
