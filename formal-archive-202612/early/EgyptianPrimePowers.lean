import FormalConjectures.ErdosProblems.«292»
import OMAStatements.S_oeis_a092671
import Mathlib

/-! Egyptian fractions with largest denominator a small multiple of a prime power.
The obstruction specializes the prime-layer cancellation argument of Greg Martin,
*Denser Egyptian fractions*, Lemma 9. -/

namespace EgyptianPrimePowers
open Finset Erdos292

private lemma low_sum (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (S : Finset ℕ)
    (hs : ∀ d ∈ S, 0 < d ∧ ¬ p^k ∣ d) :
    ¬ p^k ∣ (∑ d ∈ S, (1:ℚ)/d).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1)
      (one_lt_pow₀ hp.one_lt hk.ne')]
  | @insert d S hd ih =>
    rw [sum_insert hd]
    have hu := hs d (mem_insert_self ..)
    have hv := ih fun z hz => hs z (mem_insert_of_mem hz)
    let a := ((1:ℚ)/d).den
    let b := (∑ z ∈ S, (1:ℚ)/z).den
    have ha : ¬ p^k ∣ a := by simpa [a, one_div, Rat.inv_natCast_den_of_pos hu.1] using hu.2
    have va : a.factorization p < k := lt_of_not_ge (fun h =>
      ha ((hp.pow_dvd_iff_le_factorization (Rat.den_ne_zero _)).2 h))
    have vb : b.factorization p < k := lt_of_not_ge (fun h =>
      hv ((hp.pow_dvd_iff_le_factorization (Rat.den_ne_zero _)).2 h))
    intro bad
    have v := (hp.pow_dvd_iff_le_factorization
      (Nat.lcm_ne_zero (Rat.den_ne_zero _) (Rat.den_ne_zero _))).1
        (bad.trans (Rat.add_den_dvd_lcm _ _))
    change k ≤ (a.lcm b).factorization p at v
    rw [Nat.factorization_lcm (Rat.den_ne_zero _) (Rat.den_ne_zero _)] at v
    change k ≤ max (a.factorization p) (b.factorization p) at v
    omega

/-- Clearing the terms divisible by `p^k` forces their scaled numerator to be a multiple of `p`. -/
theorem layer_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (S B : Finset ℕ) (hs : S ⊆ Icc 1 m) (hsum : ∑ d ∈ S, (1:ℚ)/d = 1)
    (hb : ∀ d ∈ S, p^k ∣ d ↔ d ∈ B) (a c : ℕ)
    (he : (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) * (c * (p^k:ℕ) : ℕ) = a) :
    p ∣ a := by
  classical
  let U := S.filter fun d => ¬ p^k ∣ d
  let r : ℚ := 1 - ∑ d ∈ U, (1:ℚ)/d
  have hU : ¬ p^k ∣ r.den := by
    change ¬ p^k ∣ ((1:ℕ) - ∑ d ∈ U, (1:ℚ)/d : ℚ).den
    rw [Rat.natCast_sub_den]
    exact low_sum p k hp hk U fun d hd =>
      ⟨(mem_Icc.mp (hs (mem_filter.mp hd).1)).1, (mem_filter.mp hd).2⟩
  have eqf : S.filter (fun d => p^k ∣ d) = B.filter (fun d => d ∈ S) := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨(hb d h.1).mp h.2,h.1⟩,fun h => ⟨h.2,(hb d h.2).mpr h.1⟩⟩
  have eqr : (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) = r := by
    rw [← sum_filter, ← eqf]
    apply eq_sub_of_add_eq
    rwa [sum_filter_add_sum_filter_not]
  rw [eqr] at he
  change r * ((c * p^k : ℕ) : ℚ) = a at he
  have ee : (r.num : ℚ) * (c*p^k : ℕ) = (a:ℚ) * r.den := by
    have hh := r.num_div_den
    have hh' := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp hh
    rw [hh', ←he]
    ring
  have ei : r.num * (c*p^k : ℕ) = (a:ℤ) * r.den := by exact_mod_cast ee
  have dn : p^k ∣ a*r.den := by
    have di : ((p^k:ℕ):ℤ) ∣ (a:ℤ)*r.den := by
      refine ⟨r.num*c, ?_⟩
      rw [←ei]
      push_cast
      ring
    exact_mod_cast di
  by_contra h
  exact hU (((hp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_left dn)

/-- Reprove the existing prime-power variant by taking a single term in the top layer. -/
theorem prime_power_excluded : type_of% @Erdos292.erdos_292.variants.prime_pow := by
  rintro n ⟨S,hs,hm,hsum⟩ primePower
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp primePower
  let q := p^k
  have hq : 0 < q := pow_pos hp.pos _
  have hb (d) (hd : d ∈ S) : p^k ∣ d ↔ d ∈ ({q} : Finset ℕ) := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hs hd)
    simp only [mem_singleton]
    exact ⟨fun div => hi.antisymm (Nat.le_of_dvd lo div), fun e => e ▸ dvd_rfl⟩
  have dv : p ∣ 1 := layer_dvd hp hk S {q} hs hsum hb 1 1 (by
    change (∑ d ∈ ({q} : Finset ℕ), if d ∈ S then (1:ℚ)/d else 0) * ((1*q:ℕ):ℚ) = 1
    have eq : q ∈ S := hm
    simp [eq, show (q:ℚ) ≠ 0 by positivity])
  exact hp.not_dvd_one dv


private lemma multiple {m q d : ℕ} (hq : 0 < q) (hd : 0 < d) (upper : d ≤ m*q)
    (h : q ∣ d) : ∃ i : ℕ, 0 < i ∧ i ≤ m ∧ d = i*q := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i, Nat.pos_of_mul_pos_left hd, Nat.le_of_mul_le_mul_left
    (by simpa [Nat.mul_comm] using upper) hq, Nat.mul_comm _ _⟩

theorem two_necessary {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (mem : 2*p^k ∈ A) : p=3 := by
  let q := p^k
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨S, hs, hm, hsum⟩ := mem
  change 2*q ∈ S at hm
  let B : Finset ℕ := {q,2*q}
  have hb (d) (h : d ∈ S) : p^k ∣ d ↔ d ∈ B := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hs h)
    constructor
    · intro div
      obtain ⟨i,hi₀,hi₂,rfl⟩ := multiple (m:=2) hq lo hi div
      interval_cases i <;> simp [B]
    · simp only [B, mem_insert, mem_singleton]
      rintro (rfl | rfl) <;> simp [q]
  have ne : q ≠ 2*q := by omega
  have nq : (q:ℚ) ≠ 0 := by positivity
  by_cases h : q ∈ S
  · have dv : p ∣ 3 := layer_dvd hp hk S B hs hsum hb 3 2 (by
      change (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) * ((2*q:ℕ):ℚ) = 3
      simp [B,ne,h,hm]
      field_simp
      norm_num)
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp dv
  · have dv : p ∣ 1 := layer_dvd hp hk S B hs hsum hb 1 2 (by
      change (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) * ((2*q:ℕ):ℚ) = 1
      simp [B,h,hm]
      field_simp)
    exact False.elim (hp.not_dvd_one dv)

theorem three_necessary {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (mem : 3*p^k ∈ A) : p=2 ∨ p=5 ∨ p=11 := by
  let q := p^k
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨S, hs, hm, hsum⟩ := mem
  change 3*q ∈ S at hm
  let B : Finset ℕ := {q,2*q,3*q}
  have hb (d) (h : d ∈ S) : p^k ∣ d ↔ d ∈ B := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hs h)
    constructor
    · intro div
      obtain ⟨i,hi₀,hi₃,rfl⟩ := multiple (m:=3) hq lo hi div
      interval_cases i <;> simp [B]
    · simp only [B, mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl) <;> simp [q]
  have ne₁ : q ≠ 2*q := by omega
  have ne₂ : q ≠ 3*q := by omega
  have ne₃ : 2*q ≠ 3*q := by omega
  have nq : (q:ℚ) ≠ 0 := by positivity
  let a : ℕ := (if q ∈ S then 6 else 0) + (if 2*q ∈ S then 3 else 0) + 2
  have dv : p ∣ a := layer_dvd hp hk S B hs hsum hb a 6 (by
    change (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) * ((6*q:ℕ):ℚ) = a
    by_cases h : q ∈ S <;> by_cases h' : 2*q ∈ S <;>
      simp [B,a,ne₁,ne₂,ne₃,h,h',hm] <;> field_simp <;> ring)
  have vals : a=2 ∨ a=5 ∨ a=8 ∨ a=11 := by
    simp only [a]; split <;> split <;> decide
  rcases vals with v|v|v|v <;> rw [v] at dv <;>
    have := Nat.le_of_dvd (by decide) dv <;>
    interval_cases p <;> norm_num at *

private lemma replace_max {n m : ℕ} (hn : n ∈ A) (T : Finset ℕ)
    (bounds : ∀ d ∈ T, n < d ∧ d ≤ m) (hm : m ∈ T)
    (sumT : ∑ d ∈ T, (1:ℚ)/d = 1/n) : m ∈ A := by
  obtain ⟨S,hs,hn,he⟩ := hn
  have hnm := (bounds m hm).1
  refine ⟨S.erase n ∪ T, union_subset ?_ ?_, mem_union_right _ hm, ?_⟩
  · exact (erase_subset n S).trans (hs.trans (Icc_subset_Icc_right hnm.le))
  · exact fun d hd => mem_Icc.mpr ⟨by have := (bounds d hd).1; omega, (bounds d hd).2⟩
  · rw [sum_union (disjoint_left.mpr fun d hd ht =>
        ((bounds d ht).1.not_ge (mem_Icc.mp (hs (mem_of_mem_erase hd))).2)),
      sumT, sum_erase_add _ _ hn, he]

private lemma six : 6 ∈ A := by
  refine ⟨{2,3,6}, by decide, by decide, ?_⟩
  norm_num

/-- The doubling operation is due to van Doorn (Erdős 292). -/
private lemma double_mem {n : ℕ} (hn : n ∈ A) (hn' : 1 < n) : 2*n ∈ A := by
  obtain ⟨S,hS,hm,hs⟩ := hn
  simp at hs
  have h1 : 1 ∉ S := fun c => by
    simpa [hs] using single_lt_sum (f := fun k : ℕ => (1:ℚ)/k) hn'.ne' c hm
      (by positivity) (by simp)
  refine ⟨insert 2 (S.image (2*·)), by grind, by simp [hm], ?_⟩
  rw [sum_insert (by simpa using h1), sum_image (by simp)]
  norm_num [← sum_mul, hs]

theorem two_three_pow (k : ℕ) : 2*3^(k+1) ∈ A := by
  induction k with
  | zero => exact six
  | succ k ih =>
    let q := 3^(k+1)
    have hq : 0 < q := pow_pos (by decide) _
    have nq : (q:ℚ) ≠ 0 := by positivity
    have next : 6*q ∈ A := by
      apply replace_max (n:=2*q) ih {3*q,6*q}
      · intro d hd
        simp only [mem_insert,mem_singleton] at hd
        rcases hd with rfl|rfl <;> omega
      · simp
      · simp [show 3*q ≠ 6*q by omega]
        field_simp
        ring
    convert next using 1
    dsimp only [q]
    rw [pow_succ 3 (k+1)]
    ring

private lemma ladder {p : ℕ} (hp : 0 < p)
    (step : ∀ q : ℕ, 0 < q → 6*q ∈ A → 3*(p*q) ∈ A) :
    ∀ k : ℕ, 3*p^(k+1) ∈ A := by
  have aux (k : ℕ) : 6*p^k ∈ A := by
    induction k with
    | zero => simpa using six
    | succ k ih =>
      have hq := pow_pos hp k
      have hprod := Nat.mul_pos hp hq
      have out := double_mem (step _ hq ih) (by omega)
      convert out using 1
      rw [pow_succ]
      ring
  intro k
  simpa [pow_succ,Nat.mul_comm] using step _ (pow_pos hp k) (aux k)

theorem three_five_pow (k : ℕ) : 3*5^(k+1) ∈ A := by
  apply ladder (by decide) _ k
  intro q hq mem
  have nq : (q:ℚ) ≠ 0 := by positivity
  apply replace_max mem {10*q,15*q}
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> omega
  · simp [show 3*(5*q) = 15*q by omega]
  · simp [show 10*q ≠ 15*q by omega]
    field_simp
    ring

theorem three_eleven_pow (k : ℕ) : 3*11^(k+1) ∈ A := by
  apply ladder (by decide) _ k
  intro q hq mem
  have nq : (q:ℚ) ≠ 0 := by positivity
  apply replace_max mem {11*q,22*q,33*q}
  · intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> omega
  · simp [show 3*(11*q) = 33*q by omega]
  · simp [show 11*q ≠ 22*q by omega, show 11*q ≠ 33*q by omega, show 22*q ≠ 33*q by omega]
    field_simp
    ring

theorem three_two_pow (k : ℕ) : 3*2^(k+1) ∈ A := by
  induction k with
  | zero => exact six
  | succ k ih =>
    have h := double_mem ih (by have := pow_pos (by decide : 0 < 2) (k+1); omega)
    convert h using 1
    rw [pow_succ 2 (k+1)]
    ring

theorem two_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    2*p^k ∈ A ↔ p=3 := by
  refine ⟨two_necessary hp hk, ?_⟩
  rintro rfl
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact two_three_pow a

theorem three_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    3*p^k ∈ A ↔ p=2 ∨ p=5 ∨ p=11 := by
  refine ⟨three_necessary hp hk, ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rintro (rfl|rfl|rfl)
  · exact three_two_pow a
  · exact three_five_pow a
  · exact three_eleven_pow a


private def numerators (m : ℕ) : Finset ℤ :=
  (Ico 1 m).powerset.image fun (T : Finset ℕ) =>
    (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num

private theorem numerators_small :
    numerators 1 = {1} ∧ numerators 2 = {1,3} ∧ numerators 3 = {1,4,5,11} := by
  decide +kernel

private lemma criterion {p m : ℕ} :
    (∃ T ⊆ Ico 1 m, (p:ℤ) ∣ (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num) ↔
      ∃ z ∈ numerators m, (p:ℤ) ∣ z := by
  constructor
  · rintro ⟨T,hT,hd⟩
    exact ⟨_, mem_image_of_mem _ (mem_powerset.mpr hT), hd⟩
  · rintro ⟨z,hz,hd⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
    exact ⟨T, mem_powerset.mp hT, hd⟩

/-- The biconditional in Jon E. Schoenfield's OEIS A092671 problem holds for every
prime power divisor with quotient at most three. -/
theorem schoenfield_small {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (he : 0 < e)
    (hd : p^e ∣ n) (hm : n / p^e ≤ 3) :
    OMA.S_oeis_a092671.InA092671 n ↔
      ∃ T ⊆ Ico 1 (n / p^e), (p:ℤ) ∣ (1/((n / p^e : ℕ):ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  obtain ⟨m,rfl⟩ := hd
  have hq := pow_pos hp.pos e
  rw [Nat.mul_div_cancel_left _ hq] at hm ⊢
  change p^e*m ∈ A ↔ _
  rw [Nat.mul_comm,criterion]
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < p^e*m)
  have no1 : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have d3 : ((p:ℤ) ∣ 3) ↔ p=3 := by exact_mod_cast Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)
  have d5 : ((p:ℤ) ∣ 5) ↔ p=5 := by exact_mod_cast Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)
  have d11 : ((p:ℤ) ∣ 11) ↔ p=11 := by exact_mod_cast Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)
  have d4 : ((p:ℤ) ∣ 4) ↔ p=2 := by
    change ((p:ℤ) ∣ ((4:ℕ):ℤ)) ↔ _
    rw [Int.natCast_dvd_natCast]
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide) h
      interval_cases p <;> norm_num at *
    · rintro rfl
      decide
  obtain ⟨one,two,three⟩ := numerators_small
  interval_cases m
  · have no : p^e ∉ A := fun h => prime_power_excluded _ h ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩)
    simp [one,no,no1]
  · simp [two,two_iff hp he,no1,d3]
  · simp [three,three_iff hp he,no1,d4,d5,d11]

end EgyptianPrimePowers

#print axioms EgyptianPrimePowers.layer_dvd
#print axioms EgyptianPrimePowers.prime_power_excluded
#print axioms EgyptianPrimePowers.two_iff
#print axioms EgyptianPrimePowers.three_iff
#print axioms EgyptianPrimePowers.two_three_pow
#print axioms EgyptianPrimePowers.three_two_pow
#print axioms EgyptianPrimePowers.three_five_pow
#print axioms EgyptianPrimePowers.three_eleven_pow

#print axioms EgyptianPrimePowers.schoenfield_small

