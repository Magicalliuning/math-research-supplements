import ThabitPrimeSieve
import Mathlib.Data.Nat.PrimeFin

/-! Congruence classes of Thābit triples contain terms with arbitrarily many
simultaneous distinct prime factors. The induction preserves every residue in
a specified odd modulus and gives each of the three terms a new factor. -/
namespace ThabitRoughComposite

private theorem more_factors {x y : ℕ} (hx : 1 < x) (hlt : x < y)
    (h : x ≡ y [MOD x^2]) : x.primeFactors.card < y.primeFactors.card := by
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hlt.le).mp h
  have eq : y=x*(1+x*c) := by
    calc y = x+(y-x) := by omega
         _ = x*(1+x*c) := by rw [hc]; ring
  have gc : 0<c := by by_contra! hc0; simp [show c=0 by omega] at eq; omega
  let u := 1+x*c
  have hu : 1 < u := by dsimp [u]; have := Nat.mul_pos (by omega : 0<x) gc; omega
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
  have hxy : x ∣ y := ⟨u,eq⟩
  have py : p ∣ y := by rw [eq]; exact dvd_mul_of_dvd_right hpu _
  have px : ¬p ∣ x := by
    intro d; have hxc := dvd_mul_of_dvd_left d c
    exact hp.not_dvd_one ((Nat.dvd_add_left hxc).mp hpu)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono hxy (by omega),?_⟩
  intro same
  have pm := Nat.mem_primeFactors.mpr ⟨hp,py,by omega⟩
  rw [←same] at pm; exact px (Nat.mem_primeFactors.mp pm).2.1

private def a (i : Fin 3) : ℕ := ![384, 768, 294912] i
private def b (i : Fin 3) : ℕ := ![1, 1, 2] i

/-- At index `t` the three entries correspond to the upstream exponent `t+8`. -/
def member (i : Fin 3) (t : ℕ) := a i * 2^(b i*t) - 1

private theorem a_pos (i : Fin 3) : 2 < a i := by fin_cases i <;> decide
private theorem a_even (i : Fin 3) : 2 ∣ a i := by fin_cases i <;> decide
private theorem b_pos (i : Fin 3) : 0 < b i := by fin_cases i <;> decide

private theorem member_big (i : Fin 3) (t : ℕ) : 1 < member i t := by
  have := Nat.le_mul_of_pos_right (a i) (Nat.two_pow_pos (b i*t)); have := a_pos i
  unfold member; omega

private theorem member_odd (i : Fin 3) (t : ℕ) : Odd (member i t) := by
  have d := dvd_mul_of_dvd_left (a_even i) (2^(b i*t))
  have := member_big i t; unfold member at *; exact Nat.odd_iff.mpr (by omega)

private theorem member_lt (i : Fin 3) {t u : ℕ} (h : t<u) : member i t < member i u := by
  have p := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (Nat.mul_lt_mul_of_pos_left h (b_pos i))
  have := Nat.mul_lt_mul_of_pos_left p (by have := a_pos i; omega : 0<a i)
  have := member_big i t; unfold member at *; omega

private theorem period (i : Fin 3) {m : ℕ} (hm : Odd m) (t z : ℕ) :
    member i (t+m.totient*z) ≡ member i t [MOD m] := by
  have p := (Nat.ModEq.pow_totient hm.coprime_two_left).pow (b i*z)
  rw [one_pow,←pow_mul] at p
  have eq : b i*(t+m.totient*z)=b i*t+m.totient*(b i*z) := by ring
  have same := (p.mul_left (2^(b i*t))).mul_left (a i)
  rw [mul_one,←pow_add,←eq] at same
  have p1 := member_big i (t+m.totient*z); have p2 := member_big i t
  unfold member at *; apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel (by omega : 1≤a i*2^(b i*(t+m.totient*z))),
    Nat.sub_add_cancel (by omega : 1≤a i*2^(b i*t))] using same

/-- Every prescribed odd-modulus residue pattern attained by a triple recurs
with arbitrarily many distinct prime divisors in each of its three entries. -/
theorem lift (m seed count : ℕ) (hm : Odd m) : ∃ t ≥ seed+count,
    ∀ i, member i t ≡ member i seed [MOD m] ∧ count ≤ (member i t).primeFactors.card := by
  induction count with
  | zero => exact ⟨seed,by omega,fun _ => ⟨Nat.ModEq.refl _,Nat.zero_le _⟩⟩
  | succ count ih =>
    obtain ⟨t,ht,old⟩ := ih
    let D := m*∏ i : Fin 3, (member i t)^2
    have po (s : Finset (Fin 3)) : Odd (∏ i ∈ s, (member i t)^2) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.prod_insert hj]; exact (member_odd j t).pow.mul ih
    have oddD : Odd D := hm.mul (po Finset.univ)
    have inc := Nat.totient_pos.mpr oddD.pos
    refine ⟨t+D.totient,by omega,fun i => ?_⟩
    have per := period i oddD t 1; rw [mul_one] at per
    have divM : m ∣ D := dvd_mul_right ..
    have divX : (member i t)^2 ∣ D := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => (member j t)^2) (Finset.mem_univ i)) _
    have grow := more_factors (member_big i t) (member_lt i (by omega : t<t+D.totient)) (per.of_dvd divX).symm
    exact ⟨(per.of_dvd divM).trans (old i).1, (old i).2.trans_lt grow⟩

#print axioms lift
/-- The three factors tested in the upstream existence question. -/
def tripleAt (n : ℕ) : Fin 3 → ℕ :=
  ![ThabitNumber.thabitNumber (n-1), ThabitNumber.thabitNumber n, ThabitPrimeSieve.third n]

private theorem member_eq (i : Fin 3) (t : ℕ) : member i t = tripleAt (t+8) i := by
  fin_cases i
  · change 384*2^(1*t)-1=3*2^(t+8-1)-1
    rw [one_mul,show t+8-1=t+7 by omega,pow_add]; congr 1; ring
  · change 768*2^(1*t)-1=3*2^(t+8)-1
    rw [one_mul,pow_add]; congr 1; ring
  · change 294912*2^(2*t)-1=9*2^(2*(t+8)-1)-1
    rw [show 2*(t+8)-1=2*t+15 by omega,pow_add]; congr 1; ring

/-- For arbitrary cutoffs there is a whole arithmetic progression above `N`
on which every entry has at least `k` distinct prime divisors, all above `B`. -/
theorem rough_composite_progression (B k N : ℕ) : ∃ start > N, ∃ step > 0,
    ∀ j (i : Fin 3), k ≤ (tripleAt (start+step*j) i).primeFactors.card ∧
      ∀ p ∈ (tripleAt (start+step*j) i).primeFactors, B < p := by
  classical
  let M := ∏ u ∈ Finset.range (B+1), (2*u+1)
  have po (s : Finset ℕ) : Odd (∏ u ∈ s, (2*u+1)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hs ih => rw [Finset.prod_insert hs]; exact (show Odd (2*u+1) from ⟨u,rfl⟩).mul ih
  have oddM : Odd M := po _
  obtain ⟨n,hn,hn7,rough⟩ := ThabitPrimeSieve.escape B (N+8)
  let seed := n-8
  have se : seed+8=n := by dsimp [seed]; omega
  have seed_rough (i : Fin 3) {p : ℕ} (hpB : p≤B) (hp : p.Prime) : ¬p ∣ member i seed := by
    rw [member_eq,se]; have h := rough p hpB hp
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨t,ht,base⟩ := lift M seed k oddM
  let D := M * ∏ i : Fin 3, member i t
  have fp (s : Finset (Fin 3)) : Odd (∏ i ∈ s, member i t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hs ih => rw [Finset.prod_insert hs]; exact (member_odd i t).mul ih
  have oddD : Odd D := oddM.mul (fp Finset.univ)
  refine ⟨t+8,by omega,D.totient,Nat.totient_pos.mpr oddD.pos,fun j i => ?_⟩
  rw [show t+8+D.totient*j=(t+D.totient*j)+8 by omega, ←member_eq]
  have per := period i oddD t j
  have dx : member i t ∣ D := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun l => member l t) (Finset.mem_univ i)) _
  have divides := (per.dvd_iff dx).mpr dvd_rfl
  refine ⟨(base i).2.trans (Finset.card_le_card (Nat.primeFactors_mono divides
    (by have := member_big i (t+D.totient*j); omega))), ?_⟩
  intro p pf; by_contra! hpB
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp pf
  by_cases p2 : p=2
  · subst p; have := Nat.odd_iff.mp (member_odd i (t+D.totient*j)); omega
  obtain ⟨v,ev⟩ := hp.odd_of_ne_two p2
  have pv : p ∣ M := by
    rw [ev]; exact Finset.dvd_prod_of_mem (fun u => 2*u+1) (Finset.mem_range.mpr (by omega))
  have congr := (per.of_dvd (show M ∣ D from dvd_mul_right ..)).trans (base i).1
  exact seed_rough i hpB hp ((congr.dvd_iff pv).mp hd)

#print axioms rough_composite_progression
end ThabitRoughComposite
