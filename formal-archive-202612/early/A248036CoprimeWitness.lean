import A248036PrimePowers
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Two constructions for coprime witnesses at primes 3 modulo 4, and bounds
on two finite searches. OEIS A248036, with σ the positive divisor sum. -/

namespace A248036CoprimeWitness
open A248036PrimePowers
private abbrev σ := ArithmeticFunction.sigma 1

private theorem sigma_prime {q : ℕ} (hq : q.Prime) : σ q = q+1 := by
  simpa [Finset.sum_range_succ,add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq)

private theorem eliminate_linear (a r q s t : ℤ) :
    (a*r+q ∣ a^2*((s*(r+1))^2+t^2)) ↔ (a*r+q ∣ s^2*(q-a)^2+a^2*t^2) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v-s^2*(a*r+2*a-q),?_⟩
    linear_combination hv
  · rintro ⟨v,hv⟩
    refine ⟨v+s^2*(a*r+2*a-q),?_⟩
    linear_combination hv

/-- For a fixed cofactor a, enumerate divisors of the right-hand constant
and retain those with prime offset (d−q)/a coprime to a. -/
theorem cofactor_iff {q a r : ℕ} (ha : 0<a) (hle : a≤q) (hq : q.Prime) (hr : r.Prime)
    (hc : a.Coprime q) (har : a.Coprime r) :
    Witness q (a*r) ↔ a*r+q ∣ (σ a)^2*(q-a)^2+a^2*(q+1)^2 := by
  have co : (a*r+q).Coprime (a^2) := by
    have h : a.Coprime (a*r+q) := by simpa [Nat.Coprime] using hc
    exact h.symm.pow_right _
  rw [Witness,and_iff_right (Nat.mul_pos ha hr.pos),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime har,sigma_prime hr,sigma_prime hq,
    ←co.dvd_mul_left]
  zify [hle]
  exact eliminate_linear a r q (σ a) (q+1)

private theorem four_forces_even {x y : ℕ} (h : 4 ∣ x^2+y^2) : 2 ∣ x ∧ 2 ∣ y := by
  have xx : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have yy : y ≡ y%4 [MOD 4] := by simp [Nat.ModEq]
  have hxy := ((xx.pow 2).add (yy.pow 2)).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
  have table : ∀ a b : Fin 4, (a.val^2+b.val^2) % 4 = 0 →
      a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide +kernel
  have H := table ⟨x%4,Nat.mod_lt _ (by decide)⟩ ⟨y%4,Nat.mod_lt _ (by decide)⟩ hxy
  dsimp at H
  omega

/-- Divisibility of a sum of two squares by an even power of two. -/
theorem square_power_iff (h x y : ℕ) :
    2^(2*h) ∣ x^2+y^2 ↔ 2^h ∣ x ∧ 2^h ∣ y := by
  constructor
  · induction h generalizing x y with
    | zero => simp
    | succ h ih =>
      intro hv
      have four : 4 ∣ x^2+y^2 := (show 2^2 ∣ 2^(2*(h+1)) from pow_dvd_pow _ (by omega)).trans hv
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := four_forces_even four
      rw [show 2^(2*(h+1))=4*2^(2*h) by rw [show 2*(h+1)=2+2*h by omega,pow_add]; rfl,
        show (2*u)^2+(2*v)^2=4*(u^2+v^2) by ring,Nat.mul_dvd_mul_iff_left (by decide)] at hv
      obtain ⟨hu,hv⟩ := ih u v hv
      rw [pow_succ']
      exact ⟨Nat.mul_dvd_mul_left 2 hu,Nat.mul_dvd_mul_left 2 hv⟩
  · rintro ⟨⟨u,hx⟩,⟨v,hy⟩⟩
    refine ⟨u^2+v^2,?_⟩
    rw [hx,hy,show 2^(2*h)=(2^h)^2 by rw [←pow_mul,Nat.mul_comm h 2]]
    ring

theorem power_two_iff {q m h : ℕ} (hq : q.Prime) (hm : 0 < m) (he : m+q=2^(2*h)) :
    Witness q m ↔ 2^h ∣ σ m ∧ 2^h ∣ q+1 := by
  rw [Witness,and_iff_right hm,he,sigma_prime hq,square_power_iff]

/-- An odd prime cannot divide a positive power of two. -/
theorem coprime_of_sum_pow_two {q m t : ℕ} (hq : q.Prime) (oddq : Odd q) (he : m+q=2^t) :
    q.Coprime m := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hm
  have h2 := (Nat.coprime_two_right.mpr oddq).pow_right t
  have hd : q ∣ 2^t := he ▸ dvd_add hm (dvd_refl q)
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt (dvd_refl _) hd h2

theorem power_two_cutoff {q m s t : ℕ} (hq : q.Prime) (hw : Witness q m)
    (hn : ¬2^(s+1) ∣ q+1) (he : m+q=2^t) : t ≤ 2*s+1 := by
  by_contra! h
  have dv := hw.2
  rw [he,sigma_prime hq] at dv
  have hd := (show 2^(2*(s+1)) ∣ 2^t from pow_dvd_pow _ (by omega)).trans dv
  exact hn ((square_power_iff (s+1) _ _).mp hd).2

theorem infinitely_many_missed (B : ℕ) :
    ∃ q > B, q.Prime ∧ q%8=3 ∧ ∀ m t : ℕ, Witness q m → m+q ≠ 2^t := by
  obtain ⟨q,hl,hq,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 32) (q:=8) (a:=3) (by decide) (by decide)
  have h8 : q%8=3 := hr
  refine ⟨q,(Nat.le_max_left B 32).trans_lt hl,hq,h8,?_⟩
  intro m t hw he
  have h := power_two_cutoff (s:=2) hq hw (by norm_num; omega) he
  have hb := Nat.pow_le_pow_right (by decide : 0<2) h
  have ql := (Nat.le_max_right B 32).trans_lt hl
  norm_num at hb
  omega

/-- Both base and exponent are bounded for exponents at least three,
without factoring σ(r^k) by direct enumeration of its divisors. -/
theorem high_power_bound {n r j : ℕ} (hn : 0<n) (hr : r.Prime) (hw : Witness n (r^(j+2))) :
    r^j ≤ (n+1)^2+(σ n)^2 := by
  have h' : Witness (r^(j+2)) n := by
    exact ⟨hn,by simpa [add_comm] using hw.2⟩
  have ob := prime_power_obstruction hr h'
  have positive : 0<(r*n+1)^2+((r-1)*σ n)^2 := by positivity
  have le := Nat.le_of_dvd positive ob
  have hr1 := hr.one_lt.le
  have h1 : r*n+1 ≤ r*(n+1) := by nlinarith
  have h2 : (r-1)*σ n ≤ r*σ n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have bound : r^(j+2) ≤ r^2*((n+1)^2+(σ n)^2) := by
    calc
      _ ≤ n+r^(j+2) := by omega
      _ ≤ _ := le
      _ ≤ (r*(n+1))^2+(r*σ n)^2 := by gcongr
      _ = _ := by ring
  rw [pow_add,mul_comm (r^j)] at bound
  exact Nat.le_of_mul_le_mul_left bound (pow_pos hr.pos 2)

theorem example_12671 : Nat.Prime 12671 ∧ (12671%4=3) ∧
    Nat.Coprime 12671 3713 ∧ Witness 12671 3713 := by
  have hq : Nat.Prime 12671 := by norm_num1
  have h47 : Nat.Prime 47 := by decide
  have h79 : Nat.Prime 79 := by decide
  have sum : σ 3713=48*80 := by
    change σ (47*79)=_
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 47 79),
      sigma_prime h47,sigma_prime h79]
  refine ⟨hq,by decide,by decide,(power_two_iff (h:=7) hq (by decide) (by decide)).mpr ?_⟩
  rw [sum]
  decide

theorem example_907 : Nat.Coprime 907 (2*313343) ∧ Witness 907 (2*313343) := by
  refine ⟨by decide,(cofactor_iff (by decide : 0<2) (by decide) (by norm_num1)
    (by norm_num1 : Nat.Prime 313343) (by decide) (by decide)).mpr ?_⟩
  decide +kernel

/-- Trial division up to the square root keeps even the larger witness-prime
certificates in the trusted kernel. -/
private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt+1)).all fun d => decide (d<2 ∨ ¬d ∣ p)

private theorem prime_of_trial {p : ℕ} (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1,fun d hd hb => ?_⟩
  exact (h.2 d (by omega)).resolve_left (by omega)

private def certified (q : ℕ) : ℕ × ℕ → Bool
  | (a,r) => if a=0 then decide (1<r ∧ r<q ∧ r ∣ q) else
    trialPrime r && decide (1<a ∧ a≤q ∧ a.Coprime q ∧ a.Coprime r ∧ q.Coprime (a*r) ∧
      a*r+q ∣ σ a^2*(q-a)^2+a^2*(q+1)^2)

private def checkRows (q : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (q=11003)
  | w::tail => certified q w && checkRows (q+4) tail

private def HasCompositeWitness (q : ℕ) : Prop :=
  ∃ a r : ℕ, 1<a ∧ r.Prime ∧ q.Coprime (a*r) ∧ Witness q (a*r)

private theorem certified_witness (q a r : ℕ) (hp : q.Prime) (hv : certified q (a,r) = true) :
    HasCompositeWitness q := by
  by_cases h0 : a=0
  · simp only [certified,if_pos h0,decide_eq_true_eq] at hv
    have := (Nat.dvd_prime hp).mp hv.2.2
    omega
  · simp only [certified,if_neg h0,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hpr,h1,hle,hc,har,hqr,hd⟩ := hv
    have hr := prime_of_trial hpr
    exact ⟨a,r,h1,hr,hqr,(cofactor_iff (by omega) hle hp hr hc har).mpr hd⟩

private theorem cover (rs : List (ℕ × ℕ)) (start q : ℕ) (h : checkRows start rs = true)
    (hp : q.Prime) (lo : start≤q) (hi : q≤11000) (hmod : start%4=q%4) :
    HasCompositeWitness q := by
  induction rs generalizing start with
  | nil => simp [checkRows] at h; omega
  | cons w tail ih =>
    obtain ⟨a,r⟩ := w
    simp only [checkRows,Bool.and_eq_true] at h
    by_cases eq : start=q
    · subst start
      exact certified_witness q a r hp h.1
    · exact ih (start+4) h.2 (by omega) (by omega)

-- The row for q=10003+4*i is (a,r). Zero a marks a factor proving q composite.
private def records : List (ℕ × ℕ) := [
  (0,7), (5,773), (0,3), (0,5), (0,43), (0,3), (0,37), (0,7),
  (0,3), (9,1429), (0,11), (0,3), (0,19), (0,5), (0,3), (0,29),
  (5,761), (0,3), (0,5), (11,1187), (0,3), (0,7), (23,419), (0,3),
  (27,1709), (9,373), (0,3), (57,52361), (0,5), (0,3), (0,53), (0,13),
  (0,3), (0,5), (5,4481), (0,3), (0,73), (17,89), (0,3), (5,1733),
  (3,647), (0,3), (0,7), (0,5), (0,3), (0,17), (0,61), (0,3),
  (0,5), (0,7), (0,3), (0,59), (23,563), (0,3), (0,11), (17,809),
  (0,3), (0,13), (0,5), (0,3), (9,263), (55,1567), (0,3), (0,5),
  (11,509), (0,3), (3,1013), (23,199), (0,3), (0,19), (0,7), (0,3),
  (0,41), (0,5), (0,3), (7,1783), (0,11), (0,3), (0,5), (0,17),
  (0,3), (0,23), (17,1637), (0,3), (0,7), (8,557), (0,3), (0,11),
  (0,5), (0,3), (0,43), (0,7), (0,3), (0,5), (0,97), (0,3),
  (0,13), (2,1307), (0,3), (9,1549), (0,101), (0,3), (0,29), (0,5),
  (0,3), (0,7), (23,797), (0,3), (0,5), (0,11), (0,3), (0,31),
  (0,7), (0,3), (14,251), (20,71), (0,3), (0,37), (0,5), (0,3),
  (0,11), (18,29), (0,3), (0,5), (27,83), (0,3), (0,7), (0,23),
  (0,3), (0,67), (0,17), (0,3), (5,281), (0,5), (0,3), (0,13),
  (0,53), (0,3), (0,5), (5,227), (0,3), (5,1193), (0,11), (0,3),
  (0,71), (0,19), (0,3), (0,7), (0,5), (0,3), (0,23), (5,431),
  (0,3), (0,5), (0,7), (0,3), (3,107183), (68,1151), (0,3), (9,139),
  (0,29), (0,3), (3,83), (0,5), (0,3), (2,6779), (17,1697), (0,3),
  (0,5), (0,59), (0,3), (15,47), (5,353), (0,3), (0,13), (0,7),
  (0,3), (55,1399), (0,5), (0,3), (5,1709), (0,17), (0,3), (0,5),
  (29,1559), (0,3), (0,11), (0,13), (0,3), (0,7), (0,47), (0,3),
  (3,2251), (0,5), (0,3), (0,41), (0,7), (0,3), (0,5), (5,1913),
  (0,3), (0,101), (0,19), (0,3), (0,31), (0,79), (0,3), (14,1583),
  (0,5), (0,3), (0,7), (17,2657), (0,3), (0,5), (31,503), (0,3),
  (10,571), (0,7), (0,3), (0,11), (5,521), (0,3), (27,1759), (0,5),
  (0,3), (27,1723), (0,13), (0,3), (0,5), (0,61), (0,3), (0,7),
  (0,17), (0,3), (17,149), (0,31), (0,3), (0,47), (0,5), (0,3),
  (0,19), (0,11), (0,3), (0,5), (14,461), (0,3), (17,1913), (0,29),
  (0,3), (0,17)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem table_valid : checkRows 10003 records = true := by decide +kernel

theorem interval_10000_11000 {q : ℕ} (hp : q.Prime) (hmod : q%4=3)
    (lo : 10000≤q) (hi : q≤11000) :
    ∃ a r : ℕ, 1<a ∧ r.Prime ∧ q.Coprime (a*r) ∧ Witness q (a*r) :=
  cover records 10003 q table_valid hp (by omega) hi (by omega)

end A248036CoprimeWitness

#print axioms A248036CoprimeWitness.cofactor_iff
#print axioms A248036CoprimeWitness.square_power_iff
#print axioms A248036CoprimeWitness.power_two_iff
#print axioms A248036CoprimeWitness.coprime_of_sum_pow_two
#print axioms A248036CoprimeWitness.power_two_cutoff
#print axioms A248036CoprimeWitness.infinitely_many_missed
#print axioms A248036CoprimeWitness.high_power_bound
#print axioms A248036CoprimeWitness.example_12671
#print axioms A248036CoprimeWitness.example_907

#print axioms A248036CoprimeWitness.interval_10000_11000
