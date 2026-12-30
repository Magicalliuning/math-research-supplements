import ThabitOddDivisorGap
import Mathlib.Data.Nat.Squarefree

/-! For odd numbers a divisor sum supported on 2 and 3 forces squarefreeness. -/
namespace ThabitSmoothDivisorSums
open ArithmeticFunction

def Smooth (x : ℕ) : Prop := ∃ a b : ℕ, x ∣ 2^a * 3^b

private theorem down {d x : ℕ} (h : d ∣ x) : Smooth x → Smooth d := by
  rintro ⟨a,b,ab⟩; exact ⟨a,b,h.trans ab⟩

private abbrev G (p t : ℕ) := ∑ i ∈ Finset.range t, p^i

private theorem divides {p t u : ℕ} (h : t ∣ u) : G p t ∣ G p u := by
  obtain ⟨c,rfl⟩ := h
  induction c with
  | zero => simp [G]
  | succ c ih =>
    rw [Nat.mul_succ]
    change G p t ∣ ∑ i ∈ Finset.range (t*c+t), p^i
    rw [Finset.sum_range_add]
    simp only [pow_add, ← Finset.mul_sum]
    exact dvd_add ih (dvd_mul_left ..)

private theorem one_residue {p d : ℕ} (h : p≡1 [MOD d]) (t : ℕ) : G p t ≡ t [MOD d] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z : p^t≡1 [MOD d] := by simpa using h.pow t
    simpa only [G, Finset.sum_range_succ, Nat.succ_eq_add_one] using ih.add z

private theorem odd_prime_block {p l : ℕ} (hp : 1<p) (oddp : Odd p) (pr : l.Prime) (odd : Odd l) : ¬ Smooth (G p l) := by
  rintro ⟨a,b,dv⟩
  have p2 : p ≡ 1 [MOD 2] := Nat.odd_iff.mp oddp
  have l2 : l≡1 [MOD 2] := Nat.odd_iff.mp odd
  have od : Odd (G p l) := Nat.odd_iff.mpr ((one_residue p2 l).trans l2)
  obtain ⟨c,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ((od.coprime_two_right.pow_right a).dvd_of_dvd_mul_left dv)
  have l3 : 3≤l := by have := pr.two_le; have := Nat.odd_iff.mp odd; omega
  have size : 3 < G p l := by
    have sub : Finset.range 3 ⊆ Finset.range l := Finset.range_mono l3
    have s := Finset.sum_le_sum_of_subset (f:=fun i => p^i) sub
    norm_num [Finset.sum_range_succ] at s
    change 3 < ∑ i ∈ Finset.range l,p^i
    nlinarith [sq_nonneg p]
  have c2 : 2≤c := by by_contra! small; interval_cases c <;> simp_all
  have d9 : 9 ∣ G p l := eq ▸ Nat.pow_dvd_pow 3 c2
  by_cases hl : l=3
  · subst l
    have h : (p^2+p+1)%9=0 := by simpa [G,Finset.sum_range_succ,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using Nat.mod_eq_zero_of_dvd d9
    have reduced := (((Nat.mod_modEq p 9).pow 2).add (Nat.mod_modEq p 9)).add_right 1
    change ((p%9)^2+p%9+1)%9=(p^2+p+1)%9 at reduced
    rw [←reduced] at h
    have bound:= Nat.mod_lt p (by decide : 0<9)
    generalize p%9=z at h bound; interval_cases z <;> contradiction
  have d3 : 3 ∣ G p l := (by decide : 3∣9).trans d9
  by_cases p1 : p≡1 [MOD 3]
  · have v := (one_residue p1 l).symm.trans (Nat.modEq_zero_iff_dvd.mpr d3)
    exact hl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.modEq_zero_iff_dvd.mp v)).symm
  have v : p^l≡1 [MOD 3] := by
    have div := dvd_mul_of_dvd_left d3 (p-1)
    change 3 ∣ (∑ i ∈ Finset.range l,p^i)*(p-1) at div
    rw [geom_sum_mul_of_one_le hp.le] at div
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.le)).mpr div |>.symm
  have z := Nat.mod_lt p (by decide : 0<3)
  by_cases p0 : p%3=0
  · have h : p^l≡0 [MOD 3] := by simpa [pr.ne_zero] using (show p≡0 [MOD 3] from p0).pow l
    exact (by decide : ¬(0:ℕ)≡1 [MOD 3]) (h.symm.trans v)
  have p2' : p≡2 [MOD 3] := by change p%3=2%3; change p%3≠1%3 at p1; omega
  obtain ⟨j,hj⟩ := odd
  have minus : (2:ℕ)^l≡2 [MOD 3] := by
    rw [show l=2*j+1 by omega,pow_succ,pow_mul]
    simpa using (((by decide : (2:ℕ)^2≡1 [MOD 3]).pow j).mul_right 2)
  exact (by decide : ¬(2:ℕ)≡1 [MOD 3]) (minus.symm.trans ((p2'.pow l).symm.trans v))

private theorem four_block {p : ℕ} (hp : 1<p) (odd : Odd p) : ¬Smooth (G p 4) := by
  intro h
  have factor : p^2+1 ∣ G p 4 := ⟨p+1,by norm_num [G,Finset.sum_range_succ]; ring⟩
  obtain ⟨a,b,dv⟩ := down factor h
  have cop : (p^2+1).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro d
    have z := Nat.mod_eq_zero_of_dvd d
    have eq := ((Nat.mod_modEq p 3).pow 2).add_right 1
    change ((p%3)^2+1)%3=(p^2+1)%3 at eq; rw [←eq] at z
    have small := Nat.mod_lt p (by decide : 0<3)
    generalize p%3=i at z small; interval_cases i <;> contradiction
  obtain ⟨c,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((cop.pow_right b).dvd_of_dvd_mul_right dv)
  have c2 : 2≤c := by by_contra! small; interval_cases c <;> simp_all
  have d4 : 4∣p^2+1 := eq ▸ Nat.pow_dvd_pow 2 c2
  obtain ⟨j,rfl⟩ := odd
  obtain ⟨k,hk⟩ := d4
  ring_nf at hk; omega

/-- Every odd prime power of exponent at least two has a divisor sum with a prime divisor above three. -/
theorem prime_power {p k : ℕ} (hp : p.Prime) (odd : Odd p) (hk : 2≤k) : ¬Smooth (sigma 1 (p^k)) := by
  rw [sigma_one_apply_prime_pow hp]
  intro smooth
  change Smooth (G p (k+1)) at smooth
  by_cases h4 : 4 ∣ k+1
  · exact four_block hp.one_lt odd (down (divides h4) smooth)
  let t := if 2∣k+1 then (k+1)/2 else k+1
  have pos : 1<t := by dsimp [t]; split <;> omega
  have ot : Odd t := by dsimp [t]; rw [Nat.odd_iff]; split <;> omega
  have dt : t ∣ k+1 := by
    dsimp [t]; split
    · exact ⟨2,by omega⟩
    · exact dvd_refl _
  have pr := Nat.minFac_prime pos.ne'
  have dl := Nat.minFac_dvd t
  have ol := pr.odd_of_ne_two (fun e => by have := e ▸ dl; have := Nat.odd_iff.mp ot; omega)
  exact odd_prime_block hp.one_lt odd pr ol (down (divides (dl.trans dt)) smooth)

/-- Each prime dividing an odd number with smooth divisor sum occurs exactly once,
and its successor is also supported on 2 and 3. -/
theorem factors {x : ℕ} (odd : Odd x) (smooth : Smooth (sigma 1 x)) :
    Squarefree x ∧ ∀ p, p.Prime → p∣x → Smooth (p+1) := by
  have hx := odd.pos
  have exactFactor (p : ℕ) (hp : p.Prime) (d : p∣x) : ¬p*p∣x ∧ Smooth (p+1) := by
    obtain ⟨k,m,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
    have cop := hp.coprime_iff_not_dvd.mpr nd
    have po := hp.odd_of_ne_two (fun eq2 => by subst p; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d))
    have div : sigma 1 (p^k) ∣ sigma 1 x := by rw [eq,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left k)]; exact dvd_mul_right ..
    have sm := down div smooth
    have kpos : k≠0 := by rintro rfl; simp at eq; exact nd (eq ▸ d)
    have le : k≤1 := by by_contra! no; exact prime_power hp po (by omega) sm
    have one : k=1 := by omega
    rw [one,pow_one] at eq sm
    rw [ThabitDyadicProducts.sigma_prime hp] at sm
    refine ⟨?_,sm⟩
    rw [eq]; intro dd; exact nd (Nat.dvd_of_mul_dvd_mul_left hp.pos dd)
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,fun p pr d => (exactFactor p pr d).2⟩
  intro p pr dd
  exact (exactFactor p pr ((dvd_mul_right p p).trans dd)).1 dd

#print axioms factors
#print axioms prime_power
end ThabitSmoothDivisorSums
