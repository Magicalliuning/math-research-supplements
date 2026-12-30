import ListDual

/-! A pair of rational price lists differing only at position six.
The small certificates below are independent integer data. A single
pair applies to all seven tests after omitting any one of five indices.
All comparisons are checked by ordinary Lean kernel reduction. -/
noncomputable section
open Set
namespace Qutrit.CommonList.Five

abbrev ZVec := Fin 3 → ℤ
abbrev ZPair := ZVec × ZVec
def realVec (p : ZVec) : Triple := fun i => (p i : ℝ)
def realPair (P : ZPair) : Param := (realVec P.1,realVec P.2)

def imass (p : ZVec) : ℤ := p 0^2 + p 1^2 + p 2^2
def iboth (P : ZPair) : ℤ := imass P.1 + imass P.2
def istep (i : Fin 8) (j : Fin 9) : ℤ := if j.val ≤ i.val then 1 else 0
def icharge (d e : Fin 9) (p : ZVec) (i : Fin 8) : ℤ :=
  let x := istep i;
  -(x 8*p 0^2 + x e*p 1^2 + x 3*p 2^2 -
   (x 0-x 7)*(p 0*p 1) - (x 1-x d)*(p 0*p 2) - (x 2-x 4)*(p 1*p 2))

def iscore (P : ZPair) (i : Fin 8) : ℤ :=
  icharge 5 6 P.1 i + icharge 6 5 P.2 i

theorem cast_mass (P : ZPair) : (iboth P : ℝ) = both (realPair P) := by
  simp [iboth,imass,both,mass,realPair,realVec]

theorem cast_step (i : Fin 8) (j : Fin 9) : (istep i j : ℝ) = step i j := by
  unfold istep step
  split <;> simp

theorem cast_charge (d e : Fin 9) (p : ZVec) (i : Fin 8) :
    (icharge d e p i : ℝ) = charge d e (realVec p) i := by
  simp [icharge,charge,halfForm,cast_step,realVec]

theorem cast_score (P : ZPair) (i : Fin 8) :
    (iscore P i : ℝ) = score (realPair P) i := by
  simp [iscore,score,realPair,cast_charge]

def numer (raised : Bool) : Fin 8 → ℤ :=
  ![40800000,69600000,89939950,75503950,55164000,
    if raised then 28684001 else 28684000,-2636000,-43436050]

def fees (raised : Bool) : Fees := fun i => (numer raised i : ℝ) / 101036000

def base : ZPair := (![120,90,57],![120,80,63])

def removed : Fin 5 → Fin 8 := ![0,1,4,5,6]

def bank : Fin 5 → ZPair :=
  ![(![1199973441,900000000,570016179],![1200032386,800000000,629987212]),
    (![1200000118,900000123,570000000],![1200000000,800000039,629999944]),
    (![1200000000,899992500,569990500],![1199980000,799992583,630000000]),
    (![1200001000,900000000,570000525],![1199999000,800000000,629999525]),
    (![1199966945,899978616,569985678],![1200000000,800000000,629997370])]

def support : Finset (Fin 8) := Finset.univ.image removed

theorem card_support : support.card = 5 := by decide
theorem base_ok : 0 < iboth base ∧ ∀ i, numer false i * iboth base ≤
    101036000 * iscore base i := by decide

set_option maxHeartbeats 1000000 in
theorem bank_ok : ∀ k, 0 < iboth (bank k) ∧ ∀ i, i ≠ removed k →
    numer true i * iboth (bank k) < 101036000 * iscore (bank k) i := by decide

theorem pay_integer {P : ZPair} {t : Bool} {S : Mask} (hp : 0 < iboth P)
    (h : ∀ i ∈ S, numer t i * iboth P ≤ 101036000 * iscore P i) :
    ValidOn S (fees t) := by
  let p := realPair P
  have hp' : 0 < both p := by
    unfold p; rw [← cast_mass]; exact_mod_cast hp
  let c := (Real.sqrt (both p))⁻¹
  have hc : c^2 = (both p)⁻¹ := by
    rw [show c = (Real.sqrt (both p))⁻¹ from rfl,inv_pow, Real.sq_sqrt hp'.le]
  apply envelope_valid
  refine ⟨(c • p.1,c • p.2),?_,?_⟩
  · simp only [both,mass_scale,← mul_add]
    change c^2 * both p = 1
    rw [hc,inv_mul_cancel₀ hp'.ne']
  intro i hi
  have hh : (numer t i : ℝ) * both p ≤ 101036000 * score p i := by
    unfold p; rw [← cast_mass,← cast_score]
    exact_mod_cast h i hi
  change (numer t i : ℝ) / 101036000 ≤ charge 5 6 (c • p.1) i + charge 6 5 (c • p.2) i
  rw [charge_scale,charge_scale,← mul_add,hc,← div_eq_inv_mul]
  apply (div_le_div_iff₀ (by norm_num) hp').mpr
  rw [mul_comm _ (101036000:ℝ)]
  exact hh

theorem baseline : Valid (fees false) := by
  rw [← valid_univ]
  exact pay_integer base_ok.1 (fun i _ => base_ok.2 i)

theorem missing_one {S : Mask} {k : Fin 5} (h : removed k ∉ S) :
    ValidOn S (fees true) := by
  exact pay_integer (bank_ok k).1 (fun i hi => ((bank_ok k).2 i (fun e => h (e ▸ hi))).le)

theorem all_four (T : Finset (Fin 8)) (ht : T.card ≤ 4) :
    ValidOn (↑T) (fees true) := by
  by_cases h : ∀ k, removed k ∈ T
  · have hs : support ⊆ T := by
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      exact h k
    have hh := Finset.card_le_card hs
    rw [card_support] at hh
    omega
  push Not at h
  obtain ⟨k,hk⟩ := h
  exact missing_one (k := k) hk

#print axioms cast_score
#print axioms base_ok
#print axioms bank_ok
#print axioms pay_integer
#print axioms baseline
#print axioms all_four
end Qutrit.CommonList.Five
