import OMAReductions.R_oeis_a248036_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Fixed witnesses on the square-prime slices n=a*p² of Sun's A248036. -/

namespace A248036FixedWitness

private abbrev σ := ArithmeticFunction.sigma 1
def Witness (n m : ℕ) : Prop := 0 < m ∧ m+n ∣ σ m^2+σ n^2

private theorem sigma_square {p : ℕ} (hp : p.Prime) : σ (p^2) = 1+p+p^2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private def linear (a b s : ℤ) : ℤ := 2*a*(a-b)*s^2
private def constant (a b s t : ℤ) : ℤ := s^2*((a-b)^2-a*b)+a^2*t^2

def resultant (a b s t : ℤ) : ℤ :=
  a*(constant a b s t)^2 + b*(linear a b s)^2

private theorem eliminate (a b p s t : ℤ)
    (h : b+a*p^2 ∣ t^2+(s*(1+p+p^2))^2) : b+a*p^2 ∣ resultant a b s t := by
  obtain ⟨k,hk⟩ := h
  let l := linear a b s
  let c := constant a b s t
  let u := a*p+a-b
  let d := b+a*p^2
  have e : l*p+c = d*(a^2*k-s^2*(d+2*u+a)) := by
    dsimp [l,c,u,d,linear,constant]
    linear_combination a^2*hk
  refine ⟨l^2+a*(c-l*p)*(a^2*k-s^2*(d+2*u+a)),?_⟩
  calc
    resultant a b s t = l^2*d+a*(c-l*p)*(l*p+c) := by
      dsimp [resultant,l,c,d]
      ring
    _ = _ := by rw [e]; dsimp [d]; ring

theorem fixed_divisor {a b p : ℕ} (hp : p.Prime) (hc : a.Coprime p)
    (h : Witness (a*p^2) b) :
    (b:ℤ)+(a:ℤ)*(p:ℤ)^2 ∣ resultant a b (σ a) (σ b) := by
  have hv := h.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),
    sigma_square hp] at hv
  exact eliminate _ _ _ _ _ (by exact_mod_cast hv)

theorem resultant_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < resultant a b (σ a) (σ b) := by
  have hs : 0 < (σ a : ℤ) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 a ha.ne'
  have hia : 0 < (a:ℤ) := by exact_mod_cast ha
  have hib : 0 < (b:ℤ) := by exact_mod_cast hb
  have hdiff : (a:ℤ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hl : linear a b (σ a) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hia.ne') hdiff) (pow_ne_zero _ hs.ne')
  exact add_pos_of_nonneg_of_pos (mul_nonneg hia.le (sq_nonneg _))
    (mul_pos hib (sq_pos_of_ne_zero hl))

private theorem coprime_large {a p : ℕ} (ha : 0<a) (hp : p.Prime) (h : a<p) :
    a.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact fun hd => (Nat.not_le_of_lt h) (Nat.le_of_dvd ha hd)

/-- Only finitely many primes can occur when the coefficient and witness differ,
including the finitely many primes dividing a. -/
theorem off_diagonal_bounded {a b : ℕ} (ha : 0<a) (hb : 0<b) (hne : a ≠ b) :
    ∀ p : ℕ, p.Prime → Witness (a*p^2) b →
      p ≤ max a (resultant a b (σ a) (σ b)).toNat := by
  intro p hp h
  by_cases small : p ≤ a
  · exact small.trans (Nat.le_max_left _ _)
  have hc := coprime_large ha hp (by omega)
  have le := Int.le_of_dvd (resultant_pos ha hb hne) (fixed_divisor hp hc h)
  have hp1 : p ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hp.one_lt.le]
  have hp2 : p ≤ b+a*p^2 := by nlinarith [Nat.mul_le_mul_right (p^2) ha]
  have cast : (p:ℤ) ≤ (b:ℤ)+(a:ℤ)*(p:ℤ)^2 := by exact_mod_cast hp2
  have bp := cast.trans le
  omega

def poly (p : ℕ) := (p+1)^2+1

theorem diagonal_iff {a p : ℕ} (ha : 0<a) (hp : p.Prime) (hc : a.Coprime p) :
    Witness (a*p^2) a ↔ a ∣ σ a^2*poly p := by
  rw [Witness,and_iff_right ha,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),sigma_square hp]
  rw [show a+a*p^2=(p^2+1)*a by ring,
    show σ a^2+(σ a*(1+p+p^2))^2=(p^2+1)*(σ a^2*poly p) by dsimp [poly]; ring,
    Nat.mul_dvd_mul_iff_left (by positivity)]

/-- Cancel the common factor of the coefficient and its squared divisor sum. -/
theorem reduced_diagonal_iff {a p : ℕ} (ha : 0<a) (hp : p.Prime) (hc : a.Coprime p) :
    Witness (a*p^2) a ↔ a / (a.gcd (σ a^2)) ∣ poly p := by
  let s := σ a^2
  let g := a.gcd s
  have hg : 0<g := Nat.gcd_pos_of_pos_left s ha
  have cop : (a/g).Coprime (s/g) := Nat.coprime_div_gcd_div_gcd hg
  have ea : g*(a/g)=a := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left a s)]
  have es : g*(s/g)=s := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right a s)]
  rw [diagonal_iff ha hp hc]
  change (a ∣ s*poly p) ↔ a/g ∣ poly p
  calc
    (a ∣ s*poly p) ↔ g*(a/g) ∣ g*((s/g)*poly p) := by rw [ea,←mul_assoc,es]
    _ ↔ a/g ∣ poly p := (Nat.mul_dvd_mul_iff_left hg).trans cop.dvd_mul_left

private theorem congruence {a p r : ℕ} (h : p ≡ r [MOD a]) :
    (a ∣ σ a^2*poly p) ↔ (a ∣ σ a^2*poly r) := by
  have one : 1 ≡ 1 [MOD a] := Nat.ModEq.refl 1
  have eq := (show σ a^2 ≡ σ a^2 [MOD a] from Nat.ModEq.refl _).mul
    (((h.add one).pow 2).add one)
  exact ⟨fun hz => Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hz)),
    fun hz => Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr hz))⟩

/-- An exact finite test for unboundedly many prime inputs at fixed a,b. -/
theorem unbounded_iff {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ Witness (a*p^2) b) ↔
      a=b ∧ ∃ r<a, a.Coprime r ∧ a ∣ σ a^2*poly r := by
  constructor
  · intro hits
    have eq : a=b := by
      by_contra hne
      obtain ⟨p,hl,hp,hw⟩ := hits (max a (resultant a b (σ a) (σ b)).toNat)
      exact (Nat.not_le_of_lt hl) (off_diagonal_bounded ha hb hne p hp hw)
    subst b
    obtain ⟨p,hl,hp,hw⟩ := hits a
    have hc := coprime_large ha hp hl
    refine ⟨rfl,p%a,Nat.mod_lt _ ha,?_,?_⟩
    · change a.gcd (p%a)=1
      exact (Nat.gcd_comm a (p%a)).trans ((Nat.gcd_rec a p).symm.trans hc)
    · exact (congruence (show p ≡ p%a [MOD a] by simp [Nat.ModEq])).mp ((diagonal_iff ha hp hc).mp hw)
  · rintro ⟨rfl,r,_,hc,hdiv⟩ B
    obtain ⟨p,hl,hp,heq⟩ := Nat.forall_exists_prime_gt_and_modEq (max a B) ha.ne' hc.symm
    have pa := (Nat.le_max_left a B).trans_lt hl
    exact ⟨p,(Nat.le_max_right a B).trans_lt hl,hp,
      (diagonal_iff ha hp (coprime_large ha hp pa)).mpr ((congruence heq).mpr hdiv)⟩

theorem two_on_twice_squares {p : ℕ} (hp : p.Prime) : ¬Witness (2*p^2) 2 := by
  by_cases h2 : p=2
  · subst p
    unfold Witness
    decide +kernel
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr (Ne.symm h2)
  have odd : p ≡ 1 [MOD 2] := hp.eq_two_or_odd.resolve_left h2
  intro h
  have hd := (congruence odd).mp ((diagonal_iff (by decide) hp hc).mp h)
  exact (by decide +kernel : ¬2 ∣ σ 2^2*poly 1) hd

/-- The fixed witness 2 occurs only finitely often on each square-prime slice,
for every choice of positive coefficient. -/
theorem two_bounded {a : ℕ} (ha : 0<a) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → Witness (a*p^2) 2 → p ≤ B := by
  by_cases eq : a=2
  · subst a
    exact ⟨0,fun _ hp h => (two_on_twice_squares hp h).elim⟩
  · exact ⟨_,off_diagonal_bounded ha (by decide : 0<2) eq⟩

private theorem sigma_25 : σ 25 = 31 := by decide +kernel

theorem twentyfive_iff {p : ℕ} (hp : p.Prime) :
    Witness (25*p^2) 25 ↔ p%25=6 ∨ p%25=17 := by
  by_cases h5 : p=5
  · subst p
    unfold Witness
    decide +kernel
  have hc : Nat.Coprime 25 p := by
    change Nat.Coprime (5^2) p
    exact ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5)).pow_left _
  rw [diagonal_iff (by decide) hp hc,congruence (show p ≡ p%25 [MOD 25] by simp [Nat.ModEq]),sigma_25]
  have bound := Nat.mod_lt p (by decide : 0<25)
  generalize p%25=r at *
  interval_cases r <;> decide +kernel

theorem twentyfive_unbounded :
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ Witness (25*p^2) 25 := by
  apply (unbounded_iff (by decide : 0<25) (by decide : 0<25)).mpr
  exact ⟨rfl,6,by decide,by decide,by decide +kernel⟩

end A248036FixedWitness

#print axioms A248036FixedWitness.fixed_divisor
#print axioms A248036FixedWitness.resultant_pos
#print axioms A248036FixedWitness.off_diagonal_bounded
#print axioms A248036FixedWitness.diagonal_iff
#print axioms A248036FixedWitness.reduced_diagonal_iff
#print axioms A248036FixedWitness.unbounded_iff
#print axioms A248036FixedWitness.two_on_twice_squares
#print axioms A248036FixedWitness.two_bounded
#print axioms A248036FixedWitness.twentyfive_iff
#print axioms A248036FixedWitness.twentyfive_unbounded
