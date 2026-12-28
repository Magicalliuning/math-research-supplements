import ThabitProgressionPolynomials
import ThabitPrimeSieve
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite

/-! A nonconstant polynomial in `2^k` supplies proper divisors on only finitely
many terms of any one exponent progression. -/
namespace ThabitProgressionPolynomials
open Polynomial

private def hits (D F : ℤ[X]) : Set ℤ :=
  {x | 1 < D.eval x ∧ D.eval x < F.eval x ∧ D.eval x ∣ F.eval x}

/-- If an irreducible primitive target does not divide the trial polynomial,
every common divisor of their integer values divides one fixed nonzero integer. -/
private theorem common_divisor_bound {F D : ℤ[X]} (hF : F.natDegree ≠ 0)
    (hp : F.IsPrimitive) (hi : Irreducible (F.map (Int.castRingHom ℚ))) :
    F ∣ D ∨ ∃ R : ℤ, R ≠ 0 ∧ ∀ x d : ℤ, d ∣ F.eval x → d ∣ D.eval x → d ∣ R := by
  let φ := Int.castRingHom ℚ
  by_cases h : F.map φ ∣ D.map φ
  · exact Or.inl ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F D hp).2 h)
  have hinj : Function.Injective φ := Int.cast_injective
  have hR : F.resultant D ≠ 0 := by
    intro hz
    have hm : (F.map φ).resultant (D.map φ) = 0 := by
      change resultant _ _ (F.map φ).natDegree (D.map φ).natDegree = _
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
          resultant_map_map, hz, map_zero]
    exact (resultant_eq_zero_iff.mp hm).2 (hi.coprime_iff_not_dvd.mpr h)
  obtain ⟨A,B,_,_,hAB⟩ := exists_mul_add_mul_eq_C_resultant F D le_rfl le_rfl (Or.inl hF)
  refine Or.inr ⟨_,hR,?_⟩
  intro x d hf hd
  have he := congrArg (Polynomial.eval x) hAB
  simp only [eval_add, eval_mul, eval_C] at he
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hd _)

private theorem finite_hits {D F : ℤ[X]} (hd : D.natDegree ≠ 0) (hp : F.IsPrimitive)
    (hi : Irreducible (F.map (Int.castRingHom ℚ))) : (hits D F).Finite := by
  have deg := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  rw [natDegree_map_eq_of_injective (Int.cast_injective (α:=ℚ))] at deg
  rcases common_divisor_bound (D:=D) deg.ne' hp hi with ⟨Q,hQ⟩ | ⟨R,hR,hBound⟩
  · apply Set.finite_empty.subset
    rintro x ⟨h₁,h₂,-⟩
    have hdvd : F.eval x ∣ D.eval x := ⟨Q.eval x, by rw [hQ, eval_mul]⟩
    exact (not_le_of_gt h₂) (Int.le_of_dvd (by omega) hdvd)
  · let _ : Fintype (↥({d : ℤ | d ∣ R} : Set ℤ)) :=
      UniqueFactorizationMonoid.fintypeSubtypeDvd R hR
    have hs : {d : ℤ | d ∣ R}.Finite := Set.toFinite _
    let _ := D.tendstoCofinite_of_natDegree_ne_zero hd
    apply (Filter.TendstoCofinite.finite_preimage D.eval hs).subset
    rintro x ⟨_,_,hx⟩
    exact hBound x (D.eval x) hx dvd_rfl

noncomputable def member (c : ℤ) (m : ℕ) : ℤ[X] := C c * X^m - 1

private theorem member_primitive (c : ℤ) {m : ℕ} (hm : m ≠ 0) : (member c m).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  rintro d ⟨u,hu⟩
  have he := congrArg (Polynomial.eval 0) hu
  simp [member, hm] at he
  apply isUnit_of_dvd_one
  refine ⟨-u.eval 0, ?_⟩
  linarith

/-- Any chosen nonconstant integer polynomial supplies a proper divisor of a
member at finitely many integer inputs, hence also at finitely many powers of two. -/
theorem finite_hits_on_progression (s b : ℕ) (hs : 0<s) (D : ℤ[X]) (hd : D.natDegree ≠ 0) :
    {x : ℤ | ∃ F ∈ [member (3*2^b) s, member (3*2^(b+1)) s, member (9*2^(2*b+1)) (2*s)],
       1 < D.eval x ∧ D.eval x < F.eval x ∧ D.eval x ∣ F.eval x}.Finite := by
  have aux (c : ℤ) (m : ℕ) (hm : 0 < m) (hi : Irreducible (C (c:ℚ)*X^m-1)) :
      (hits D (member c m)).Finite := by
    apply finite_hits hd (member_primitive c hm.ne')
    simpa [member] using hi
  have h := on_progression s b hs
  have h₁ := aux (3*2^b) s hs (by push_cast; exact h.1)
  have h₂ := aux (3*2^(b+1)) s hs (by push_cast; exact h.2.1)
  have h₃ := aux (9*2^(2*b+1)) (2*s) (by omega) (by push_cast; exact h.2.2)
  apply ((h₁.union h₂).union h₃).subset
  rintro x ⟨F,hF,hx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

/-- For any trial polynomial and any of the three targets on a progression,
either it is a multiple of the target, or one fixed integer bounds *all*
prime factors shared by their values, independently of the input. -/
theorem uniform_common_factor_bound (s b : ℕ) (hs : 0 < s) (D F : ℤ[X])
    (hF : F ∈ [member (3*2^b) s, member (3*2^(b+1)) s, member (9*2^(2*b+1)) (2*s)]) :
    F ∣ D ∨ ∃ B : ℕ, ∀ (x : ℤ) (p : ℕ), p.Prime → (p:ℤ) ∣ F.eval x →
      (p:ℤ) ∣ D.eval x → p ≤ B := by
  have aux (c : ℤ) (m : ℕ) (hm : 0 < m) (hc : c ≠ 0)
      (hi : Irreducible (C (c:ℚ)*X^m-1)) : member c m ∣ D ∨ ∃ B : ℕ,
      ∀ (x : ℤ) (p : ℕ), p.Prime → (p:ℤ) ∣ (member c m).eval x → (p:ℤ) ∣ D.eval x → p ≤ B := by
    have deg : (member c m).natDegree ≠ 0 := by
      rw [member, natDegree_sub_eq_left_of_natDegree_lt, natDegree_C_mul hc, natDegree_X_pow]
      · exact hm.ne'
      · rw [natDegree_one, natDegree_C_mul hc, natDegree_X_pow]; exact hm
    rcases common_divisor_bound (D:=D) deg (member_primitive c hm.ne') (by simpa [member] using hi) with h | ⟨R,hr,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨R.natAbs, fun x p _ h₁ h₂ => Int.natAbs_le_of_dvd_ne_zero (h x p h₁ h₂) hr⟩
  have h := on_progression s b hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact aux _ _ hs (by positivity) (by push_cast; exact h.1)
  · exact aux _ _ hs (by positivity) (by push_cast; exact h.2.1)
  · exact aux _ _ (by omega) (by positivity) (by push_cast; exact h.2.2)

#print axioms uniform_common_factor_bound

/-- A formula for divisors on the progression `n = step*k + offset + 1`. -/
structure Rule where
  step : ℕ
  offset : ℕ
  divisor : ℤ[X]
  step_pos : 0 < step
  nonconstant : divisor.natDegree ≠ 0

/-- The formula actually takes a positive proper-divisor value at this exponent. -/
def Rule.Covers (t : Rule) (n : ℕ) : Prop := ∃ k, n = t.step*k+t.offset+1 ∧
  ∃ F ∈ [member (3*2^t.offset) t.step, member (3*2^(t.offset+1)) t.step,
      member (9*2^(2*t.offset+1)) (2*t.step)],
    1 < t.divisor.eval (2^k) ∧ t.divisor.eval (2^k) < F.eval (2^k) ∧
      t.divisor.eval (2^k) ∣ F.eval (2^k)

private theorem Rule.finite (t : Rule) : {n | t.Covers n}.Finite := by
  have hf := finite_hits_on_progression t.step t.offset t.step_pos t.divisor t.nonconstant
  have inj : Function.Injective (fun k : ℕ => (2:ℤ)^k) :=
    (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective
  have hr := (hf.preimage inj.injOn).image (fun k => t.step*k+t.offset+1)
  apply hr.subset
  rintro n ⟨k,rfl,hk⟩
  exact ⟨k,hk,rfl⟩

/-- No finite collection of progression-specific polynomial divisors together
with a bounded prime-factor sieve covers all exponents greater than seven. -/
theorem escape_finite_rules (rules : Finset Rule) (bound cutoff : ℕ) :
    ∃ n > cutoff, 7 < n ∧ (∀ t ∈ rules, ¬ t.Covers n) ∧
      ∀ p ≤ bound, p.Prime → ¬ p ∣ ThabitNumber.thabitNumber (n-1) ∧
        ¬ p ∣ ThabitNumber.thabitNumber n ∧ ¬ p ∣ ThabitPrimeSieve.third n := by
  have hf : (⋃ t ∈ rules, {n | t.Covers n}).Finite :=
    rules.finite_toSet.biUnion (fun t _ => t.finite)
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨n,hn,h7,hs⟩ := ThabitPrimeSieve.escape bound (max M cutoff)
  refine ⟨n, lt_of_le_of_lt (le_max_right ..) hn, h7, ?_, hs⟩
  intro t ht hcover
  have incl : n ∈ ⋃ u ∈ rules, {j | u.Covers j} := by
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hcover⟩⟩
  exact (not_lt_of_ge (hM incl)) (lt_of_le_of_lt (le_max_left ..) hn)

#print axioms escape_finite_rules
#print axioms finite_hits_on_progression
end ThabitProgressionPolynomials
