import StrictPSD

/-! Six scalar evaluations determine a rank-one test. The inequalities
below include every singular case, without dividing by a zero pivot. -/

noncomputable section
namespace V13.Orbit.Extreme

def pairTest (a b d : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ d^2 ≤ 4*a*b

theorem pairTest_iff (a b d : ℝ) :
    pairTest a b d ↔ ∀ x y : ℝ, 0 ≤ a*x^2 + b*y^2 + d*x*y := by
  constructor
  · rintro ⟨an,bn,le⟩ x y
    rcases an.eq_or_lt with zero|pos
    · have e : d=0 := sq_eq_zero_iff.mp (by rw [← zero] at le;linarith only [le,sq_nonneg d])
      rw [← zero,e];ring_nf;positivity
    apply nonneg_of_mul_nonneg_right _ pos
    nlinarith only [sq_nonneg (2*a*x+d*y),mul_nonneg (sub_nonneg.mpr le) (sq_nonneg y)]
  intro all
  have an : 0 ≤ a := by simpa using all 1 0
  have bn : 0 ≤ b := by simpa using all 0 1
  refine ⟨an,bn,?_⟩
  rcases an.eq_or_lt with zero|pos
  · rw [← zero] at all ⊢
    linarith only [all (-(b+1)) d]
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [all (-d) (2*a)]

def tripleTest (a b c d e f : ℝ) :=
  (0 < a ∧ pairTest (4*a*b-d^2) (4*a*c-e^2) (4*a*f-2*d*e)) ∨
  (a=0 ∧ d=0 ∧ e=0 ∧ pairTest b c f)

theorem tripleTest_iff (a b c d e f : ℝ) : tripleTest a b c d e f ↔
    ∀ x y z : ℝ, 0 ≤ a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z := by
  constructor
  · rintro (⟨pos,q⟩|⟨rfl,rfl,rfl,q⟩) x y z
    · apply nonneg_of_mul_nonneg_right _ pos
      linarith only [(pairTest_iff _ _ _).mp q y z,sq_nonneg (2*a*x+d*y+e*z)]
    simpa using (pairTest_iff _ _ _).mp q y z
  intro all
  have ab := (pairTest_iff a b d).mpr fun x y => by simpa using all x y 0
  rcases ab.1.eq_or_lt with zero|pos
  · have ac := (pairTest_iff a c e).mpr fun x z => by simpa using all x 0 z
    right
    refine ⟨zero.symm,sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_,(pairTest_iff _ _ _).mpr ?_⟩
    · have h := ab.2.2
      rw [← zero] at h
      linarith only [h,sq_nonneg d]
    · have h := ac.2.2
      rw [← zero] at h
      linarith only [h,sq_nonneg e]
    intro y z
    simpa using all 0 y z
  left
  refine ⟨pos,(pairTest_iff _ _ _).mpr fun y z => ?_⟩
  apply nonneg_of_mul_nonneg_right _ pos
  linarith only [all (-(d*y+e*z)) (2*a*y) (2*a*z)]

def entry (F : Six →ₗ[ℝ] ℝ) (j : Fin 6) := F (Pi.single j 1)

def finitePSD (F : Six →ₗ[ℝ] ℝ) :=
  tripleTest (entry F 0) (entry F 1) (entry F 2) (entry F 3) (entry F 4) (entry F 5)

theorem rowPolynomial (F : Six →ₗ[ℝ] ℝ) (u : E) :
    F (projCoord u) = entry F 0*(u 0)^2 + entry F 1*(u 1)^2 + entry F 2*(u 2)^2 +
      entry F 3*u 0*u 1 + entry F 4*u 0*u 2 + entry F 5*u 1*u 2 := by
  have sum (x : Six) : x = ∑ j, (x j) • (Pi.single j 1 : Six) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  rw [sum (projCoord u),map_sum]
  simp only [map_smul,smul_eq_mul,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (u 0)^2*entry F 0 + ((u 1)^2*entry F 1 + ((u 2)^2*entry F 2 +
    (u 0*u 1*entry F 3 + (u 0*u 2*entry F 4 + (u 1*u 2*entry F 5 + 0))))) = _
  ring

theorem finitePSD_iff (F : Six →ₗ[ℝ] ℝ) :
    finitePSD F ↔ ∀ u : E, 0 ≤ F (projCoord u) := by
  unfold finitePSD
  rw [tripleTest_iff]
  constructor
  · intro h u
    rw [rowPolynomial]
    exact h _ _ _
  intro all x y z
  have h := all (Tet.pt x y z)
  rw [rowPolynomial] at h
  exact h

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.pairTest_iff
#print axioms V13.Orbit.Extreme.tripleTest_iff
#print axioms V13.Orbit.Extreme.finitePSD_iff
