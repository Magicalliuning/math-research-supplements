import SerreUniformity.CMReduction

/-!
# Orbits of the modular invariant

The conclusion also occurs in Sernau's Hecke/Isogeny file. This proof uses
the cached period uniformization directly and no Hecke expansion machinery.
-/
open UpperHalfPlane Modular
open scoped MatrixGroups
namespace SerreUniformity

private theorem integral_coordinates {z : ℍ} {a b c d : ℤ}
    (h : (a : ℂ) * z + b = (c : ℂ) * z + d) : a = c ∧ b = d := by
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    zero_mul, add_zero] at hi
  have he : a = c := by exact_mod_cast mul_right_cancel₀ z.im_pos.ne' hi
  subst c
  exact ⟨rfl, by exact_mod_cast add_left_cancel h⟩

private theorem orientation {z w : ℍ} {a b c d : ℤ}
    (he : (w : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) :
    0 < a * d - b * c := by
  have hh := w.im_pos
  change 0 < (w : ℂ).im at hh
  rw [he, Complex.div_im, ← sub_div] at hh
  have hn := pos_of_mul_pos_left (show 0 <
      (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im) *
      (Complex.normSq ((c : ℂ) * z + d))⁻¹ by rw [← div_eq_mul_inv]; exact hh)
      (inv_nonneg.mpr (Complex.normSq_nonneg _))
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero] at hn
  have hpos : 0 < ((a : ℝ) * d - b * (c : ℝ)) * (z : ℂ).im := by linarith
  exact_mod_cast pos_of_mul_pos_left hpos z.im_pos.le

theorem orbit_of_homothety {z w : ℍ} {r : ℂ} (hr : r ≠ 0)
    (h : ∀ v : ℂ, r * v ∈ (periodPair z).lattice ↔ v ∈ (periodPair w).lattice) :
    ∃ g : SL(2, ℤ), g • z = w := by
  have h1 : (1 : ℂ) ∈ (periodPair w).lattice := (periodPair w).ω₂_mem_lattice
  have hw : (w : ℂ) ∈ (periodPair w).lattice := (periodPair w).ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp ((h _).mpr hw)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp ((h _).mpr h1)
  simp only [periodPair, mul_one] at hab hcd
  have val : (w : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
    rw [hab, hcd, mul_div_cancel_left₀ _ hr]
  have detpos := orientation val
  have inverse (x y : ℤ) : ∃ i j : ℤ, i * a + j * c = x ∧ i * b + j * d = y := by
    have hm : (x : ℂ) * z + y ∈ (periodPair z).lattice :=
      PeriodPair.mem_lattice.mpr ⟨x, y, by simp [periodPair]⟩
    obtain ⟨v, hv⟩ := mul_left_surjective₀ hr ((x : ℂ) * z + y)
    rw [← hv] at hm
    obtain ⟨i, j, hij⟩ := PeriodPair.mem_lattice.mp ((h v).mp hm)
    simp only [periodPair, mul_one] at hij
    refine ⟨i, j, integral_coordinates (z := z) ?_⟩
    push_cast
    linear_combination (i : ℂ) * hab + (j : ℂ) * hcd + r * hij + hv
  obtain ⟨i, j, hi, hj⟩ := inverse 1 0
  obtain ⟨k, l, hk, hl⟩ := inverse 0 1
  have det : a * d - b * c = 1 := by
    have eq : (a * d - b * c) * (i * l - j * k) = 1 := by
      calc
        _ = (i * a + j * c) * (k * b + l * d) - (i * b + j * d) * (k * a + l * c) := by ring
        _ = _ := by rw [hi, hj, hk, hl]; norm_num
    exact Int.eq_one_of_mul_eq_one_left detpos.le ((mul_comm _ _).trans eq)
  let g : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using det⟩
  refine ⟨g, UpperHalfPlane.ext ?_⟩
  rw [coe_specialLinearGroup_apply]
  simpa [g] using val.symm

theorem equal_invariants_same_orbit (z w : ℍ) (h : jInvariant z = jInvariant w) :
    ∃ g : SL(2, ℤ), g • z = w := by
  have hj (t : ℍ) : (weierstrassCurve t).j = jInvariant t := by
    rw [WeierstrassCurve.j_eq, weierstrassCurve_Δ, weierstrassCurve_c₄,
      jInvariant, div_eq_inv_mul]
  obtain ⟨C, hC⟩ := (weierstrassCurve w).exists_variableChange_of_j_eq (weierstrassCurve z)
    (by rw [hj, hj]; exact h.symm)
  obtain ⟨L, hL, h₁⟩ := exists_isPeriodPair hC
  obtain ⟨M, hM, h₂⟩ := exists_isPeriodPair (one_smul _ (weierstrassCurve z))
  refine orbit_of_homothety C.u.ne_zero (fun v => ?_)
  rw [← h₂, ← h₁, hL.lattice_eq hM]
  simp [WeierstrassCurve.VariableChange.one_def, mul_assoc]

#print axioms equal_invariants_same_orbit
end SerreUniformity
