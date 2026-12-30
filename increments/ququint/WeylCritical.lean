import Global

/-!
# A necessary condition for a minimizer attaining the collision-only lower bound
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/
open Finset Filter Topology OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintCritical
noncomputable section

def mass (z : F2 → ℂ) := ∑ x, ‖z x‖ ^ 2
def col (z : F2 → ℂ) := ∑ x, (‖z x‖ ^ 2) ^ 2
def base (m c : ℝ) := (13 * c ^ 2 - 2 * m ^ 2 * c + m ^ 4) / 12

lemma base_le (z : F2 → ℂ) (hn : IsNormalized z) : base 1 (col z) ≤ purity z := by
  let S := (univ : Finset F2).erase 0
  let C := fun u : F2 => ∑ x, ‖z (x+u)‖ ^ 2 * ‖z x‖ ^ 2
  let c := C 0
  let V := 2 * (∑ u ∈ S, (C u - (1-c)/24)^2)
  let E := ∑ u ∈ S, ∑ w ∈ S,
    ‖∑ x, star (z (x+w+u)) * z (x+w) * (z (x+u) * star (z x))‖ ^ 2
  have he : purity z = 49/625 + (E+V-13/12 * (c-1/25) * (37/325-c)) :=
    QuquintGlobal.formula z hn
  have hv : 0 ≤ V := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hc : col z = c := by
    unfold col c C
    exact sum_congr rfl fun x _ => by rw [add_zero, sq (‖z x‖ ^ 2)]
  rw [hc,base]
  linarith only [he,hv,hE]

lemma scaled (a : ℂ) (z : F2 → ℂ) : purity (fun x => a * z x) = ‖a‖ ^ 8 * purity z := by
  have e (u v : F2) : (∑ x, star (a*z (x+u)) * ω ^ (dot v x).val * (a*z x)) =
      star a * a * (∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [star_mul]; ring
  unfold purity
  simp_rw [e,norm_mul,norm_star,mul_pow]
  simp only [← mul_sum]
  ring

lemma homogeneous_bounds (ψ : F2 → ℂ) (h : ∀ w, IsNormalized w → purity ψ ≤ purity w)
    (z : F2 → ℂ) (hz : 0 < mass z) :
    purity ψ * mass z ^ 4 ≤ purity z ∧ base (mass z) (col z) ≤ purity z := by
  let a : ℂ := (↑(Real.sqrt (mass z)) : ℂ)⁻¹
  have ha : ‖a‖ ^ 2 * mass z = 1 := by
    simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hz.le, inv_mul_cancel₀ hz.ne']
  have hn : IsNormalized (fun x => a*z x) := by
    unfold IsNormalized
    simp only [norm_mul,mul_pow, ← mul_sum]
    exact ha
  have h1 := h _ hn
  have h2 := base_le _ hn
  have hc : col (fun x => a*z x) = (‖a‖ ^ 2) ^ 2 * col z := by
    unfold col
    simp only [norm_mul, mul_pow, ← mul_sum]
  rw [scaled] at h1
  rw [scaled, hc] at h2
  have hs : ‖a‖ ^ 8 * mass z ^ 4 = 1 := by
    calc
      _ = (‖a‖ ^ 2 * mass z) ^ 4 := by ring
      _ = 1 := by rw [ha,one_pow]
  have hp := mul_le_mul_of_nonneg_right h1 (show 0 ≤ mass z ^ 4 by positivity)
  have hleft : base 1 ((‖a‖ ^ 2)^2 * col z) = ‖a‖ ^ 8 * base (mass z) (col z) := by
    conv_lhs => rw [← ha]
    unfold base
    ring
  rw [hleft] at h2
  have hr : 0 < ‖a‖ ^ 8 := pos_of_mul_pos_left (by rw [hs]; norm_num : 0 < ‖a‖ ^ 8 * mass z ^ 4)
    (by positivity)
  refine ⟨hp.trans_eq ?_, le_of_mul_le_mul_left h2 hr⟩
  calc
    _ = (‖a‖ ^ 8 * mass z ^ 4) * purity z := by ring
    _ = _ := by rw [hs,one_mul]

def tweak (z : F2 → ℂ) (i : F2) (t : ℝ) (x : F2) : ℂ :=
  if x = i then (1 + (t : ℂ)) * z x else z x

lemma tweak_zero (z : F2 → ℂ) (i : F2) : tweak z i 0 = z := by
  funext x
  simp [tweak]

lemma tweak_power (z : F2 → ℂ) (i : F2) (t : ℝ) (k : ℕ) :
    ∑ x, (‖tweak z i t x‖ ^ 2) ^ k =
    (∑ x, (‖z x‖ ^ 2) ^ k) + (((1+t)^2)^k - 1) * (‖z i‖ ^ 2) ^ k := by
  have hi : ‖tweak z i t i‖ ^ 2 = (1+t)^2 * ‖z i‖ ^ 2 := by
    rw [tweak, if_pos rfl, norm_mul, mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrest : (∑ x ∈ univ.erase i, (‖tweak z i t x‖ ^ 2) ^ k) =
      ∑ x ∈ univ.erase i, (‖z x‖ ^ 2) ^ k :=
    sum_congr rfl fun x hx => by rw [tweak, if_neg (mem_erase.mp hx).1]
  rw [← add_sum_erase _ (fun x => (‖tweak z i t x‖ ^ 2) ^ k) (mem_univ i),
    ← add_sum_erase _ (fun x => (‖z x‖ ^ 2) ^ k) (mem_univ i), hrest, hi, mul_pow]
  ring

lemma smooth (z : F2 → ℂ) (i : F2) :
    DifferentiableAt ℝ (fun t : ℝ => purity (tweak z i t)) 0 := by
  have hd (x : F2) : DifferentiableAt ℝ (fun t : ℝ => tweak z i t x) 0 := by
    by_cases h : x = i
    · simp only [tweak,if_pos h]; fun_prop
    · simp only [tweak,if_neg h]; fun_prop
  have he (w : ℂ) : ‖w‖ ^ 4 = (w.re * w.re + w.im * w.im) ^ 2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.sq_norm, Complex.normSq_apply]
  unfold purity
  simp_rw [he]
  fun_prop

/-- At a minimizer where both nonnegative R2 terms vanish, the collision is
the central value or every positive population equals the collision. -/
theorem stationary (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : ∀ z, IsNormalized z → purity ψ ≤ purity z)
    (tight : purity ψ = base 1 (col ψ)) (i : F2) :
    (13 * col ψ - 1) * ‖ψ i‖ ^ 2 * (‖ψ i‖ ^ 2 - col ψ) = 0 := by
  let p := ‖ψ i‖ ^ 2
  let c := col ψ
  let m := fun t : ℝ => mass (tweak ψ i t)
  let w := fun t : ℝ => col (tweak ψ i t)
  let P := fun t : ℝ => purity (tweak ψ i t)
  have hm0 : m 0 = 1 := by unfold m; rw [tweak_zero]; exact hn
  have hw0 : w 0 = c := by unfold w; rw [tweak_zero]
  have hP0 : P 0 = purity ψ := by unfold P; rw [tweak_zero]
  have hnorm : ∑ x, ‖ψ x‖ ^ 2 = 1 := hn
  have dm : HasDerivAt m (2*p) 0 := by
    have hm : m = fun t : ℝ => 1 + ((1+t)^2 - 1)*p := by
      funext t
      simpa only [m,mass,p,pow_one,hnorm] using tweak_power ψ i t 1
    rw [hm]
    have hp := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' (0:ℝ))).pow 2)
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hp.sub_const 1).mul_const p) using 1 <;> try rfl
    all_goals norm_num [Pi.pow_apply,Pi.add_apply] <;> ring
  have dw : HasDerivAt w (4*p^2) 0 := by
    have hw : w = fun t : ℝ => c + (((1+t)^2)^2 - 1)*p^2 :=
      funext fun t => tweak_power ψ i t 2
    rw [hw]
    have hp := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' (0:ℝ))).pow 2).pow 2
    convert (hasDerivAt_const (0:ℝ) c).add ((hp.sub_const 1).mul_const (p^2)) using 1 <;> try rfl
    all_goals norm_num [Pi.pow_apply,Pi.add_apply] <;> ring
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < m t :=
    continuousAt_const.eventually_lt dm.continuousAt (by rw [hm0]; norm_num)
  have hmin : IsLocalMin (fun t => P t - purity ψ * (m t)^4) 0 := by
    filter_upwards [pos] with t ht
    change P 0 - purity ψ * m 0 ^ 4 ≤ P t - purity ψ * m t ^ 4
    rw [hm0, hP0, one_pow, mul_one, sub_self]
    exact sub_nonneg.mpr (homogeneous_bounds ψ h _ ht).1
  have hrest : IsLocalMin (fun t => P t - base (m t) (w t)) 0 := by
    filter_upwards [pos] with t ht
    change P 0 - base (m 0) (w 0) ≤ P t - base (m t) (w t)
    rw [hm0, hw0, hP0, tight, show c = col ψ from rfl, sub_self]
    exact sub_nonneg.mpr (homogeneous_bounds ψ h _ ht).2
  have dP : HasDerivAt P (deriv P 0) 0 := (smooth ψ i).hasDerivAt
  have h1 := hmin.hasDerivAt_eq_zero (dP.sub ((dm.pow 4).const_mul (purity ψ)))
  have db := ((((dw.pow 2).const_mul 13).sub (((dm.pow 2).const_mul 2).mul dw)).add
    (dm.pow 4)).div_const 12
  have h2 := hrest.hasDerivAt_eq_zero (dP.sub db)
  rw [hm0, tight, base] at h1
  simp only [Pi.pow_apply, hm0,hw0] at h2
  change (13 * c - 1) * p * (p - c) = 0
  unfold c at h2 ⊢
  linarith only [h1,h2]

theorem gap (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : ∀ z, IsNormalized z → purity ψ ≤ purity z)
    (hlo : 1 / 25 < col ψ) (hhi : col ψ < 1 / 24) :
    base 1 (col ψ) < purity ψ := by
  apply lt_of_le_of_ne (base_le ψ hn)
  intro he
  have hmid : 13 * col ψ - 1 ≠ 0 := by linarith only [hhi]
  have hpos (i : F2) : ‖ψ i‖ ^ 2 ≠ 0 := by
    intro hi
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset F2).erase i)
      (f := fun x => ‖ψ x‖ ^ 2)
    have hcard : ((univ : Finset F2).erase i).card = 24 := by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      simp [F2,ZMod.card]
    have hsum : (∑ x, ‖ψ x‖ ^ 2) = 1 := hn
    rw [hcard, sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
      hsum, hi] at hcs
    norm_num at hcs
    unfold col at hhi
    linarith only [hhi,hcs]
  have hall (i : F2) : ‖ψ i‖ ^ 2 = col ψ := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp (stationary ψ hn h he.symm i)).resolve_left
      (mul_ne_zero hmid (hpos i)))
  have hsum : (∑ x, ‖ψ x‖ ^ 2) = 1 := hn
  rw [sum_congr rfl (fun x _ => hall x), sum_const, card_univ,
    show Fintype.card F2 = 25 by simp [F2,ZMod.card], nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith only [hsum,hlo]

end
end QuquintCritical
#print axioms QuquintCritical.stationary
#print axioms QuquintCritical.gap
