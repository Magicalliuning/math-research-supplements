import YangMillsLightfrontWindow
import YangMillsSpectralCompression

namespace YangMillsDampedGradient
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsAxialLorentz YangMillsMomentumCovariance YangMillsLightfrontWindow
open MeasureTheory Set Filter
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def weight (p : Spacetime) := |p 0| * Real.exp (-time p)
def transverseSq (p : Spacetime) := (time p)^2-(p 0)^2

private theorem exp_tangent (t : ℝ) : t*Real.exp (-t) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (t-1)
  have ht : t ≤ Real.exp (t-1) := by linarith
  calc
    _ ≤ Real.exp (t-1)*Real.exp (-t) := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem ceiling (p : Spacetime) (hf : p ∈ forwardCone) : weight p ≤ Real.exp (-1) :=
  (mul_le_mul_of_nonneg_right (axial_le_time hf) (Real.exp_pos _).le).trans (exp_tangent _)

theorem at_energy (T : WightmanTheory H L) (w : T.W0) {p : Spacetime}
    (hp : p ∈ visible T.energyMomentum) (ht : 0 < time p) {r : ℝ} (hr : 0 < r)
    (hpr : transverseSq p ≤ r^2) :
    ∃ y ∈ visible T.energyMomentum, time y = r ∧ y 0 = Real.sqrt (r^2-transverseSq p) := by
  let s : ℝ := if 0 ≤ p 0 then 1 else -1
  have sg : s=1 ∨ s= -1 := by dsimp [s]; split <;> simp
  have sa : s*p 0=|p 0| := by
    by_cases h : 0 ≤ p 0
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_neg (lt_of_not_ge h)]
  let a := time p+s*p 0
  let b := time p-s*p 0
  have ha : 0 < a := by dsimp [a]; rw [sa]; linarith [abs_nonneg (p 0)]
  have prod : b*a=transverseSq p := by dsimp [a,b,transverseSq]; rw [sa]; nlinarith [sq_abs (p 0)]
  let l := Real.sqrt (r^2-transverseSq p)
  have lsq : l^2=r^2-transverseSq p := Real.sq_sqrt (sub_nonneg.mpr hpr)
  have pos : 0 < r+l := by dsimp [l]; positivity
  let u := (r+l)/a
  have hu : 0 < u := div_pos pos ha
  let y := stretch s u p
  refine ⟨y,stretch_visible T w hp sg hu,?_⟩
  have h1 : plus y = r+l := by rw [stretch_plus]; change ((r+l)/a)*a=r+l; field_simp
  have h2 : minus y = r-l := by
    rw [stretch_minus]
    change b/u=r-l
    apply (div_eq_iff hu.ne').mpr
    dsimp [u]
    field_simp [ha.ne']
    nlinarith [prod]
  change time y + y 0 = _ at h1
  change time y - y 0 = _ at h2
  exact ⟨by linarith,by change y 0=l; linarith⟩

/-- A uniform deficit below the sharp cone ceiling, at one fixed time,
gives a quantitative empty interval for the original spectral measure. -/
theorem band_of_deficit (T : WightmanTheory H L) (w : T.W0) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ p ∈ visible T.energyMomentum, weight p ≤ c*Real.exp (-1)) :
    T.energyMomentum.projection (band (Real.sqrt (1-c^2))) = 0 := by
  apply (open_zero _ (band_open _)).mpr
  intro p hp h
  obtain ⟨ht,hsmall⟩ := h
  have hroot : 0 < Real.sqrt (1-c^2) := ht.trans hsmall
  have sq := Real.sq_sqrt (Real.sqrt_pos.mp hroot).le
  have low : (time p)^2 < 1-c^2 := ((sq_lt_sq₀ ht.le hroot.le).mpr hsmall).trans_eq sq
  have sk : transverseSq p ≤ (1:ℝ)^2 := by dsimp [transverseSq]; nlinarith [sq_nonneg (p 0),sq_nonneg c]
  obtain ⟨y,hy,ey,xy⟩ := at_energy T w hp ht zero_lt_one sk
  have tested := bound y hy
  unfold weight at tested
  rw [ey,xy,abs_of_nonneg (Real.sqrt_nonneg _)] at tested
  have less := (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp tested
  have sqr := Real.sq_sqrt (sub_nonneg.mpr sk)
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hc).mpr less
  dsimp [transverseSq] at sqr hh
  nlinarith [sq_nonneg (p 0)]

theorem transverse_lower (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m)
    (gap : T.energyMomentum.projection (band m) = 0) {p : Spacetime}
    (hp : p ∈ visible T.energyMomentum) (ht : 0 < time p) : m^2 ≤ transverseSq p := by
  by_contra! h
  obtain ⟨r,hr,hrm⟩ := exists_between ((Real.sqrt_lt' hm).mpr h)
  have pos : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
  have hs : 0 ≤ transverseSq p := by
    have hx := (sq_le_sq₀ (abs_nonneg (p 0)) ht.le).mpr (axial_le_time (in_cone T w hp))
    rw [sq_abs] at hx
    exact sub_nonneg.mpr hx
  have k : transverseSq p ≤ r^2 := by
    have hx := (sq_lt_sq₀ (Real.sqrt_nonneg _) pos.le).mpr hr
    rw [Real.sq_sqrt hs] at hx
    exact hx.le
  obtain ⟨y,hy,ey,_⟩ := at_energy T w hp ht pos k
  exact (open_zero _ (band_open _)).mp gap y hy (by change 0 < time y ∧ time y < m; rw [ey]; exact ⟨pos,hrm⟩)

private theorem weight_cont : Continuous weight :=
  (PiLp.continuous_apply 2 _ 0).abs.mul (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ timeAxis).neg)

private theorem weight_int (T : WightmanTheory H L) (w : T.W0) (v : H.carrier) :
    Integrable (fun p => (weight p)^2) (T.energyMomentum.diagonal v) := by
  apply (integrable_const (μ := T.energyMomentum.diagonal v) (Real.exp (-1)^2)).mono' (weight_cont.pow 2).aestronglyMeasurable
  have supp : ∀ᵐ p ∂T.energyMomentum.diagonal v, p ∈ (T.energyMomentum.diagonal v).support := Measure.support_mem_ae
  filter_upwards [supp] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (ceiling p (in_cone T w (mem_iUnion.mpr ⟨v,hp⟩))) 2

theorem gram_iff (T : WightmanTheory H L) (w : T.W0) {c : ℝ} (hc : 0 ≤ c) :
    (∀ v, (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) ≤
      (c*Real.exp (-1))^2 * ‖v‖^2) ↔ ∀ p ∈ visible T.energyMomentum, weight p ≤ c*Real.exp (-1) := by
  have q := YangMillsSpectralCompression.readings_iff T.energyMomentum _ (weight_cont.pow 2)
    (weight_int T w) ((c*Real.exp (-1))^2)
  simp only [integral_const,YangMillsSpectralCompression.total_mass,smul_eq_mul] at q
  rw [show (∀ v, (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) ≤ (c*Real.exp (-1))^2 * ‖v‖^2) ↔
        (∀ v, (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) ≤ ‖v‖^2 * (c*Real.exp (-1))^2) by
      simp only [mul_comm]]
  simp only [Pi.pow_apply] at q
  rw [q]
  exact forall_congr' fun p => forall_congr' fun _ => sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg hc (Real.exp_pos _).le)

theorem gap_iff_gram (T : WightmanTheory H L) (w : T.W0) :
    (∃ m > 0, T.energyMomentum.projection (band m) = 0) ↔
    ∃ c ∈ Ico (0:ℝ) 1, ∀ v, (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) ≤
      (c*Real.exp (-1))^2 * ‖v‖^2 := by
  constructor
  · rintro ⟨m,hm,hgap⟩
    let d := min m 1
    let q := Real.sqrt (1-d^2/4)
    have hd : 0 < d := lt_min hm zero_lt_one
    have hd1 : d ≤ 1 := min_le_right ..
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q^2=1-d^2/4 := Real.sq_sqrt (by nlinarith [(sq_le_sq₀ hd.le zero_le_one).mpr hd1])
    have hq1 : q < 1 := by nlinarith [sq_pos_of_pos hd]
    have he2 : 2*Real.exp (-1) < 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
      exact (by linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)])
    let c := max q (2*Real.exp (-1))
    have hc : 0 ≤ c := hq0.trans (le_max_left ..)
    refine ⟨c,⟨hc,max_lt hq1 he2⟩,(gram_iff T w hc).mpr ?_⟩
    intro p hp
    let t := time p
    have ht : 0 ≤ t := time_nonneg_of_cone (in_cone T w hp)
    have xle : |p 0| ≤ t := axial_le_time (in_cone T w hp)
    by_cases ht0 : t=0
    · have hx := le_antisymm (xle.trans_eq ht0) (abs_nonneg _)
      unfold weight
      rw [hx,zero_mul]
      exact mul_nonneg hc (Real.exp_pos _).le
    have st := transverse_lower T w hm hgap hp (lt_of_le_of_ne ht (Ne.symm ht0))
    change m^2 ≤ t^2-(p 0)^2 at st
    by_cases small : t ≤ 2
    · have hdt : d^2*t^2 ≤ 4*d^2 := by
        nlinarith [mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (by norm_num : (0:ℝ)≤2)).mpr small) (sq_nonneg d)]
      have dm : d^2 ≤ m^2 := pow_le_pow_left₀ hd.le (min_le_left ..) _
      have xx : |p 0| ≤ q*t := by
        apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hq0 ht)).mp
        rw [sq_abs,mul_pow,hq2]
        nlinarith
      calc
        weight p ≤ q*t*Real.exp (-t) := mul_le_mul_of_nonneg_right xx (Real.exp_pos _).le
        _ ≤ q*Real.exp (-1) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (exp_tangent _) hq0
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le
    · have h2 : t/2 ≤ Real.exp (t-2) := by linarith [Real.add_one_le_exp (t-2)]
      calc
        weight p ≤ t*Real.exp (-t) := mul_le_mul_of_nonneg_right xle (Real.exp_pos _).le
        _ ≤ 2*(Real.exp (t-2)*Real.exp (-t)) := by nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t)).le]
        _ = (2*Real.exp (-1))*Real.exp (-1) := by rw [mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  · rintro ⟨c,hc,h⟩
    have hs : 0 < 1-c^2 := by nlinarith [(sq_lt_sq₀ hc.1 zero_le_one).mpr hc.2]
    exact ⟨_,Real.sqrt_pos.mpr hs,band_of_deficit T w hc.1 ((gram_iff T w hc.1).mp h)⟩

end
end YangMillsDampedGradient
