import YangMillsMomentumCovariance
import YangMillsAxialLorentz

namespace YangMillsLightfrontWindow
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsAxialLorentz MeasureTheory Set
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def plus (x : Spacetime) := time x+x 0
def minus (x : Spacetime) := time x-x 0
def window (δ : ℝ) : Set Spacetime := {x | 1 < plus x ∧ plus x < 3 ∧ |minus x| < δ}
def band (m : ℝ) : Set Spacetime := {x | 0 < time x ∧ time x < m}

private theorem ctime : Continuous time := PiLp.continuous_apply 2 _ timeAxis
theorem window_open (δ : ℝ) : IsOpen (window δ) :=
  (isOpen_lt continuous_const (ctime.add (PiLp.continuous_apply 2 _ 0))).inter
    ((isOpen_lt (ctime.add (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (ctime.sub (PiLp.continuous_apply 2 _ 0)).abs continuous_const))

theorem band_open (m : ℝ) : IsOpen (band m) :=
  (isOpen_lt continuous_const ctime).inter (isOpen_lt ctime continuous_const)

theorem in_cone (T : WightmanTheory H L) (w : T.W0) {p : Spacetime}
    (hp : p ∈ visible T.energyMomentum) : p ∈ forwardCone := by
  have csp : Continuous spatial := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc
  exact not_not.mp ((open_zero _ (isClosed_le csp.norm ctime).isOpen_compl).mp w.positiveEnergy p hp)

def stretch (s u : ℝ) := action s ((u+u⁻¹)/2) ((u-u⁻¹)/2)

theorem stretch_visible (T : WightmanTheory H L) (w : T.W0) {p : Spacetime}
    (hp : p ∈ visible T.energyMomentum) {s u : ℝ} (sg : s=1 ∨ s= -1) (hu : 0 < u) :
    stretch s u p ∈ visible T.energyMomentum := by
  let c := (u+u⁻¹)/2
  let b := (u-u⁻¹)/2
  have h : c^2-(-b)^2=1 := by dsimp [c,b]; field_simp; ring
  have hc : |-b| ≤ c := by rw [abs_neg]; exact abs_le.mpr ⟨by dsimp [c,b]; linarith,by dsimp [c,b]; linarith [inv_pos.mpr hu]⟩
  let A := lorentz sg h hc
  let g := T.poincare.coordinates.symm (A,0)
  have spec := push_visible T w g hp
  have hg : T.poincare.coordinates g = (A,0) := T.poincare.coordinates.apply_symm_apply _
  rw [hg] at spec
  change A.val.inv.adjoint p ∈ _ at spec
  rwa [dual_action sg h hc] at spec

theorem stretch_plus (s u : ℝ) (p : Spacetime) : plus (stretch s u p) = u*(time p+s*p 0) := by
  change (stretch s u p).ofLp 3 + (stretch s u p).ofLp 0 = _
  unfold stretch
  rw [components]
  change s*((u-u⁻¹)/2)*p 0+((u+u⁻¹)/2)*p 3 + (s*((u+u⁻¹)/2)*p 0+((u-u⁻¹)/2)*p 3) = u*(p 3+s*p 0)
  ring

theorem stretch_minus (s u : ℝ) (p : Spacetime) : minus (stretch s u p) = (time p-s*p 0)/u := by
  change (stretch s u p).ofLp 3 - (stretch s u p).ofLp 0 = _
  unfold stretch
  rw [components]
  change s*((u-u⁻¹)/2)*p 0+((u+u⁻¹)/2)*p 3 - (s*((u+u⁻¹)/2)*p 0+((u-u⁻¹)/2)*p 3) = (p 3-s*p 0)/u
  rw [div_eq_mul_inv]; ring

/-- An exactly matched hard light-front strip for a prescribed energy cutoff.
All spectral projections belong to the original theory. -/
theorem band_iff_window (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection (band m) = 0 ↔
      T.energyMomentum.projection (window (m^2/3)) = 0 := by
  rw [open_zero _ (band_open m),open_zero _ (window_open _)]
  constructor
  · intro absent p hp hw
    obtain ⟨lo,hi,sm⟩ := hw
    have hn := axial_le_time (in_cone T w hp)
    have d : 0 ≤ minus p := sub_nonneg.mpr ((le_abs_self _).trans hn)
    rw [abs_of_nonneg d] at sm
    let u := m/3
    have hu : 0 < u := by dsimp [u]; positivity
    let y := stretch 1 u p
    have hy := stretch_visible T w hp (Or.inl rfl) hu
    have h1 : plus y = u*plus p := by simpa only [one_mul,plus] using stretch_plus 1 u p
    have h2 : minus y = minus p/u := by simpa only [one_mul,minus] using stretch_minus 1 u p
    have eqt : 2*time y = plus y+minus y := by unfold plus minus; ring
    have q1 : 0 < u*plus p := mul_pos hu (by linarith)
    have q2 : minus p/u < m := (div_lt_iff₀ hu).mpr (by dsimp [u]; nlinarith)
    have q3 : u*plus p < m := by have := mul_lt_mul_of_pos_left hi hu; dsimp [u] at this ⊢; linarith
    exact absent y hy ⟨by rw [h1,h2] at eqt; linarith [div_nonneg d hu.le],by rw [h1,h2] at eqt; linarith⟩
  · intro absent p hp hband
    obtain ⟨hpos,hsmall⟩ := hband
    let s : ℝ := if 0 ≤ p 0 then 1 else -1
    have sg : s=1 ∨ s= -1 := by dsimp [s]; split <;> simp
    have sa : s*p 0=|p 0| := by
      by_cases h : 0 ≤ p 0
      · simp [s,h,abs_of_nonneg h]
      · simp [s,h,abs_of_neg (lt_of_not_ge h)]
    let a := time p+s*p 0
    let b := time p-s*p 0
    have ha : 0 < a := by dsimp [a]; rw [sa]; linarith [abs_nonneg (p 0)]
    have hb : 0 ≤ b := by dsimp [b]; rw [sa]; exact sub_nonneg.mpr (axial_le_time (in_cone T w hp))
    let δ := m^2/3
    have hd : 0 < δ := by dsimp [δ]; positivity
    have prodlt : a*b < m^2 := by
      dsimp [a,b]; nlinarith [sq_nonneg (s*p 0), (sq_lt_sq₀ hpos.le hm.le).mpr hsmall]
    have scale : max 1 (a*b/δ) < 3 := by
      apply max_lt (by norm_num)
      apply (div_lt_iff₀ hd).mpr
      dsimp [δ]; linarith
    obtain ⟨t,ht,ht3⟩ := exists_between scale
    have ht1 : 1 < t := (le_max_left ..).trans_lt ht
    have ht0 : 0 < t := by linarith
    let u := t/a
    have hu : 0 < u := div_pos ht0 ha
    let y := stretch s u p
    have hy := stretch_visible T w hp sg hu
    apply absent y hy
    have h1 : plus y = t := by rw [stretch_plus]; change (t/a)*a=t; field_simp
    have h2 : minus y = b*a/t := by rw [stretch_minus]; change b/(t/a)=b*a/t; field_simp
    refine ⟨h1 ▸ ht1,h1 ▸ ht3,?_⟩
    rw [h2,abs_of_nonneg (div_nonneg (mul_nonneg hb ha.le) ht0.le)]
    apply (div_lt_iff₀ ht0).mpr
    have bound := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt ht)
    change b*a < δ*t
    linarith

end
end YangMillsLightfrontWindow
