import PartnerExclusion
import Relative
import Vanishing

/-! Joint contact for the full two-qutrit problem. Compare the reduction
to a contact in section 1 of a22886/low-dim-ASEP-APPT. Our cut of the
negative spectrum uses an order lift instead of a matrix derivative. -/
noncomputable section
open Matrix Set
namespace Qutrit.Joint
open Wick Cubic

def Balanced (V : Frame) (u x : Spec) : Prop :=
  marginalA (orbit V (x*u)) = 0 ∧ marginalB (orbit V (x*u)) = 0

def ContactPair (V : Frame) (u x : Spec) : Prop :=
  Witness V u ∧ Relative V u ∧ u 0 < 0 ∧ squareSum u < 1 ∧
    x ∈ sectionOne ∧ Residual x ∧ Outside x ∧ NormalCertificate x u ∧
    Balanced V u x ∧ PartnerTest u

theorem reduce_cut {s : ℝ} (hs : 0 < s) (ht : s < 1) (hu : Universal s)
    {V : Frame} {w : Spec} (h : Witness V w)
    {a : Spec} (ha : a ∈ sectionOne) (hz : price a (cut s w) = 0) (hp : 0 < a 8) :
    ∃ u x, ContactPair V u x ∧ ∃ c : ℝ, 0 < c ∧ u = c • cut s w := by
  have h0 := first_negative h.2.1 h.2.2.1 ha.1 hp hz
  have hg := total_gain hs h.2.2.1 h0
  let c := (total (cut s w))⁻¹
  let u := c • cut s w
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ hg
  have ht1 : total u = 1 := by
    rw [show u = c • cut s w from rfl,total_scale]
    exact inv_mul_cancel₀ (by linarith)
  have hsupp : Supports u := by
    intro x hx
    rw [show u = c • cut s w from rfl,scale_price]
    exact mul_nonneg hc.le (hu V w h x hx)
  have hwa : Witness V u :=
    ⟨h.1,fun _ _ hij => mul_le_mul_of_nonneg_left (cut_mono h.2.1 ht.le hij) hc.le,
      ht1,block_scale (cut_block h.2.2.2 s) hc.le⟩
  have hr : Relative V u := relative_of_cut h.2.2.2 hs ht hc
  have hn : u 0 < 0 := cut_first ht h0 hc
  have hza : price a u = 0 := by
    rw [show u = c • cut s w from rfl,scale_price,hz,mul_zero]
  obtain ⟨x,hx,hxz,hxr⟩ := peak_rigid hsupp ⟨a,ha,hza⟩
  have hbad : ¬ ASep x := fun hh => price_back h.1 hr hn hx hxz (hh V h.1)
  have hres := (bad_residual hx hxr hbad).1
  have hl : Lift s (orbit V (c • w)) (orbit V u) := by
    have he := lift_of_cut (block_scale h.2.2.2 hc.le) s
    rw [cut_scale _ _ hc.le] at he
    exact he
  have he : pairing (orbit V u) (orbit V x) = 0 := by rw [spectral_equal h.1]; exact hxz
  have hv := vanishing hu ht.le hl hx.1 h.1 he
  rw [orbit_prod h.1] at hv
  exact ⟨u,x,⟨hwa,hr,hn,purity_drop h hs.le ht.le hc hc1,hx,hres,outside_of_bad hx.1 hbad,
    (normal_certificate_iff hx.1 hres.2.2.2.2.1 ht1).mpr ⟨hsupp,hxz⟩,hv,
    partner h.1 ht1 hwa.2.2.2⟩,c,hc,rfl⟩

theorem ContactPair.bad {V : Frame} {u x : Spec} (h : ContactPair V u x) :
    ¬ Sep (orbit V x) := by
  obtain ⟨hu,hr,hn,_,hx,hres,_,hc,_⟩ := h
  have hz := ((normal_certificate_iff hx.1 hres.2.2.2.2.1 hu.2.2.1).mp hc).2
  exact price_back hu.1 hr hn hx hz

theorem joint_iff :
    (¬ DensityQuestion) ↔ ∃ V u x, ContactPair V u x := by
  rw [density_equivalence,physical_iff]
  constructor
  · intro h
    obtain ⟨V,w,a,s,hw,ha,hs,ht,hu,hz,hp⟩ := maximal h
    obtain ⟨u,x,hx,_⟩ := reduce_cut hs ht hu hw ha hz hp
    exact ⟨V,u,x,hx⟩
  · rintro ⟨V,u,x,h⟩ he
    exact h.bad (homogeneous.mp he _ h.2.2.2.2.1.1 _ h.1.1)

theorem ContactPair.density {V : Frame} {u x : Spec} (h : ContactPair V u x) :
    let A := orbit V ((total x)⁻¹ • x)
    Density A ∧ AbsolutePPT A ∧ ¬ Mixture A := by
  have hx := h.2.2.2.2.1
  have hp := section_pos hx
  have hy := hx.1.scale (inv_pos.mpr hp).le
  refine ⟨orbit_density h.1.1 hy.2.1 ?_,(test_on_orbit h.1.1 _).mpr (sufficient_tests hy),?_⟩
  · rw [total_scale,inv_mul_cancel₀ hp.ne']
  · intro hm
    have he := Sep.scale hp.le hm.sep
    rw [orbit_scale,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at he
    exact h.bad he

#check joint_iff
#print axioms joint_iff
#print axioms ContactPair.density
end Qutrit.Joint
