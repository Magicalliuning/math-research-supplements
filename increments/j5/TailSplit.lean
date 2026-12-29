import UniformEffects
import PartnerExclusion

/-! In the density-matrix question it suffices to rule out two types of
failure. The first uses only the negative spectral tail. The second
requires four elevated entries and violation of the completion bound. -/
noncomputable section
namespace Qutrit.TailSix
open U117 U126 Cubic

def increment (x : Spec) (i : Fin 9) : ℝ := (x 8)⁻¹ * x i - 1

def testFour (x : Spec) : ℝ :=
  let a := increment x 0
  let b := increment x 1
  let d := increment x 2
  a^2+b^2+d^2+a*b*d

theorem fixed_normal {x : Spec} (ho : Antitone x) (hp : 0 < x 8) :
    FixedFour (increment x 0) (increment x 1) (increment x 2) ((x 8)⁻¹ • x) := by
  refine ⟨fun _ _ h => mul_le_mul_of_nonneg_left (ho h) (inv_pos.mpr hp).le,?_,?_,?_,?_⟩
  all_goals simp [increment, hp.ne']

theorem tail_sep (h : TailGate) {x : Spec} (ho : Antitone x) (hp : 0 < x 8)
    (ht : testFour x ≤ 4) : ASep x := by
  have hf := fixed_normal ho hp
  have ha := hf.1 (show (0 : Fin 9) ≤ 1 by decide)
  have hb := hf.1 (show (1 : Fin 9) ≤ 2 by decide)
  have hd := hf.1 (show (2 : Fin 9) ≤ 8 by decide)
  rw [hf.2.1,hf.2.2.1] at ha
  rw [hf.2.2.1,hf.2.2.2.1] at hb
  rw [hf.2.2.2.1,hf.2.2.2.2] at hd
  have hs := uniform_iff.mpr h _ _ _ (by linarith) (by linarith) (by linarith) ht _ hf
  simpa only [smul_smul,mul_inv_cancel₀ hp.ne',one_smul] using hs.scale hp.le

theorem beyond_face {x : Spec} (hx : Feasible x) (hp : 0 < x 8) (ht : 4 < testFour x) :
    x 8 < x 3 := by
  apply (hx.1 (show (3 : Fin 9) ≤ 8 by decide)).lt_of_ne
  intro h
  obtain ⟨a,b,d,ha,hb,hd,he⟩ := normalize_face hx h.symm hp
  have hf := hx.scale (inv_pos.mpr hp).le
  have hg := fixed_normal hx.1 hp
  rw [he] at hg hf
  have he0 := hg.2.1
  have he1 := hg.2.2.1
  have he2 := hg.2.2.2.1
  change 1+a = _ at he0
  change 1+b = _ at he1
  change 1+d = _ at he2
  rw [testFour,← add_left_cancel he0,← add_left_cancel he1,← add_left_cancel he2] at ht
  exact ht.not_ge ((triple_test ha hb hd).mp hf)

def TailFailure (V : Frame) (w : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ total w = 1 ∧ Block V w ∧ PartnerTest w ∧
  w 2 < 0 ∧ 2*(-w 0)*(-w 1) < loss w ∧ loss w < -w 1 ∧
  1 < score3 (-w 0) (-w 1) (loss w)

def OuterFailure (V : Frame) (w x : Spec) : Prop :=
  GridContact V w x ∧ Outside x ∧ Residual x ∧ PartnerTest w ∧
    4*((negPart w 0)^2+(negPart w 1)^2) < 1 ∧ 4 < testFour x ∧ x 8 < x 3

theorem TailFailure.density {V : Frame} {w : Spec} (h : TailFailure V w) :
    ∃ x : Spec, Density (orbit V x) ∧ AbsolutePPT (orbit V x) ∧ ¬ Mixture (orbit V x) := by
  obtain ⟨hv,ho,hw,hb,_,h2,hg,ht,hs⟩ := h
  obtain ⟨x,hx,h1,hn⟩ := tail_to_counterexample hv ho hw hb h2 hg ht hs
  exact ⟨x,orbit_density hv hx.2.1 h1,(test_on_orbit hv _).mpr (sufficient_tests hx),
    fun hm => hn hm.sep⟩

theorem density_split :
    (¬ DensityQuestion) ↔ (∃ V w, TailFailure V w) ∨ (∃ V w x, OuterFailure V w x) := by
  rw [density_equivalence,physical_iff]
  constructor
  · intro h
    by_cases ht : TailGate
    · right
      obtain ⟨V,w,x,hg,ho,hr,_,hd⟩ := outside_after_arc.mp h
      obtain ⟨hv,hw,h1,hc,hx,hs,hn⟩ := hg
      have hp := hr.2.2.2.1
      have hb := grid_strict hc
      have hz := ((normal_certificate_iff hx.1 hs h1).mp hn).2
      have hh : 4 < testFour x := lt_of_not_ge fun h4 =>
        strict_bad hx hv hb hz (tail_sep ht hx.1.1 hp h4 V hv)
      have hbl : Block V w := by
        obtain ⟨r,hpos,hb'⟩ := hb
        intro a b
        apply le_trans (hb' a b)
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sub_le_self _ hpos.le)
          (Complex.normSq_nonneg _)
      exact ⟨V,w,x,⟨hv,hw,h1,hc,hx,hs,hn⟩,ho,hr,partner hv h1 hbl,hd,hh,
        beyond_face hx.1 hp hh⟩
    · left
      unfold TailGate at ht
      push Not at ht
      obtain ⟨V,w,hv,ho,hw,hb,h2,hg,ht,hs⟩ := ht
      exact ⟨V,w,hv,ho,hw,hb,partner hv hw hb,h2,hg,ht,hs⟩
  · rintro (⟨V,w,hv,ho,hw,hb,_,h2,hg,ht,hs⟩|⟨V,w,x,hg,_⟩)
    · obtain ⟨x,hx,h1,hn⟩ := tail_to_counterexample hv ho hw hb h2 hg ht hs
      exact fun h => hn (h x hx h1 V hv)
    · exact grid_contact_iff.mpr ⟨V,w,x,hg⟩

#check density_split
#print axioms TailFailure.density
#print axioms tail_sep
#print axioms density_split
end Qutrit.TailSix
