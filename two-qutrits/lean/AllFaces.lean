import LocalClass
import Wave456
import SixSOS
namespace Wave
noncomputable section

theorem faces4 : FaceLaw 4 t4 :=
  face_law (by decide) (by linarith [t4_pos]) (allSep_ppt sep4_endpoint) (rigid_sound4 complete4)
theorem faces5 : FaceLaw 5 t5 :=
  face_law (by decide) (by linarith [t5_pos]) (allSep_ppt sep5_endpoint) (rigid_sound5 complete5)
theorem faces6 : FaceLaw 6 2 :=
  face_law (by decide) (by norm_num) (allSep_ppt sep6_endpoint) (rigid_sound6 complete6)

theorem at_most_one {p : ℕ} {r : ℝ} (h : pairAt p r) :
    FaceLaw p r ∧ KernelLine p r ∧ BoundaryLaw p r := by
  have hf : FaceLaw p r := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact faces4
    · exact faces5
    · exact faces6
  have hs : AllSep p r := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sep4_endpoint
    · exact sep5_endpoint
    · exact sep6_endpoint
  exact ⟨hf,line_from_face hf,boundary_from_face (at_positive h) hs hf⟩
/-- Fix a rank-p projection. Its individual separable and PPT intervals
    both stop exactly at the absolute threshold iff it belongs to the one
    displayed local-unitary orbit. Other projections can continue farther. -/
theorem fixed_threshold {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P) :
    (EndsAt Zeta2.Sep P r ↔ CanonicalCut p P) ∧
    (EndsAt Zeta2.PPT P r ↔ CanonicalCut p P) := by
  obtain ⟨a,b⟩ := (at_most_one h).2.2 P hp
  exact ⟨a.trans (ppt_classification h hp),b.trans (ppt_classification h hp)⟩

theorem beyond_elsewhere {p : ℕ} {r : ℝ} (h : pairAt p r)
    {P : Op} (hp : IsProjection p P) (hn : ¬ CanonicalCut p P) :
    ∃ t : ℝ, r < t ∧ Zeta2.Sep (1+t • P) := by
  by_contra! h0
  exact hn ((fixed_threshold h hp).1.mp h0)

end
end Wave

set_option pp.fullNames true
#print Wave.FaceLaw
#print Wave.KernelLine
#print Wave.BoundaryLaw
#print axioms Wave.faces4
#print axioms Wave.faces5
#print axioms Wave.faces6
#print axioms Wave.at_most_one
#print Wave.EndsAt
#print Wave.CanonicalCut
#print axioms Wave.fixed_threshold
#print axioms Wave.beyond_elsewhere
