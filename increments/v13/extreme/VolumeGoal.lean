import ControlCompact
import HullContinuity

/-!
The positive-volume obstruction as a maximum over one compact cube.
The first moment is left unnormalized, so the objective and all equality
constraints extend continuously across collapse to a plane or line.
-/
open Set MeasureTheory V13.Partition
noncomputable section
namespace V13.Orbit.Motion
variable {n : ℕ}

def generatedHull (c : Controls n) := hull (anchorAt (output c) north)
def volumeValue (c : Controls n) := mass (generatedHull c)
def defect (c : Controls n) := ∫ x in generatedHull c, x+north

theorem labelsContinuous (n : ℕ) :
    Continuous (fun c : Controls n => anchorAt (output c) north) :=
  continuous_pi fun i => ((continuous_apply i).comp (outputContinuous n)).sub continuous_const

theorem volumeContinuous (n : ℕ) : Continuous (volumeValue (n:=n)) :=
  continuousMass.comp (labelsContinuous n)

theorem defectContinuous (n : ℕ) : Continuous (defect (n:=n)) :=
  (hullIntegral (fun x => x+north) (continuous_id.add continuous_const)).comp (labelsContinuous n)

theorem positiveVolume (c : Controls n) :
    0 < volumeValue c ↔ Body (generatedHull c) := by
  refine ⟨fun h => fullBody ?_,fun h => h.pos⟩
  by_contra empty
  have z : volume (generatedHull c) = 0 := notFull (convex_convexHull ℝ _) empty
  simp [volumeValue,mass,Measure.real,z] at h

theorem defect_eq (c : Controls n) (h : Body (generatedHull c)) :
    defect c = volumeValue c • (centroid (generatedHull c)+north) := by
  have f : Integrable (fun x : E => x) (volume.restrict (generatedHull c)) :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have a : Integrable (fun _ : E => north) (volume.restrict (generatedHull c)) :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  rw [defect,integral_add f a,setIntegral_const,volumeValue,centroid,smul_add,smul_inv_smul₀ h.pos.ne']
  rfl

theorem positiveBalanced (c : Controls n) :
    balance (output c) north ↔ 0 < volumeValue c ∧ defect c=0 := by
  rw [balance_iff (show output c 0=north from atRoot _ _),positiveVolume]
  change Body (generatedHull c) ∧ centroid (generatedHull c) = -north ↔ _
  refine and_congr_right fun h => ?_
  have pos := (positiveVolume c).mpr h
  rw [defect_eq _ h,smul_eq_zero,or_iff_right pos.ne',add_eq_zero_iff_eq_neg]

def volumes (n : ℕ) : Set ℝ :=
  insert 0 (volumeValue '' {c : Controls n | bounded c ∧ defect c=0})

theorem compactVolumes (n : ℕ) : IsCompact (volumes n) := by
  have f : IsCompact {c : Controls n | bounded c ∧ defect c=0} :=
    (cubeCompact n).inter_right (isClosed_eq (defectContinuous n) continuous_const)
  exact (f.image (volumeContinuous n)).insert _

theorem maxCriterion {t : ℝ} (h : IsGreatest (volumes n) t) :
    minimum ≤ n+1 ↔ 0 < t := by
  rw [continuousTest]
  constructor
  · rintro ⟨c,bd,b⟩
    have e := (positiveBalanced c).mp b
    exact e.1.trans_le (h.2 (Or.inr ⟨c,⟨bd,e.2⟩,rfl⟩))
  intro pos
  rcases h.1 with e|⟨c,⟨bd,z⟩,eq⟩
  · exact (pos.ne' e).elim
  exact ⟨c,bd,(positiveBalanced c).mpr ⟨eq.symm ▸ pos,z⟩⟩

theorem maximum (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ IsGreatest (volumes n) t ∧ (minimum ≤ n+1 ↔ 0 < t) := by
  have z : 0 ∈ volumes n := Or.inl rfl
  obtain ⟨t,m,b⟩ := (compactVolumes n).exists_isMaxOn ⟨0,z⟩ continuous_id.continuousOn
  have greatest : IsGreatest (volumes n) t := ⟨m,fun _ e => b e⟩
  exact ⟨t,greatest.2 z,greatest,maxCriterion greatest⟩

theorem noThirteen {t : ℝ} (h : IsGreatest (volumes 12) t) : minimum = 14 ↔ t=0 := by
  have nn : 0 ≤ t := h.2 (Or.inl rfl)
  have ub := interval.2
  rw [show (minimum = 14) ↔ 14 ≤ minimum by omega]
  have e := maxCriterion h
  constructor
  · intro lo
    exact le_antisymm (le_of_not_gt (fun pos => by have := e.mpr pos;omega)) nn
  intro z
  by_contra! lt
  have ok := e.mp (by omega)
  linarith

theorem massBand (n : ℕ) :
    n+1 < minimum ↔ ∀ b : ℝ, 0 < b → ∃ ε : ℝ, 0 < ε ∧
      ∀ c : Controls n, bounded c → b ≤ volumeValue c → ε ≤ ‖defect c‖ := by
  constructor
  · intro no b bp
    let T := {c : Controls n | bounded c ∧ b ≤ volumeValue c}
    have cp : IsCompact T :=
      (cubeCompact n).inter_right (isClosed_le continuous_const (volumeContinuous n))
    rcases T.eq_empty_or_nonempty with empty|ne
    · exact ⟨1,one_pos,fun c bd le => False.elim
        (Set.notMem_empty c (empty ▸ (show c ∈ T from ⟨bd,le⟩)))⟩
    obtain ⟨x,⟨bx,vx⟩,best⟩ := cp.exists_isMinOn ne (defectContinuous n).norm.continuousOn
    refine ⟨‖defect x‖,norm_pos_iff.mpr fun z => ?_,fun c bd le => best (show c ∈ T from ⟨bd,le⟩)⟩
    exact no.not_ge ((continuousTest n).mpr ⟨x,bx,(positiveBalanced x).mpr ⟨bp.trans_le vx,z⟩⟩)
  intro h
  by_contra! le
  obtain ⟨x,bx,bal⟩ := (continuousTest n).mp le
  obtain ⟨p,z⟩ := (positiveBalanced x).mp bal
  obtain ⟨ε,ep,f⟩ := h _ p
  have q := f _ bx le_rfl
  rw [z,norm_zero] at q
  exact ep.not_ge q

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.positiveBalanced
#print axioms V13.Orbit.Motion.compactVolumes
#print axioms V13.Orbit.Motion.maximum
#print axioms V13.Orbit.Motion.noThirteen
#print axioms V13.Orbit.Motion.massBand
