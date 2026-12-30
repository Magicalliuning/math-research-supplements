import ShortPath
import VolumeGoal

/-! Zero volume on the part of the thirteen-label parameter box covered
by the short-fan obstruction. No separate tree enumeration is required. -/
open V13.Shell V13.Orbit V13.Orbit.Motion V13.FanCover V13.Separation Set MeasureTheory
noncomputable section
namespace V13.ShortFan

def coveredPair {ι : Type} (X : ι → E) (r : ι) :=
  ∃ m, walk X r m 2 ∧ ∀ i, walk X r i 2 ∨ walk X m i 3

variable {n : ℕ} {c : Controls n}

theorem generatedFrame (pos : 0 < volumeValue c) (z : defect c = 0) :
    Body (generatedHull c) ∧
    hull (output c) = view (generatedHull c) (LinearMap.id : E →ₗ[ℝ] E) '' generatedHull c ∧
    output c 0 ≠ 0 ∧ V13.Separation.support (output c) 0 := by
  have root : output c 0 = north := atRoot c _
  obtain ⟨h,cen⟩ := (balance_iff root).mp ((positiveBalanced c).mpr ⟨pos,z⟩)
  let v := anchorAt (output c) north
  have e : spoke v = output c := by
    funext i
    change output c i-north-centroid (hull (anchorAt (output c) north)) = output c i
    rw [cen,sub_neg_eq_add,sub_add_cancel]
  have eq : observation v LinearMap.id = output c := e
  have nz : output c 0 ≠ 0 := norm_pos_iff.mp (by rw [root,northUnit];exact one_pos)
  have t := viewed v (LinearMap.id : E →ₗ[ℝ] E)
  rw [eq] at t
  have low := zeroSupport h
  rw [show spoke (anchorAt (output c) north) = output c from e] at low
  exact ⟨h,t,nz,low⟩

theorem zeroVolume (z : defect c = 0) (cov : coveredPair (output c) 0) :
    volumeValue c = 0 := by
  have nn : 0 ≤ volumeValue c := ENNReal.toReal_nonneg
  apply le_antisymm _ nn
  by_contra! pos
  obtain ⟨h,same,nz,low⟩ := generatedFrame pos z
  obtain ⟨m,p,maps⟩ := cov
  obtain ⟨i,a,b⟩ := escape h same nz low p
  exact (maps i).elim a b

theorem remaining13 : minimum = 14 ↔
    ∀ c : Controls 12, bounded c → defect c = 0 →
      ¬coveredPair (output c) 0 → volumeValue c = 0 := by
  obtain ⟨t,_,best,_⟩ := maximum 12
  rw [noThirteen best]
  constructor
  · intro e c bd z _
    have up := best.2 (show volumeValue c ∈ volumes 12 from .inr ⟨c,⟨bd,z⟩,rfl⟩)
    exact le_antisymm (up.trans_eq e) ENNReal.toReal_nonneg
  intro check
  rcases best.1 with h|⟨c,⟨bd,z⟩,eq⟩
  · exact h
  rw [← eq]
  by_cases cov : coveredPair (output c) 0
  · exact zeroVolume z cov
  exact check c bd z cov

end V13.ShortFan
#print V13.ShortFan.coveredPair
#check V13.ShortFan.remaining13
#print axioms V13.ShortFan.generatedFrame
#print axioms V13.ShortFan.zeroVolume
#print axioms V13.ShortFan.remaining13
