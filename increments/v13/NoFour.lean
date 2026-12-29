import FirstMark
import FixedFaces

open Set
noncomputable section
namespace V13.Shell

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}

/-- No four-step cover, even with intermediate points anywhere in the
solid. No upper bound on the number of labels is assumed. -/
theorem escapeFour (h : Body (hull v)) (nz : v r ≠ centroid (hull v)) :
    ∃ i, ¬ Walk (hull v) (centroid (hull v)) 4 (v r) (v i) := by
  by_contra! paths
  let K := hull v
  let g := centroid K
  let R := v r-g
  have nr : R ≠ 0 := sub_ne_zero.mpr nz
  have pos := sq_pos_of_pos (norm_pos_iff.mpr nr)
  obtain ⟨i,dir⟩ := opposite h (v r-centroid (hull v)) r
  rw [real_inner_self_eq_norm_sq] at dir
  obtain ⟨P,mem,step,tail⟩ : ∃ P, P ∈ K ∧ canStep R (P-g) ∧ Walk K g 3 P (v i) := by
    cases paths i with
    | cons _ step t => exact ⟨_,t.start,step,t⟩
  obtain ⟨V,ort,eq,hit⟩ := bendPath nz step tail dir
  let F := chart h R V nr eq (ballOfWalk paths)
  have all : F.supports faces := supportAll paths h nr ort eq validAll
  have rx : F.x (v r) = 1 := by
    change inner ℝ R R / ‖R‖^2 = 1
    rw [real_inner_self_eq_norm_sq,div_self pos.ne']
  have ry : F.y (v r) = 0 := by
    change inner ℝ V R / ‖R‖^2 = 0
    rw [real_inner_comm,ort,zero_div]
  have gx : F.x g = 0 := by
    change inner ℝ R (g-g) / ‖R‖^2 = 0
    rw [sub_self,inner_zero_right,zero_div]
  have gy : F.y g = 0 := by
    change inner ℝ V (g-g) / ‖R‖^2 = 0
    rw [sub_self,inner_zero_right,zero_div]
  have vr : v r ∈ K := subset_convexHull ℝ _ (mem_range_self _)
  have base : F.atPoint 1000 0 := ⟨v r,vr,by rw [rx];norm_num,by rw [ry];norm_num⟩
  change reaches (F.x P) (F.y P) _ _ ∨ reaches (F.x P) (F.y P) _ _ at hit
  rcases hit with low|high
  · apply forbidden0 h all base
    apply force h vr mem rx ry gx gy
    simpa only [Int.cast_ofNat] using low
  apply forbidden1 h all base
  apply force h vr mem rx ry gx gy
  simpa only [Int.cast_ofNat] using high

theorem arbitraryHeight (h : Shape v) (m : monoAt (hull v) (v r)) :
    ∃ i, ¬ Walk (hull v) (centroid (hull v)) 4 (v r) (v i) :=
  escapeFour h.body (rootNe h.body m)

theorem tall (h : Shape v) {p : ι → ι} (w : works v r p) :
    ∃ i, ∃ k < Fintype.card ι, 5 ≤ k ∧
      Walk (hull v) (centroid (hull v)) k (v r) (v i) ∧
      ¬ Walk (hull v) (centroid (hull v)) 4 (v r) (v i) := by
  obtain ⟨i,far⟩ := arbitraryHeight h (mono_of_works h w)
  obtain ⟨k,bud,path⟩ := rootWalk h w i
  exact ⟨i,k,bud,le_of_not_gt fun t => far (path.pad (by omega)),path,far⟩

end V13.Shell

#check V13.Shell.escapeFour
#check V13.Shell.arbitraryHeight
#check V13.Shell.tall
#print V13.Walk
#print V13.canStep
#print V13.centroid
#print axioms V13.Shell.bend
#print axioms V13.Shell.bendPath
#print axioms V13.Shell.supportAll
#print axioms V13.Shell.escapeFour
#print axioms V13.Shell.arbitraryHeight
#print axioms V13.Shell.tall
