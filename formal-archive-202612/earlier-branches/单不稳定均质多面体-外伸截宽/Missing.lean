import RearRegion

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory
variable {u : ℕ → P} {m k : ℕ} {t L H : ℝ}

theorem Data.frontSlice (s : Data u m k) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (e : slice u (m+k) t=Set.Icc L H) :
    0≤L ∧ L≤1-t ∧ 1-t≤H ∧ slice (hull u m) (m+2) t=Set.Icc 0 H ∧
      width u (m+k) t=H-L ∧ width (hull u m) (m+2) t-width u (m+k) t=L := by
  obtain ⟨a,b,c,d,o⟩ := s.points
  have z : 1-t ∈ slice u (m+k) t :=
    chord a b (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [e] at z
  have p : Body u (m+k) ⟨L,t⟩ := by
    change L ∈ slice u (m+k) t
    rw [e]; exact ⟨le_rfl,z.1.trans z.2⟩
  have l : 0≤L := (s.quadrant p).1
  have h := z.1.trans z.2
  have v : slice (hull u m) (m+2) t=Set.Icc 0 H := by
    ext x
    constructor
    · intro hx
      have lo : 0 ≤ x := by
        obtain ⟨w,g,q,r,_,eq⟩ := s.ray (show Body _ _ ⟨x,t⟩ from hx)
        rw [show x=q*w.x from congrArg P.x eq]
        exact mul_nonneg r (s.quadrant g).1
      refine ⟨lo,?_⟩
      rcases le_total x (1-t) with f|f
      · exact f.trans z.2
      have u' : x ∈ slice u (m+k) t :=
        (s.rearEq (v:=⟨x,t⟩) (by dsimp;linarith only [f])).mp hx
      rw [e] at u'
      exact u'.2
    rintro ⟨lo,hi⟩
    rcases le_total x (1-t) with f|f
    · exact triangle c d o lo ht.1 (by dsimp;linarith only [f])
    apply s.subset
    change x ∈ slice u (m+k) t
    rw [e];exact ⟨z.1.trans f,hi⟩
  refine ⟨l,z.1,z.2,v,?_⟩
  simp only [width,e,v,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (sub_nonneg.mpr h),
    ENNReal.toReal_ofReal (l.trans h)]
  constructor <;> first | trivial | ring

/-- Actual retained and deleted widths on a common closed cell.
Both functions are affine there. Cells at repeated heights are never
divided by their length. -/
theorem Data.pieces (s : Data u m k) (r : Polygon u (m+k))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ l h, Cell u (m+k) l h ∧ t ∈ Set.Icc l h ∧ 0≤l ∧ h≤1 ∧
      ∃ i j, i<m+k ∧ j<m+k ∧ ∀ y ∈ Set.Icc l h,
        width u (m+k) y=atX (u j) (u (j+1)) y-atX (u i) (u (i+1)) y ∧
        width (hull u m) (m+2) y-width u (m+k) y=atX (u i) (u (i+1)) y := by
  have z : 0 ∈ levels u (m+k) := by
    have e := level u (Nat.zero_le (m+k));rw [s.first] at e;exact e
  have o : 1 ∈ levels u (m+k) := by
    have e := level u (show m≤m+k by omega);rw [s.contact] at e;exact e
  have good : ∃ l h, Cell u (m+k) l h ∧ t ∈ Set.Icc l h ∧ 0≤l ∧ h≤1 := by
    let S := (levels u (m+k)).filter (fun y => y≤1)
    have a : 0 ∈ S := Finset.mem_filter.mpr ⟨z,zero_le_one⟩
    have b : 1 ∈ S := Finset.mem_filter.mpr ⟨o,le_rfl⟩
    obtain ⟨l,hl,h,hh,g,f,e⟩ := cells S t a b zero_lt_one ht.1 ht.2
    obtain ⟨i,hi,d⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    have li := Finset.mem_range.mp hi
    have up := (Finset.mem_filter.mp hh).2
    refine ⟨l,h,⟨(Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hh).1,g,?_⟩,e,?_,up⟩
    · intro y hy
      rcases le_total y 1 with w|w
      · exact f y (Finset.mem_filter.mpr ⟨hy,w⟩)
      exact Or.inr (up.trans w)
    · rw [← d];exact (s.quad i (by omega)).2
  obtain ⟨l,h,c,g,a,b⟩ := good
  obtain ⟨i,j,hi,hj,d,w⟩ := c.crossings r
  refine ⟨l,h,c,g,a,b,i,j,hi,hj,?_⟩
  intro y hy
  have lo : y ∈ Set.Icc (0:ℝ) 1 := ⟨a.trans hy.1,hy.2.trans b⟩
  exact (s.frontSlice lo (r.strip hi hj c.gap d w hy)).2.2.2.2

theorem deletedIntegral {w : ℕ → P} {n : ℕ} (r : Polygon u (m+k)) (q : Polygon w n) :
    2*(∫ y : ℝ, width w n y-width u (m+k) y)=area w n a-area u (m+k) a ∧
    6*(∫ y : ℝ, y*(width w n y-width u (m+k) y))=mass w n a P.y-mass u (m+k) a P.y := by
  have aw : Integrable (width w n) volume := by
    simpa using (q.integrate (continuous_const (y:=(1:ℝ)))).1
  have au : Integrable (width u (m+k)) volume := by
    simpa using (r.integrate (continuous_const (y:=(1:ℝ)))).1
  constructor
  · rw [integral_sub aw au,mul_sub,q.volume,r.volume]
  · simp_rw [mul_sub]
    rw [integral_sub (q.integrate (continuous_id' (X:=ℝ))).1
      (r.integrate (continuous_id' (X:=ℝ))).1,mul_sub,q.moment,r.moment]

end
end Chord
