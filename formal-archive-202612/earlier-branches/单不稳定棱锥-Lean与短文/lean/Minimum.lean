import Normalized
import Mathlib.Tactic.IntervalCases
namespace Pyramid

/-- Exact finite coordinate model of the normalized upper graph. A
supporting-line test is imposed on every upper edge. The other half is
obtained by reflection; the rightmost edge joins the reflected pair.
The apex is (a,0,h). -/
structure MirrorData (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) : Prop extends Rim k X Y where
  strictSides : ∀ i, i < k → ∀ j, j ≤ k → j ≠ i → j ≠ i+1 →
    (X (i+1)-X i)*(Y j-Y i) < (Y (i+1)-Y i)*(X j-X i)
  high : 0 < h
  centered : projectionX k X Y a = 0
  apexBlocked : ∃ j, j ≤ k ∧ 3*h^2/4 ≤ a*(X j-a)
  upperBlocked : ∀ i, i < k →
       0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) ∨
       0 ≤ block (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2)) ∨
       h^2/4 ≤ block (X (i+1)) (Y (i+1)) a 0

theorem MirrorData.bound {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ}
    (w : MirrorData k X Y a h) : 16 ≤ 2*k+2 := by
  obtain ⟨j,hj,hb⟩ := w.apexBlocked
  have hl := w.toRim.monoX 0 j (by omega) hj
  rw [w.root.1] at hl
  exact normalized_lower k X Y a h w.toRim w.high w.centered
    ⟨X j,hl,w.toRim.monoX j k hj le_rfl,by linarith [sq_nonneg h]⟩ w.upperBlocked

theorem MirrorData.root_strict {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ}
    (w : MirrorData k X Y a h) :
    (∀ j, 0 < j → j ≤ k → block (-1) 0 (X j) (Y j) < 0 ∧
      block (-1) 0 (X j) (-Y j) < 0) ∧ block (-1) 0 a 0 - h^2/4 < 0 := by
  obtain ⟨j,hj,hb⟩ := w.apexBlocked
  have hl := w.toRim.monoX 0 j (by omega) hj
  rw [w.root.1] at hl
  have ha := (axis_inside a (X k) _ h w.endX w.high hl (w.toRim.monoX j k hj le_rfl)
    (by linarith [sq_nonneg h])).1
  unfold block
  constructor
  · intro u hu hk
    have he := w.toRim.monoX 1 u hu hk
    have hm := w.inc 0 w.length
    rw [w.root.1] at hm
    constructor <;> linarith
  · linarith [sq_nonneg h]

noncomputable def exX : ℕ → ℝ
  | 0 => -1
  | 1 => -67307/100000
  | 2 => -43373/100000
  | 3 => -19470/100000
  | 4 => 3488/100000
  | 5 => 24163/100000
  | 6 => 40785/100000
  | _ => 50892/100000

noncomputable def exY : ℕ → ℝ
  | 0 => 0
  | 1 => 46892/100000
  | 2 => 63277/100000
  | 3 => 69918/100000
  | 4 => 68738/100000
  | 5 => 60460/100000
  | 6 => 45565/100000
  | 7 => 24778/100000
  | _ => -24778/100000

noncomputable def exA : ℝ := 198054848822048/(3920330609*100000)

set_option maxHeartbeats 1800000

theorem ex_rim : Rim 7 exX exY := by
  constructor
  · decide
  · norm_num [exX,exY]
  · norm_num [exX]
  · norm_num [exX,exY]
  all_goals
    intro i h
    interval_cases i <;> norm_num [exX,exY]

theorem ex_support : ∀ i, i < 7 → ∀ j, j ≤ 7 → j ≠ i → j ≠ i+1 →
    (exX (i+1)-exX i)*(exY j-exY i) < (exY (i+1)-exY i)*(exX j-exX i) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> norm_num [exX,exY]

theorem ex_projection : projectionX 7 exX exY exA = 0 := by
  unfold projectionX
  rw [section_centroid]
  norm_num [baseX,areaFan,momentFan,crossW,exX,exY,exA]

theorem ex_model : MirrorData 7 exX exY exA (1/100) := by
  refine ⟨ex_rim,ex_support,by norm_num,ex_projection,?_,?_⟩
  · exact ⟨7,le_rfl,by norm_num [exA,exX]⟩
  · intro i hi
    left
    interval_cases i <;> norm_num [block,exX,exY]

def counts : Set ℕ := {v | ∃ (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ),
    MirrorData k X Y a h ∧ v = 2*k+2}

theorem normalized_minimum : IsLeast counts 16 := by
  constructor
  · exact ⟨7,exX,exY,exA,1/100,ex_model,rfl⟩
  · rintro v ⟨k,X,Y,a,h,hw,rfl⟩
    exact hw.bound
#print axioms MirrorData.bound
#print axioms MirrorData.root_strict
#print axioms ex_rim
#print axioms ex_support
#print axioms ex_projection
#print axioms ex_model
#print axioms normalized_minimum
end Pyramid
