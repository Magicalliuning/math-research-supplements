import BeamCover
import Through

/-! Lift all thirteen fixed positions to arbitrary real heights.
No valid rooted map exists. The chart may be in either orientation. -/
open V13.Orbit V13.Screen V13.Screen.Profile V13.ShortFan Set
noncomputable section
namespace V13.Barrier.Beam

def mirror (i : Idx) : Idx := if h : i.val=0 then 0 else ⟨13-i.val,by omega⟩

theorem reflection : ∀ i, mirror (mirror i)=i ∧
    (pts (mirror i)).1=(pts i).1 ∧ (pts (mirror i)).2= -(pts i).2 := by decide +kernel

variable {v : Idx → E} {a b c : E} {r : Idx} {p : Idx → Idx}

theorem reflectedHull (v : Idx → E) : hull (v ∘ mirror) = hull v := by
  have on : Function.Surjective mirror := fun i => ⟨mirror i,(reflection i).1⟩
  rw [hull,Set.range_comp,on.range_eq,image_univ];rfl

theorem reflected (h : View pts v a b) : View pts (v ∘ mirror) a (-b) := by
  refine ⟨by rw [reflectedHull];exact h.body,?_,?_⟩
  · intro i
    rw [Function.comp_apply,h.first,(reflection i).2.1]
  intro i
  rw [Function.comp_apply,inner_neg_left,h.second,(reflection i).2.2,Int.cast_neg,neg_neg]

theorem upperHalf (h : View pts v a b) (pos : 0 ≤ inner ℝ b (centroid (hull v))) :
    inBox v a b half := by
  have left := horizontal (x:=readout a) (y:=readout b) h.body h.first h.second
  have right := lower h price8
  have above := lower h price9
  change (Q:ℝ)/50 ≤ inner ℝ a (centroid (hull v)) at left
  norm_num [level,Q] at left right above
  norm_num [inBox,half,Rect.has]
  exact ⟨left,by linarith only [right],pos,by linarith only [above]⟩

theorem noTree (h : View pts v a b) (fr : frame a b c)
    (tree : rooted r p) (ok : weak v r p) : False := by
  rcases le_total 0 (inner ℝ b (centroid (hull v))) with hi|lo
  · exact cover v a b c r p h (upperHalf h hi) fr tree ok
  let f := v ∘ mirror
  let q := mirror ∘ p ∘ mirror
  have neg : 0 ≤ inner ℝ (-b) (centroid (hull f)) := by
    rw [show f=v ∘ mirror from rfl,reflectedHull,inner_neg_left]
    exact neg_nonneg.mpr lo
  have opposite : frame a (-b) c := by
    intro x y
    rw [inner_neg_left,inner_neg_left,neg_mul_neg]
    exact fr _ _
  have diff (i) (n : i ≠ mirror r) : mirror i ≠ r := by
    intro e
    exact n (by rw [← e,(reflection i).1])
  have newTree : rooted (mirror r) q := by
    obtain ⟨d,down⟩ := tree
    refine ⟨d ∘ mirror,fun i n => ?_⟩
    change d (mirror (mirror (p (mirror i)))) < d (mirror i)
    rw [(reflection _).1]
    exact down _ (diff _ n)
  have step : weak f (mirror r) q := by
    intro i n
    simp only [slack,spoke,f,q,Function.comp_apply,reflectedHull,(reflection _).1]
    exact ok _ (diff _ n)
  exact cover f a (-b) c (mirror r) q (reflected h) (upperHalf (reflected h) neg)
    opposite newTree step

theorem noMono (h : Shape v) (pa : ∀ i, inner ℝ a (v i)=(pts i).1)
    (pb : ∀ i, inner ℝ b (v i)=(pts i).2) (fr : frame a b c) (R : E) :
    ¬monoAt (hull v) R := by
  intro m
  obtain ⟨r,e⟩ := ((boundaryIff (finite_range v) h.body.inside).mp ((m R).mpr rfl)).1
  rw [← e] at m
  obtain ⟨p,w⟩ := works_of_mono h m
  have valid : weak v r p := fun i n => (arrow_iff h _ _).mp (w i n).2
  exact noTree ⟨h.body,pa,pb⟩ fr (rankSteps h w) valid

end V13.Barrier.Beam
#check V13.Barrier.Beam.noTree
#check V13.Barrier.Beam.noMono
#print axioms V13.Barrier.Beam.upperHalf
#print axioms V13.Barrier.Beam.noTree
#print axioms V13.Barrier.Beam.noMono
