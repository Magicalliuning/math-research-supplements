import ProfileRows
import PlaneRows

/-! No root or tree succeeds in the specified planar observation. For a
spatial tree the missing coordinate must supply a quantitative gap. -/
open V13.Orbit V13.ShortFan Set
noncomputable section
namespace V13.Screen.Profile

def readout (a : E) : Form where
  toFun z := inner ℝ a z
  map_add' := inner_add_right a
  map_smul' := by intros;rw [real_inner_smul_right];rfl

variable {v : Idx → E} {a b : E} {r : Idx} {p : Idx → Idx}

structure Fits (v : Idx → E) (a b : E) : Prop where
  full : Body (hull v)
  first : ∀ i, inner ℝ a (v i)=(pts i).1
  second : ∀ i, inner ℝ b (v i)=(pts i).2

theorem atCentroid (h : Fits v a b) :
    ∃ s, (rect s).has (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v))) := by
  let G := centroid (hull v)
  have inside : G ∈ hull v := interior_subset h.full.inside
  have xl : (B:ℝ) ≤ inner ℝ a G := checkedLower (x:=readout a) (y:=readout b)
    h.full h.first h.second generalPosition passes
  have xh : inner ℝ a G ≤ Q := by
    have pos (i) : 0 ≤ aff Q (-a) (v i) := by
      rw [aff,inner_neg_left,h.first,← sub_eq_add_neg,sub_nonneg]
      exact_mod_cast (size i).1
    have e := affHull pos _ inside
    rwa [aff,inner_neg_left,← sub_eq_add_neg,sub_nonneg] at e
  have yl : -(Q:ℝ) ≤ inner ℝ b G := by
    have pos (i) : 0 ≤ aff Q b (v i) := by
      rw [aff,h.second,add_comm,← neg_le_iff_add_nonneg]
      exact_mod_cast (size i).2.1
    have e := affHull pos _ inside
    rwa [aff,add_comm,← neg_le_iff_add_nonneg] at e
  have yh : inner ℝ b G ≤ Q := by
    have pos (i) : 0 ≤ aff Q (-b) (v i) := by
      rw [aff,inner_neg_left,h.second,← sub_eq_add_neg,sub_nonneg]
      exact_mod_cast (size i).2.2
    have e := affHull pos _ inside
    rwa [aff,inner_neg_left,← sub_eq_add_neg,sub_nonneg] at e
  rcases le_total 0 (inner ℝ b G) with sign|sign
  · exact ⟨true,xl,xh,by simpa only [rect,ite_true,Int.cast_zero] using sign,yh⟩
  exact ⟨false,xl,xh,by simpa [rect] using yl,by simpa [rect] using sign⟩

theorem rootCost (h : Fits v a b) (j : Idx) (nj : j ≠ 0) :
    (D:ℝ) ≤ lossAt 0 j (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v))) := by
  obtain ⟨k,hk⟩ := front j nj
  let g := fun z => lossAt 0 j (inner ℝ a z) (inner ℝ b z)
  let w := (-3*(dx 0 j:ℝ)) • a + (-3*(dy 0 j:ℝ)) • b
  let c := 3*lossAt 0 j 0 0 + g (v k)-4*D
  have e (z) : aff c w z = 3*g z+g (v k)-4*D := by
    rw [aff,show w=_+_ from rfl,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    unfold c g lossAt
    ring
  have pos (i) : 0 ≤ aff c w (v i) := by
    rw [e,sub_nonneg]
    unfold g
    rw [h.first,h.second,h.first,h.second]
    exact hk i
  have upper := onePoint h.full (affHull pos)
    (show v k ∈ hull v from subset_convexHull ℝ _ (mem_range_self k))
  rw [e,e] at upper
  change (D:ℝ) ≤ g (centroid (hull v))
  linarith only [upper]

theorem escape (tree : rooted 0 p) (s : Bool) :
    ∃ i, i ≠ 0 ∧ trap s i = true ∧ trap s (p i) = false := by
  let T := Finset.univ.filter fun i => trap s i = true
  have ne : T.Nonempty := by
    cases s
    · exact ⟨2,by decide⟩
    exact ⟨7,by decide⟩
  obtain ⟨rank,down⟩ := tree
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image T rank ne
  have hit := (Finset.mem_filter.mp hi).2
  have n : i ≠ 0 := by
    intro e
    rw [e] at hit
    cases s <;> contradiction
  refine ⟨i,n,hit,?_⟩
  cases bad : trap s (p i) with
  | false => rfl
  | true => exact False.elim ((down i n).not_ge (low _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)))

theorem cost (h : Fits v a b) (tree : rooted r p) :
    ∃ i, i ≠ r ∧ (D:ℝ) ≤ loss v p a i+loss v p b i := by
  have eq (i) : loss v p a i+loss v p b i =
      lossAt i (p i) (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v))) := by
    simp only [loss,spoke,inner_sub_right,h.first,h.second,lossAt,dx,dy,Int.cast_sub]
  by_cases e : r=0
  · subst r
    obtain ⟨s,mem⟩ := atCentroid h
    obtain ⟨i,n,u,w⟩ := escape tree s
    exact ⟨i,n,(eq i).symm ▸ exitCost u w mem⟩
  have n : p 0 ≠ 0 := by
    obtain ⟨rank,d⟩ := tree
    have lt := d 0 (Ne.symm e)
    intro z
    rw [z] at lt
    exact lt_irrefl _ lt
  exact ⟨0,Ne.symm e,by rw [eq];exact rootCost h _ n⟩

theorem noPlane (h : Fits v a b) (tree : rooted r p) : ¬flatSteps v r p a b := by
  intro plane
  obtain ⟨i,n,e⟩ := cost h tree
  have lower : 0 < (D:ℝ) := by norm_num [D]
  exact (lower.trans_le e).not_ge (plane i n)

theorem height (h : Fits v a b) (tree : rooted r p) (pass : weak v r p) (z : E)
    (frame : ∀ U V, inner ℝ U V =
      inner ℝ a U*inner ℝ a V+inner ℝ b U*inner ℝ b V+inner ℝ z U*inner ℝ z V) :
    ∃ i, 2*(Q:ℝ)/25 ≤ |inner ℝ z (spoke v i)| := by
  obtain ⟨i,n,c⟩ := cost h tree
  have w : inner ℝ (spoke v i) (v i-v (p i)) ≤ 0 := by
    rw [show v i-v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
    exact neg_nonpos.mpr (pass _ n)
  rw [frame] at w
  have e : inner ℝ z (v i-v (p i)) = inner ℝ z (spoke v i)-inner ℝ z (spoke v (p i)) := by
    rw [← inner_sub_right];unfold spoke;rw [sub_sub_sub_cancel_right]
  rw [e] at w
  unfold loss at c
  refine ⟨p i,le_of_sq_le_sq ?_ (abs_nonneg _)⟩
  rw [sq_abs,show (2*(Q:ℝ)/25)^2=4*(D:ℝ) by norm_num [D,Q]]
  linarith only [c,w,sq_nonneg (2*inner ℝ z (spoke v i)-inner ℝ z (spoke v (p i)))]

end V13.Screen.Profile
#print axioms V13.Screen.Profile.atCentroid
#print axioms V13.Screen.Profile.rootCost
#print axioms V13.Screen.Profile.cost
#print axioms V13.Screen.Profile.noPlane
#print axioms V13.Screen.Profile.height
