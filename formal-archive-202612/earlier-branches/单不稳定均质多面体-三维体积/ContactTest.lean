import Barycentre

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

/-- Strict radial support. Equality at a second point fails the test. -/
def touch (K : Set E) (g x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, y≠x → inner ℝ (x-g) (y-x)<0

def single (K : Set E) : Prop :=
  ∀ x y, touch K (centre3 K) x → touch K (centre3 K) y → x=y

theorem affineScore (g x y z : E) {a b : ℝ} (ab : a+b=1) :
    inner ℝ (x-g) (a • y + b • z-x) =
    a*inner ℝ (x-g) (y-x)+b*inner ℝ (x-g) (z-x) := by
  have e : a • y + b • z-x = a • (y-x) + b • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem strictConvexSide (g x : E) :
    Convex ℝ {y : E | y=x ∨ inner ℝ (x-g) (y-x)<0} := by
  intro y hy z hz a b ha hb ab
  rcases ha.eq_or_lt with e | ap
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using hz
  rcases hb.eq_or_lt with e | bp
  · rw [← e,add_zero] at ab
    simpa [← e,ab] using hy
  simp only [Set.mem_ofPred_eq,affineScore g x y z ab]
  rcases hy with rfl|hy <;> rcases hz with h|hz
  · left;rw [h,← add_smul,ab,one_smul]
  · right;simpa using mul_neg_of_pos_of_neg bp hz
  · right;rw [h];simpa using mul_neg_of_pos_of_neg ap hy
  · exact Or.inr (add_neg (mul_neg_of_pos_of_neg ap hy) (mul_neg_of_pos_of_neg bp hz))

/-- A strict contact must be a generator, without an extremality oracle. -/
theorem touchHull (S : Set E) (g x : E) :
    touch (convexHull ℝ S) g x ↔ touch S g x := by
  constructor
  · rintro ⟨hx,h⟩
    have small (y : E) (hy : y ∈ S) := h y (subset_convexHull ℝ S hy)
    refine ⟨?_,small⟩
    by_contra miss
    have sub : S ⊆ {y : E | inner ℝ (x-g) (y-x)<0} := fun y hy =>
      small y hy (fun e => miss (e ▸ hy))
    have c : Convex ℝ {y : E | inner ℝ (x-g) (y-x)<0} := by
      intro y hy z hz a b ha hb ab
      simp only [Set.mem_ofPred_eq,affineScore g x y z ab] at *
      rcases ha.eq_or_lt with e|ap
      · rw [← e,zero_add] at ab
        simpa [← e,ab] using hz
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ap hy)
        (mul_nonpos_of_nonneg_of_nonpos hb hz.le)
    have bad := convexHull_min sub c hx
    simp at bad
  rintro ⟨hx,h⟩
  have sub : S ⊆ {y : E | y=x ∨ inner ℝ (x-g) (y-x)<0} :=
    fun y hy => or_iff_not_imp_left.mpr (h y hy)
  refine ⟨subset_convexHull ℝ S hx,?_⟩
  intro y hy ne
  exact Or.resolve_left (convexHull_min sub (strictConvexSide g x) hy) ne

theorem vecInj : Function.Injective vec := fun _ _ h => congrArg unpack h

theorem scoreInner (g : E) (v w : V) :
    inner ℝ (vec v-g) (vec w-vec v) = score (unpack g) v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_succ,vec,unpack,score]
  ring!

variable {ι : Type} (v : ι → V)
def pairs (i j : ι) := v i ≠ v j
def spanned : Set E := convexHull ℝ (Set.range (vec ∘ v))

theorem compareAll (g : E) (i : ι) :
    touch (spanned v) g (vec (v i)) ↔ Strict (unpack g) v (pairs v) i := by
  rw [spanned,touchHull]
  constructor
  · intro h j ne
    rw [← scoreInner]
    exact h.2 _ ⟨j,rfl⟩ (vecInj.ne (Ne.symm ne))
  intro h
  refine ⟨⟨i,rfl⟩,?_⟩
  rintro _ ⟨j,rfl⟩ ne
  rw [Function.comp_apply,scoreInner]
  exact h j (fun e => ne (congrArg vec e.symm))

theorem singleIff (inj : Function.Injective v) :
    single (spanned v) ↔ ∀ i j,
      Strict (unpack (centre3 (spanned v))) v (pairs v) i →
      Strict (unpack (centre3 (spanned v))) v (pairs v) j → i=j := by
  constructor
  · intro one i j a b
    exact inj (vecInj (one _ _ ((compareAll v _ i).mpr a) ((compareAll v _ j).mpr b)))
  intro one x y hx hy
  obtain ⟨i,rfl⟩ := ((touchHull _ _ _).mp hx).1
  obtain ⟨j,rfl⟩ := ((touchHull _ _ _).mp hy).1
  rw [one i j ((compareAll v _ i).mp hx) ((compareAll v _ j).mp hy)]

end
end Ambient
