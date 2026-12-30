import ActiveRows
open Set
noncomputable section
namespace V13.Orbit
variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

def shadow (a b : E) : Six := projCoord a + projCoord b

theorem shadowEval (x y a b : E) :
    evaluate x y (shadow a b) =
      inner ℝ a x * inner ℝ a y + inner ℝ b x * inner ℝ b y := by
  rw [shadow,map_add,evalProj,evalProj]

theorem shadowNe {a b : E} (nz : a ≠ 0) : shadow a b ≠ 0 := by
  intro e
  have q := shadowEval a a a b
  rw [e,map_zero] at q
  exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr (inner_self_ne_zero.mpr nz))
    (mul_self_nonneg _)).ne q

def flatSteps (v : ι → E) (r : ι) (p : ι → ι) (a b : E) :=
  ∀ i, i ≠ r → loss v p a i + loss v p b i ≤ 0

theorem planeAlternative {a b : E} (nz : a ≠ 0) (ok : flatSteps v r p a b) :
    excludes v r p ↔ activeReject v r p (shadow a b) := by
  apply active_iff (shadowNe nz)
  · intro i n
    rw [testRow,shadowEval]
    exact ok i n
  intro s q ray
  simp only [testRow,shadowEval,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (ray a) (ray b)

variable [Fintype ι]
theorem planeImages (h : Shape v) (diff : ∀ i, i ≠ r → p i ≠ i)
    {a b : E} (nz : a ≠ 0) (ok : flatSteps v r p a b) :
    (∀ L : E ≃ₗ[ℝ] E, ¬works (L ∘ v) r p) ↔ activeReject v r p (shadow a b) :=
  (six_iff h diff).trans (planeAlternative nz ok)

theorem liftBox (b : box v r) (tree : rooted r p)
    {x y : E} (nz : x ≠ 0) (ok : flatSteps v r p x y)
    (no : ¬activeReject v r p (shadow x y)) : ∃ m ≤ Fintype.card ι, attainable m :=
  recover b tree (fun q => no ((planeAlternative nz ok).mp q))

end V13.Orbit
