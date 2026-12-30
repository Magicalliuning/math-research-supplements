import Coefficient

open Set MeasureTheory
noncomputable section
namespace V13.Weight
variable {K S : Set E} {a b r u : E} {d : ℝ}

theorem major (h : Body K) (hr : r ∈ K) {f : E → ℝ} (cv : ConcaveOn ℝ K f)
    (nn : ∀ x ∈ K, 0 ≤ f x) {x : E} (hx : x ∈ K) :
    space K r x * f r ≤ f x := by
  obtain ⟨n,l,y,hy,eq⟩ := takeMax h hr hx
  have q := cv.2 hr hy n (sub_nonneg.mpr l) (add_sub_cancel _ _)
  rw [← eq,smul_eq_mul,smul_eq_mul] at q
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l) (nn y hy))) q

theorem majorMean (h : Body K) (hr : r ∈ K) {f : E → ℝ} (cv : ConcaveOn ℝ K f)
    (nn : ∀ x ∈ K, 0 ≤ f x) (hi : IntegrableOn f K volume) :
    mass K/4 * f r ≤ ∫ x in K, f x := by
  have m := setIntegral_mono_on ((spaceInt h r).mul_const (f r)) hi h.compact.measurableSet
    (fun _ hx => major h hr cv nn hx)
  rwa [integral_mul_const,averageSpace h hr] at m

def lift (K : Set E) (a b : E) (d : ℝ) (u : E) (x : E) :=
  aff d u x - aff d u a * space K a x - aff d u b * space K b x

theorem liftCV (h : Body K) (ha : a ∈ K) (hb : b ∈ K)
    (na : aff d u a ≤ 0) (nb : aff d u b ≤ 0) :
    ConcaveOn ℝ K (lift K a b d u) := by
  refine ⟨h.convex,?_⟩
  intro x hx y hy p q hp hq sum
  have v := mul_le_mul_of_nonpos_left (mix h ha hx hy hp hq sum) na
  have w := mul_le_mul_of_nonpos_left (mix h hb hx hy hp hq sum) nb
  simp only [lift,smul_eq_mul,Cut.affCombo sum]
  linarith only [v,w]

theorem spaceSelf (h : Body K) (ha : a ∈ K) : space K a a = 1 :=
  (takeMax h ha ha).2.1.antisymm
    (bound h ha zero_le_one le_rfl ha (by simp))

theorem pairLoss (h : Body (convexHull ℝ S)) (ha : a ∈ S) (hb : b ∈ S)
    (hr : r ∈ convexHull ℝ S) (na : aff d u a ≤ 0) (nb : aff d u b ≤ 0)
    (other : ∀ x ∈ S, x ≠ a → x ≠ b → 0 ≤ aff d u x) :
    aff d u r + aff d u a + aff d u b ≤ 4*aff d u (centroid (convexHull ℝ S)) := by
  let K := convexHull ℝ S
  let F := lift K a b d u
  have ak : a ∈ K := subset_convexHull ℝ _ ha
  have bk : b ∈ K := subset_convexHull ℝ _ hb
  have cv : ConcaveOn ℝ K F := liftCV h ak bk na nb
  have large (x) (hx : x ∈ K) : aff d u x ≤ F x := by
    unfold F lift
    linarith only [mul_nonpos_of_nonpos_of_nonneg na (takeMax h ak hx).1,
      mul_nonpos_of_nonpos_of_nonneg nb (takeMax h bk hx).1]
  have sub : S ⊆ {x | x ∈ K ∧ 0 ≤ F x} := by
    intro x hx
    refine ⟨subset_convexHull ℝ _ hx,?_⟩
    by_cases ea : x=a
    · subst x; unfold F lift; rw [spaceSelf h ak]
      linarith only [mul_nonpos_of_nonpos_of_nonneg nb (takeMax h bk ak).1]
    by_cases eb : x=b
    · subst x; unfold F lift; rw [spaceSelf h bk]
      linarith only [mul_nonpos_of_nonpos_of_nonneg na (takeMax h ak bk).1]
    exact (other x hx ea eb).trans (large x (subset_convexHull ℝ _ hx))
  have keep : Convex ℝ {x | x ∈ K ∧ 0 ≤ F x} := by
    rintro x ⟨hx,nx⟩ y ⟨hy,ny⟩ p q hp hq sum
    refine ⟨h.convex hx hy hp hq sum,?_⟩
    exact le_trans (add_nonneg (mul_nonneg hp nx) (mul_nonneg hq ny))
      (cv.2 hx hy hp hq sum)
  have nn (x) (hx : x ∈ K) : 0 ≤ F x := (convexHull_min sub keep hx).2
  have ia := (spaceInt h a).const_mul (aff d u a)
  have ib := (spaceInt h b).const_mul (aff d u b)
  have il := affInt h.compact d u
  have hi : IntegrableOn F K volume := (il.sub ia).sub ib
  have g := majorMean h hr cv nn hi
  have eq : (∫ x in K, F x) = mass K * aff d u (centroid K) -
      aff d u a * (mass K/4) - aff d u b * (mass K/4) := by
    unfold F lift K
    have ig : Integrable (fun x => aff d u x - aff d u a * space (convexHull ℝ S) a x)
        (volume.restrict (convexHull ℝ S)) := il.sub ia
    rw [integral_sub ig ib,integral_sub il ia,affMean h,integral_const_mul,
      integral_const_mul,averageSpace h ak,averageSpace h bk]
  change mass K / 4 * F r ≤ ∫ x in K, F x at g
  rw [eq] at g
  have hp : 0 < mass K := h.pos
  apply (mul_le_mul_iff_right₀ h.pos).mp
  change mass K * _ ≤ mass K * (4 * aff d u (centroid K))
  linarith only [g,mul_le_mul_of_nonneg_left (large r hr) hp.le]

end V13.Weight
