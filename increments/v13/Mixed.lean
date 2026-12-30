import WeightedSpace

open Set MeasureTheory
noncomputable section
namespace V13.Weight

structure Test where
  b : ℝ
  u : E
  c : ℝ
  v : E
  r : E
  a : E
  e : E

namespace Test

def F (t : Test) := aff t.b t.u
def G (t : Test) := aff t.c t.v

def Valid (t : Test) (S : Set E) :=
  t.r ∈ S ∧ t.a ∈ S ∧ t.e ∈ S ∧ t.F t.a ≤ 0 ∧ t.F t.e ≤ 0 ∧
    (∀ x ∈ S, x ≠ t.a → x ≠ t.e → 0 ≤ t.F x) ∧ (∀ x ∈ S, 0 ≤ t.G x)

def payment (t : Test) (z x : E) := t.F x * (t.G x + 4*t.G z)
def cost (t : Test) (z : E) := t.payment z t.r + t.payment z t.a + t.payment z t.e

def weightedTerm (t : Test) (K : Set E) (x y : E) := t.F x * (space K x y * t.G y)

def minor (t : Test) (K : Set E) (y : E) :=
  t.weightedTerm K t.r y + t.weightedTerm K t.a y + t.weightedTerm K t.e y

variable {t : Test} {K S : Set E}

theorem termInt (h : Body K) (t : Test) (x : E) :
    IntegrableOn (t.weightedTerm K x) K volume :=
  (weightInt h x _ _).const_mul _

theorem termMean (h : Body K) (t : Test) {x} (hx : x ∈ K) :
    (∫ y in K, t.weightedTerm K x y) = mass K/20 * t.payment (centroid K) x := by
  unfold weightedTerm G payment
  rw [integral_const_mul,weighted h hx]
  unfold G;ring

theorem minorMean (h : Body (convexHull ℝ S)) (good : t.Valid S) :
    (∫ x in convexHull ℝ S, t.minor (convexHull ℝ S) x) =
      mass (convexHull ℝ S)/20 * t.cost (centroid (convexHull ℝ S)) := by
  obtain ⟨r,a,b,_⟩ := good
  let K := convexHull ℝ S
  have sum : IntegrableOn (fun y => t.weightedTerm K t.r y + t.weightedTerm K t.a y)
      K volume := (termInt h t _).add (termInt h t _)
  unfold minor cost
  unfold K at sum
  rw [integral_add sum (termInt h t _),integral_add (termInt h t _) (termInt h t _),
    termMean h _ (subset_convexHull ℝ S r),termMean h _ (subset_convexHull ℝ S a),
    termMean h _ (subset_convexHull ℝ S b)]
  ring

theorem minorInt (h : Body K) (t : Test) : IntegrableOn (t.minor K) K volume :=
  ((termInt h t _).add (termInt h t _)).add (termInt h t _)

theorem validLower (h : Body (convexHull ℝ S)) (good : t.Valid S)
    {x} (xk : x ∈ convexHull ℝ S) : t.minor (convexHull ℝ S) x ≤ t.F x*t.G x := by
  let K := convexHull ℝ S
  obtain ⟨hr,ha,hb,na,nb,rest,nn⟩ := good
  have ak : t.a ∈ K := subset_convexHull ℝ _ ha
  have bk : t.e ∈ K := subset_convexHull ℝ _ hb
  have rk : t.r ∈ K := subset_convexHull ℝ _ hr
  let L := lift K t.a t.e t.b t.u
  have cv : ConcaveOn ℝ K L := liftCV h ak bk na nb
  have large (y) (hy : y ∈ K) : t.F y ≤ L y := by
    change _ ≤ t.F y - t.F t.a * space K t.a y - t.F t.e * space K t.e y
    linarith only [mul_nonpos_of_nonpos_of_nonneg na (takeMax h ak hy).1,
      mul_nonpos_of_nonpos_of_nonneg nb (takeMax h bk hy).1]
  have sub : S ⊆ {y | y ∈ K ∧ 0 ≤ L y} := by
    intro y hy
    refine ⟨subset_convexHull ℝ _ hy,?_⟩
    change 0 ≤ t.F y - t.F t.a * space K t.a y - t.F t.e * space K t.e y
    by_cases ea : y=t.a
    · subst y; rw [spaceSelf h ak]
      linarith only [mul_nonpos_of_nonpos_of_nonneg nb (takeMax h bk ak).1]
    by_cases eb : y=t.e
    · subst y; rw [spaceSelf h bk]
      linarith only [mul_nonpos_of_nonpos_of_nonneg na (takeMax h ak bk).1]
    exact (rest y hy ea eb).trans (large y (subset_convexHull ℝ _ hy))
  have keep : Convex ℝ {y | y ∈ K ∧ 0 ≤ L y} := by
    rintro v ⟨hv,nv⟩ w ⟨hw,nw⟩ p q hp hq sum
    exact ⟨h.convex hv hw hp hq sum,
      (add_nonneg (mul_nonneg hp nv) (mul_nonneg hq nw)).trans (cv.2 hv hw hp hq sum)⟩
  have non (y) (hy : y ∈ K) : 0 ≤ L y := (convexHull_min sub keep hy).2
  have q := (mul_le_mul_of_nonneg_left (large t.r rk) (takeMax h rk xk).1).trans
    (major h rk cv non xk)
  have pos : 0 ≤ t.G x := by
    have c : Convex ℝ {y | 0 ≤ t.G y} := by
      intro y p z r l m hl hm sum
      change 0 ≤ aff t.c t.v _
      rw [Cut.affCombo sum]
      exact add_nonneg (mul_nonneg hl p) (mul_nonneg hm r)
    exact convexHull_min (fun y hy => nn y hy) c xk
  change space K t.r x * t.F t.r ≤ t.F x - t.F t.a * space K t.a x -
    t.F t.e * space K t.e x at q
  change t.minor K x ≤ _
  unfold minor weightedTerm
  linarith only [mul_le_mul_of_nonneg_right q pos]

end Test

def compatible (S : Set E) (g : E) :=
  ∀ (p q : Test) (b : ℝ) (u : E), p.Valid S → q.Valid S →
    (∀ y, p.F y * p.G y + q.F y * q.G y = aff b u y) →
    p.cost g + q.cost g ≤ 20 * aff b u g

theorem momentNecessary {S : Set E} (h : Body (convexHull ℝ S)) :
    compatible S (centroid (convexHull ℝ S)) := by
  intro p q b u pp qq eq
  let K := convexHull ℝ S
  have hi : IntegrableOn (fun y => p.minor K y + q.minor K y) K volume :=
    (Test.minorInt h p).add (Test.minorInt h q)
  have bound := setIntegral_mono_on hi (affInt h.compact b u) h.compact.measurableSet
    (fun y hy => (add_le_add (Test.validLower h pp hy) (Test.validLower h qq hy)).trans_eq (eq y))
  unfold K at bound
  rw [integral_add (Test.minorInt h p) (Test.minorInt h q),
    Test.minorMean h pp,Test.minorMean h qq,affMean h] at bound
  apply (mul_le_mul_iff_right₀ h.pos).mp
  linarith only [bound]

end V13.Weight
