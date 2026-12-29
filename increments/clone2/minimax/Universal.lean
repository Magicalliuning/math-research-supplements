import minimax.Box
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Radon
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FunProp

noncomputable section
namespace Clone2.Sextic
open Set

abbrev Signature := Fin 5 → ℝ
abbrev Param := ℝ × ℝ

def decode (m : Signature) : Data := ⟨m 0, m 1, m 2, m 3, m 4⟩
def price (p : Param) (m : Signature) : ℝ := (decode m).cost p.1 p.2

theorem convex_box : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
theorem compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc
theorem box_nonempty : box.Nonempty := ⟨(0,0), by norm_num [box]⟩

theorem hessian {m : Data} (hr : m.regular) (x y : ℝ) :
    0 ≤ m.d1*x^2+2*m.d2*x*y+m.d3*y^2 := by
  rcases hr.1.eq_or_lt with he|he
  · obtain ⟨_,h1,h2⟩ := hr.2.2.2.1 he.symm
    simp [← he,h1,h2]
  apply nonneg_of_mul_nonneg_right _ he
  have hh := mul_nonneg hr.2.1 (sq_nonneg y)
  unfold Data.det at hh
  linarith only [hh,sq_nonneg (m.d1*x+m.d2*y)]

theorem convex_left {m : Signature} (hr : (decode m).regular) :
    ConvexOn ℝ box (fun p => price p m) := by
  refine ⟨convex_box, ?_⟩
  intro p _ q _ a b ha hb he
  have h := mul_nonneg (mul_nonneg ha hb) (hessian hr (p.1-q.1) (p.2-q.2))
  simp only [price,Data.cost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show b = 1-a by linarith] at h ⊢
  linarith only [h]

theorem concave_right (p : Param) {S : Set Signature} (h : Convex ℝ S) :
    ConcaveOn ℝ S (price p) := by
  refine ⟨h,?_⟩
  intro x _ y _ a b _ _ _
  simp only [price,decode,Data.cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact le_of_eq (by ring)

theorem continuous_left (m : Signature) : Continuous (fun p => price p m) := by
  unfold price Data.cost
  fun_prop

theorem continuous_right (p : Param) : Continuous (price p) := by
  unfold price Data.cost decode
  fun_prop

def allowed (m : Signature) := box ∩ {p | price p m ≤ 0}

theorem finite_mixture {S : Set Signature} (hc : Convex ℝ S)
    (hr : ∀ m ∈ S, boxed (decode m)) (V : Finset S)
    (no : ¬ ∃ p ∈ box, ∀ m ∈ V, price p m.val ≤ 0) :
    ∃ y ∈ convexHull ℝ (Subtype.val '' (V : Set S)), ¬(decode y).passes := by
  let t := Subtype.val '' (V : Set S)
  have ht : t.Finite := V.finite_toSet.image _
  have hs : t ⊆ S := by rintro _ ⟨m,_,rfl⟩; exact m.property
  have hx := convexHull_min hs hc
  have hfin (p : Param) (hp : p ∈ box) : ∃ m ∈ t, 0 < price p m := by
    by_contra! h
    exact no ⟨p,hp,fun m hm => h _ ⟨m,hm,rfl⟩⟩
  obtain ⟨y,hy,hy'⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f:=price)
    box_nonempty compact_box
    (fun y _ => (continuous_left y).continuousOn.lowerSemicontinuousOn)
    (fun y hy => (convex_left (hr _ (hx hy)).1).quasiconvexOn)
    (convex_convexHull ℝ t)
    (fun p _ => (continuous_right p).continuousOn.upperSemicontinuousOn)
    (fun p _ => (concave_right p (convex_convexHull ℝ t)).quasiconcaveOn)
    convex_box ht (subset_convexHull ℝ t) hfin
  refine ⟨y,hy,fun h => ?_⟩
  obtain ⟨p,hp,hv⟩ := (compact_witness (hr _ (hx hy))).mp h
  exact (hy' p hp).not_ge hv

theorem three_instances {S : Set Signature} (hc : Convex ℝ S)
    (hr : ∀ m ∈ S, boxed (decode m)) (no : ¬ ∃ p ∈ box, ∀ m ∈ S, price p m ≤ 0) :
    ∃ V : Finset S, V.card ≤ 3 ∧
      (¬ ∃ p ∈ box, ∀ m ∈ V, price p m.val ≤ 0) ∧
      ∃ y ∈ convexHull ℝ (Subtype.val '' (V : Set S)), ¬(decode y).passes := by
  classical
  have h : ∃ V : Finset S, V.card ≤ 3 ∧ ¬ ∃ p ∈ box, ∀ m ∈ V, price p m.val ≤ 0 := by
    by_contra! good
    have h1 (m : S) : Convex ℝ (allowed m.val) :=
      (convex_left (hr _ m.property).1).quasiconvexOn 0
    have h2 (m : S) : IsCompact (allowed m.val) :=
      compact_box.inter_right (isClosed_le (continuous_left _) continuous_const)
    have h3 (V : Finset S) (hs : V.card ≤ Module.finrank ℝ Param + 1) :
        (⋂ i ∈ V, allowed i.val).Nonempty := by
      obtain ⟨p,hp,hu⟩ := good V (by simpa [Param,Module.finrank_prod] using hs)
      exact ⟨p,mem_iInter₂.mpr fun i hi => ⟨hp,hu i hi⟩⟩
    obtain ⟨p,hp⟩ := Convex.helly_theorem_compact' h1 h2 h3
    rcases S.eq_empty_or_nonempty with h|⟨m,hm⟩
    · obtain ⟨x,hx⟩ := box_nonempty
      exact no ⟨x,hx,by simp [h]⟩
    · have he (k : S) := mem_iInter.mp hp k
      exact no ⟨p,(he ⟨m,hm⟩).1,fun k hk => (he ⟨k,hk⟩).2⟩
  obtain ⟨V,hv,hno⟩ := h
  exact ⟨V,hv,hno,finite_mixture hc hr V hno⟩

theorem uniform {S : Set Signature} (hc : Convex ℝ S)
    (hr : ∀ m ∈ S, boxed (decode m)) :
    (∀ m ∈ S, (decode m).passes) ↔ ∃ p ∈ box, ∀ m ∈ S, price p m ≤ 0 := by
  constructor
  · intro h
    by_contra no
    obtain ⟨V,_,_,m,hm,hbad⟩ := three_instances hc hr no
    have hs : Subtype.val '' (V : Set S) ⊆ S := by
      rintro _ ⟨x,_,rfl⟩; exact x.property
    exact hbad (h m ((convexHull_min hs hc) hm))
  · rintro ⟨p,hp,h⟩ m hm
    exact (compact_witness (hr m hm)).mpr ⟨p,hp,h m hm⟩

end Clone2.Sextic
