import Main
import Mathlib.Analysis.Convex.KreinMilman

open Set
noncomputable section
namespace V13

variable {ι : Type} {v : ι → E}

/-- A nonempty set of labels with no surviving edge leaving it. -/
def sink (v : ι → E) (s : Finset Tile) (A : Set ι) :=
  A.Nonempty ∧ ∀ i ∈ A, ∀ j, survives v s i j → j ∈ A

def split (v : ι → E) (s : Finset Tile) :=
  ∃ A B : Set ι, Disjoint A B ∧ sink v s A ∧ sink v s B

theorem Body.rangeNE (h : Body (hull v)) : (range v).Nonempty := by
  by_contra! empty
  have small := h.full
  simp [hull,empty] at small

theorem fullBody [Finite ι] (h : (interior (hull v)).Nonempty) : Body (hull v) :=
  ⟨(finite_range v).isCompact_convexHull ℝ,convex_convexHull _ _,h⟩

theorem sink_has_max [Fintype ι] (h : Body (hull v)) {s : Finset Tile}
    (ps : pack (hull v) s) {A : Set ι} (ha : sink v s A) :
    ∃ i ∈ A, unstable (hull v) (centroid (hull v)) (v i) ∧
      ∀ j, v j = v i → j ∈ A := by
  classical
  let S := (Set.toFinite A).toFinset
  have mem (i) : i ∈ S ↔ i ∈ A := Set.Finite.mem_toFinset _
  obtain ⟨a,ha'⟩ := ha.1
  let g := centroid (hull v)
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image S (fun j => ‖v j-g‖^2) ⟨a,(mem a).mpr ha'⟩
  have incl (j) (e : blocked g (v i) (v j)) : j ∈ A :=
    ha.2 i ((mem i).mp hi) j (fun _ hk =>
      budget_of_mean h (affHull hk) ((affBlock _).mpr e) s ps)
  refine ⟨i,(mem i).mp hi,(boundaryIff (finite_range v) h.inside).mpr
    ⟨mem_range_self i,?_⟩,fun j e => incl j (by simp [blocked,e])⟩
  rintro _ ⟨j,rfl⟩ ne
  exact lt_of_not_ge fun b => (rise ne b).not_ge (hi' j ((mem j).mpr (incl j b)))

theorem fiber_sink [Fintype ι] (h : Body (hull v)) {s : Finset Tile}
    (exactS : ∀ i j, survives v s i j ↔ blocked (centroid (hull v)) (v i) (v j))
    {x : E} (hx : unstable (hull v) (centroid (hull v)) x) :
    sink v s {i | v i = x} := by
  have t := (boundaryIff (finite_range v) h.inside).mp hx
  obtain ⟨i,hi⟩ := t.1
  refine ⟨⟨i,hi⟩,?_⟩
  intro k hk j e
  change v k = x at hk
  have b := (exactS k j).mp e
  rw [hk] at b
  exact by_contra fun ne => (t.2 _ (mem_range_self j) ne).not_ge b

/-- Works on arbitrary generating lists. Equal labels at a common vertex
form a closed group. A second group must be disjoint as a set of labels. -/
theorem cuts_iff [Fintype ι] (h : Body (hull v)) :
    (∃! x, unstable (hull v) (centroid (hull v)) x) ↔
      ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) → ¬split v s := by
  constructor
  · rintro ⟨_,_,uniq⟩ s ps _ ⟨A,B,d,hA,hB⟩
    obtain ⟨i,hi,ui,_⟩ := sink_has_max h ps hA
    obtain ⟨j,_,uj,all⟩ := sink_has_max h ps hB
    exact Set.disjoint_left.mp d hi (all i ((uniq _ ui).trans (uniq _ uj).symm))
  · intro good
    obtain ⟨s,ps,small,graph⟩ := exactGraphOnHull h
    obtain ⟨_,⟨a,_⟩⟩ := h.rangeNE
    have all : sink v s univ := ⟨⟨a,mem_univ a⟩,fun _ _ j _ => mem_univ j⟩
    obtain ⟨i,_,ui,_⟩ := sink_has_max h ps all
    refine ⟨v i,ui,fun x hx => ?_⟩
    by_contra ne
    apply good s ps small
    refine ⟨_,_,?_,fiber_sink h graph hx,fiber_sink h graph ui⟩
    exact Set.disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)

theorem strip [Fintype ι] (h : Body (hull v)) :
    ∃ m ≤ Fintype.card ι, ∃ w : Fin m → E, Shape w ∧ hull w = hull v := by
  classical
  let V := (hull v).extremePoints ℝ
  have incl : V ⊆ range v := extremePoints_convexHull_subset
  have fin : V.Finite := (finite_range v).subset incl
  let : Fintype V := fin.fintype
  let e := (Fintype.equivFin V).symm
  let w := fun i => (e i).val
  have rng : range w = V := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hx; obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have eq : hull w = hull v := by
    rw [hull,rng,← (fin.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints h.compact h.convex
  have n : Fintype.card V ≤ Fintype.card ι := by
    rw [fintypeCard_eq_ncard]
    refine (ncard_le_ncard incl (finite_range v)).trans ?_
    simpa [image_univ,ncard_univ,Nat.card_eq_fintype_card] using
      (ncard_image_le (s := univ) (f := v))
  refine ⟨_,n,w,⟨fun _ _ eq => e.injective (Subtype.ext eq),?_,?_⟩,eq⟩
  · rw [eq,rng]
  · rw [eq]; exact h.full

/-- A single cardinality N now controls all smaller vertex counts. No
injectivity, extremality, spacing, or choice of face lattice on the RHS. -/
theorem atMost (N : ℕ) :
    (∃ m ≤ N, attainable m) ↔
    ∃ v : Fin N → E, (interior (hull v)).Nonempty ∧
      ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) → ¬split v s := by
  constructor
  · rintro ⟨m,le,v,h,_,hm⟩
    obtain ⟨_,⟨i,_⟩⟩ := h.body.rangeNE
    let : Nonempty (Fin m) := ⟨i⟩
    let w := v ∘ Function.invFun (Fin.castLE le)
    have eq : hull w = hull v := by
      rw [hull,hull,show range w = _ from range_comp _ _,
        (Function.invFun_surjective (Fin.castLE_injective le)).range_eq,image_univ]
    have body : Body (hull w) := eq.symm ▸ h.body
    exact ⟨w,body.full,(cuts_iff body).mp (by rw [eq]; exact hm)⟩
  · rintro ⟨v,h,good⟩
    obtain ⟨m,le,w,hw,eq⟩ := strip (fullBody h)
    exact ⟨m,by simpa using le,w,hw,hw.body.inside,by
      rw [eq]; exact (cuts_iff (fullBody h)).mpr good⟩

theorem excludeThrough13 :
    (∀ m ≤ 13, ¬attainable m) ↔
    ∀ v : Fin 13 → E, (interior (hull v)).Nonempty →
      ∃ s, pack (hull v) s ∧ (∀ a ∈ s, a.2 ≤ 1/2) ∧ split v s := by
  have eq := not_congr (atMost 13)
  push Not at eq
  exact eq

end V13
