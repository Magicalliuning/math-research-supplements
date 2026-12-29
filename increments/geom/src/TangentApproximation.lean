import PolyContacts

/-! Circumscribe an arbitrary convex body using finitely many supporting
planes, retaining every normal requested by a finite width test. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {d : ℕ} {K B : Set (V d)} {I : Type}

def touches (K : Set (V d)) (a : Cut d) :=
  (∀ y ∈ K, a.1 y ≤ a.2) ∧ (∃ x ∈ K, a.1 x = a.2)

lemma supporting (hk : IsConvexBody K) (L : Ax d) :
    ∃ t, touches K (L,t) := by
  obtain ⟨x,hx,h⟩ := hk.1.exists_isMaxOn (hk.2.2.mono interior_subset)
    L.continuous.continuousOn
  exact ⟨L x,fun _ hy => h hy,x,hx,rfl⟩

lemma supporting_subset {S : Finset (Cut d)} (hs : ∀ a ∈ S, touches K a) :
    K ⊆ poly S := fun _ hx a ha => (hs a ha).1 _ hx

lemma supporting_tight {S : Finset (Cut d)} (hs : ∀ a ∈ S, touches K a) :
    ∀ a ∈ S, touches (poly S) a := by
  intro a ha
  obtain ⟨x,hx,he⟩ := (hs a ha).2
  exact ⟨fun _ hy => hy a ha,x,supporting_subset hs hx,he⟩

lemma exclude_outside (hk : IsConvexBody K) {x : V d} (hx : x ∉ K) :
    ∃ a : Cut d, touches K a ∧ a.2 < a.1 x := by
  obtain ⟨L,c,h₁,h₂⟩ := geometric_hahn_banach_point_closed hk.2.1 hk.1.isClosed hx
  obtain ⟨t,ht⟩ := supporting hk (-L)
  obtain ⟨y,hy,he⟩ := ht.2
  refine ⟨_,ht,?_⟩
  change (-L) y = t at he
  exact he.symm.trans_lt (neg_lt_neg (h₁.trans (h₂ y hy)))

lemma clip (hk : IsConvexBody K) (hb : IsCompact B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Cut d), (∀ a ∈ S, touches K a) ∧
      ∀ x ∈ B, x ∈ poly S → infDist x K < δ := by
  classical
  let A := B ∩ {x | δ ≤ infDist x K}
  let U (a : {a : Cut d // touches K a}) := {x | a.val.2 < a.val.1 x}
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const a.val.1.continuous
  have hc : IsCompact A := hb.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hu : A ⊆ ⋃ a, U a := by
    intro x hx
    have hn : x ∉ K := fun h => hδ.not_ge
      ((show δ ≤ infDist x K from hx.2).trans_eq (infDist_zero_of_mem h))
    obtain ⟨a,ha,he⟩ := exclude_outside hk hn
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,he⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hu
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  · intro x hx ht
    by_contra! he
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hs (show x ∈ A from ⟨hx,he⟩))
    exact (show a.val.2 < a.val.1 x from h).not_ge (ht a.val (Finset.mem_image_of_mem _ ha))

lemma box (hk : IsConvexBody K) :
    ∃ S : Finset (Cut d), (∀ a ∈ S, touches K a) ∧ IsCompact (poly S) := by
  classical
  let L (i : Fin d) : Ax d := EuclideanSpace.proj i
  choose b hb using fun i => supporting hk (L i)
  choose c hc using fun i => supporting hk (-L i)
  let S := (Finset.univ.image fun i => (L i,b i)) ∪
    (Finset.univ.image fun i => (-L i,c i))
  refine ⟨S,?_,?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hb i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hc i
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have he : IsCompact (E.symm '' Icc (-c) b) := isCompact_Icc.image E.symm.continuous
  apply he.of_isClosed_subset (poly_closed S)
  intro x hx
  refine ⟨E x,⟨?_,?_⟩,E.symm_apply_apply x⟩
  · intro i
    have hl : -(L i x) ≤ c i := hx (-L i,c i)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    exact neg_le.mp hl
  · intro i
    exact hx (L i,b i)
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))

def listed (S : Finset (Cut d)) (q : I → Cut d) :=
  ∀ i, ∃ t, ((q i).1,t) ∈ S

structure Approx (K B : Set (V d)) (q : I → Cut d) (S : ℕ → Finset (Cut d)) : Prop where
  bound : IsCompact B
  inside : ∀ m, K ⊆ poly (S m)
  outside : ∀ m, poly (S m) ⊆ B
  close : ∀ m, ∀ x ∈ poly (S m), infDist x K < eps m
  touch : ∀ m, ∀ a ∈ S m, touches (poly (S m)) a
  includes : ∀ m, listed (S m) q

theorem approximate (hk : IsConvexBody K) [Fintype I] (q : I → Cut d) :
    ∃ B S, Approx K B q S := by
  classical
  obtain ⟨A,ha,hc⟩ := box hk
  choose t ht using fun i => supporting hk (q i).1
  let Q := Finset.univ.image (fun i => ((q i).1,t i))
  choose C hm hn using fun m => clip hk hc (eps_pos m)
  let S (m : ℕ) := A ∪ Q ∪ C m
  have hs (m) : ∀ a ∈ S m, touches K a := by
    intro a h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact ha a h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ht i
    exact hm m a h
  have hb (m) : poly (S m) ⊆ poly A := fun x hx a h =>
    hx a (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  exact ⟨poly A,S,hc,fun m => supporting_subset (hs m),hb,
    fun m x hx => hn m x (hb m hx) (fun a ha' => hx a (Finset.mem_union_right _ ha')),
    fun m => supporting_tight (hs m),fun _ i => ⟨t i,Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩⟩

end Wang.Width
