import ContactRank

/-! On a polyhedron, the contact witnesses are isolated by ordinary
linear equations selected from the body and the finite test. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {n d : ℕ} {I : Type} {S : Finset (Cut d)}

def poly (S : Finset (Cut d)) := {x : V d | ∀ q ∈ S, q.1 x ≤ q.2}

lemma poly_closed (S : Finset (Cut d)) : IsClosed (poly S) := by
  simp only [poly,ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_le q.1.continuous continuous_const

lemma poly_convex (S : Finset (Cut d)) : Convex ℝ (poly S) := by
  intro x hx y hy a b ha hb he q hq
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
    (mul_le_mul_of_nonneg_left (hy q hq) hb)
  rwa [← add_mul,he,one_mul] at hh

lemma poly_line {x v : V d} (hx : x ∈ poly S) :
    (∀ᶠ t in 𝓝 (0:ℝ), x+t • v ∈ poly S) ↔
      ∀ a ∈ S, a.1 x = a.2 → a.1 v = 0 := by
  constructor
  · intro h a ha he
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have hm : ∀ᶠ t in 𝓝 (0:ℝ), x+(-t) • v ∈ poly S :=
      (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))).eventually h
    obtain ⟨t,hp,h1,h2⟩ := (ht.and ((h.and hm).filter_mono nhdsWithin_le_nhds)).exists
    have h₁ := h1 a ha
    have h₂ := h2 a ha
    rw [map_add,map_smul,smul_eq_mul,he] at h₁ h₂
    exact (mul_eq_zero.mp (show t*a.1 v = 0 by linarith)).resolve_left hp.ne'
  intro h
  unfold poly
  simp only [mem_ofPred_eq]
  apply (eventually_all_finite S.finite_toSet).mpr
  intro a ha
  rcases (hx a ha).eq_or_lt with he|hl
  · exact Eventually.of_forall fun t => by rw [map_add,map_smul,h a ha he,smul_zero,add_zero,he]
  have hc : Continuous (fun t : ℝ => a.1 (x+t • v)) := by fun_prop
  exact (hc.continuousAt.eventually_lt (continuousAt_const (y := a.2))
    (by simpa using hl)).mono fun _ ht => ht.le

variable [Fintype I]

def pool (S : Finset (Cut d)) (q : I → Cut d) : Set (Cut d) := (S : Set (Cut d)) ∪ range q

lemma pool_finite (S : Finset (Cut d)) (q : I → Cut d) :
    (pool S q).Finite := S.finite_toSet.union (finite_range _)

def pattern (S : Finset (Cut d)) (q : I → Cut d) (x : Fin n → V d) (i : Fin n) :
    Set (pool S q) := {a | a.val.1 (x i) = a.val.2}

def isolated (S : Finset (Cut d)) (q : I → Cut d) (x : Fin n → V d) :=
  ∀ y : Fin n → V d, ∑ i, y i = ∑ i, x i →
    (∀ i, pattern S q x i ⊆ pattern S q y i) → y = x

omit [Fintype I] in
lemma isolated_iff {x : Fin n → V d} (hx : ∀ i, x i ∈ poly S) (q : I → Cut d) :
    isolated S q x ↔ Rigid (poly S) q x := by
  constructor
  · intro h v hv he
    have hh (i) : pattern S q x i ⊆ pattern S q (x+v) i := by
      rintro ⟨a,ha⟩ h'
      change a.1 (x i) = a.2 at h'
      change a.1 (x i + v i) = a.2
      rw [map_add,h']
      have hz : a.1 (v i) = 0 := by
        rcases ha with ha|⟨j,rfl⟩
        · exact (poly_line (hx i)).mp (hv i).1 a ha h'
        · exact (hv i).2 j h'
      rw [hz,add_zero]
    exact add_left_cancel ((h (x+v) (by simp [Finset.sum_add_distrib,he]) hh).trans
      (add_zero x).symm)
  · intro h y he hh
    have hz : y-x = 0 := by
      apply h
      · intro i
        refine ⟨(poly_line (hx i)).mpr ?_,?_⟩
        · intro a ha hax
          have hay : a.1 (y i) = a.2 := hh i (show
            (⟨a,Or.inl ha⟩ : pool S q) ∈ pattern S q x i from hax)
          rw [Pi.sub_apply,map_sub,hay,hax,sub_self]
        · intro j hax
          have hay : (q j).1 (y i) = (q j).2 := hh i (show
            (⟨q j,Or.inr (mem_range_self j)⟩ : pool S q) ∈ pattern S q x i from hax)
          rw [Pi.sub_apply,map_sub,hay,hax,sub_self]
      · simp only [Pi.sub_apply,Finset.sum_sub_distrib,he,sub_self]
    exact sub_eq_zero.mp hz

def candidates (S : Finset (Cut d)) (q : I → Cut d) (n : ℕ) :=
  {x ∈ fixedSum n (poly S) (n • center (poly S)) | isolated S q x}

theorem finite_candidates (S : Finset (Cut d)) (q : I → Cut d) (n : ℕ) :
    (candidates S q n).Finite := by
  let : Finite (pool S q) := pool_finite _ _
  have hi : InjOn (pattern S q) (candidates S q n) := by
    intro x hx y hy he
    exact hy.2 x (hx.1.2.trans hy.1.2.symm) (fun i => (congrFun he i).ge)
  exact Finite.of_injective (fun x : candidates S q n => pattern S q x.val)
    (fun _ _ he => Subtype.ext (hi (Subtype.property _) (Subtype.property _) he))

def PolyTest (S : Finset (Cut d)) (n : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (q : J → Cut d), ∃ x ∈ candidates S q n,
    totalCost q x ≤ (n:ℝ) * ∫ z, score q z ∂uniformOn (poly S)

theorem polytest_iff (hk : IsConvexBody (poly S)) (hn : 0 < n) :
    PolyTest S n ↔ Exact n (poly S) := by
  rw [← width_iff hk hn,← contact_iff hk]
  constructor
  · intro h J _ q
    obtain ⟨x,⟨hx,hi⟩,he⟩ := h J q
    exact ⟨x,hx,(isolated_iff hx.1 q).mp hi,he⟩
  · intro h J _ q
    obtain ⟨x,hx,hi,he⟩ := h J q
    exact ⟨x,⟨hx,(isolated_iff hx.1 q).mpr hi⟩,he⟩

end Wang.Width
