import WidthContact

/-! An exact contact reduction with at most d degrees of freedom
in total across all rows of a minimizing tuple. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {d n : ℕ} {I : Type} {K : Set (V d)}
  {q : I → Cut d} {x : Fin n → V d}

def addSpace (E : Fin n → Submodule ℝ (V d)) : ((i : Fin n) → E i) →ₗ[ℝ] V d where
  toFun v := ∑ i, (v i).val
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

lemma Rigid.rank (h : Rigid K q x) (hv : Convex ℝ K) (hx : ∀ i, x i ∈ K) :
    ∑ i, Module.finrank ℝ (space hv q (x i) (hx i)) ≤ d := by
  let E := fun i => space hv q (x i) (hx i)
  have hi : Function.Injective (addSpace E) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v he
    have hz := h (fun i => (v i).val) (fun i => (v i).property) he
    funext i
    exact Subtype.ext (congrFun hz i)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_pi_fintype,finrank_euclideanSpace_fin] at hh

def pinned (K : Set (V d)) (q : I → Cut d) (x : V d) :=
  ∀ v, tangent K q x v → v = 0

lemma Rigid.pinned (h : Rigid K q x) (hv : Convex ℝ K) (hx : ∀ i, x i ∈ K)
    (hn : d < n) : ∃ i, Width.pinned K q (x i) := by
  by_contra! hn'
  have h₁ (i) : 1 ≤ Module.finrank ℝ (space hv q (x i) (hx i)) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    apply hn' i
    intro v ht
    have hm : v ∈ space hv q (x i) (hx i) := ht
    rw [he] at hm
    exact hm
  have hb := le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)) (h.rank hv hx)
  exact hn.not_ge (by simpa using hb)

lemma pinned_contact {z : V d} (h : pinned K q z) (hz : z ∈ interior K) :
    ∀ v, (∀ j, (q j).1 z = (q j).2 → (q j).1 v = 0) → v = 0 := by
  intro v hv
  refine h v ⟨?_,hv⟩
  have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (by simpa))

variable [Fintype I]

theorem rigid_min (hk : IsConvexBody K) (q : I → Cut d) (n : ℕ) :
    ∃ x ∈ fixedSum n K (n • center K), Rigid K q x ∧
      ∀ y ∈ fixedSum n K (n • center K), totalCost q x ≤ totalCost q y := by
  have hne : (fixedSum n K (n • center K)).Nonempty :=
    ⟨fun _ => center K,fun _ => center_mem hk,by simp⟩
  have hc : Continuous (totalCost (n := n) q) :=
    continuous_finsetSum _ fun i _ => (score_cont _).comp (continuous_apply i)
  obtain ⟨x,hx,hm⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne hc.continuousOn
  exact ⟨x,hx,minimizer_rigid hx hm,fun _ hy => hm hy⟩

def Contacts (n : ℕ) (K : Set (V d)) : Prop :=
  ∀ (J : Type) [Fintype J] (a : J → Cut d), ∃ p ∈ fixedSum n K (n • center K),
    Rigid K a p ∧ totalCost a p ≤ (n:ℝ) * ∫ z, score a z ∂uniformOn K

theorem contact_iff (hk : IsConvexBody K) (n : ℕ) : Contacts n K ↔ Test n K := by
  constructor
  · intro h J _ a
    obtain ⟨x,hx,_,he⟩ := h J a
    exact ⟨x,hx,he⟩
  · intro h J _ a
    obtain ⟨x,hx,hr,hm⟩ := rigid_min hk a n
    obtain ⟨y,hy,he⟩ := h J a
    exact ⟨x,hx,hr,(hm y hy).trans he⟩

theorem contact_reduction : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → Contacts (d+1) K := by
  rw [width_reduction]
  exact ⟨fun h d K hd hk => (contact_iff hk _).mpr (h d K hd hk),
    fun h d K hd hk => (contact_iff hk _).mp (h d K hd hk)⟩

end Wang.Width
