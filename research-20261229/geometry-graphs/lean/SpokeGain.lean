import DualFan
import StarCounts

/-! Degree information suffices to force a minimum increase when an edge
is added. Apply this one spoke at a time. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F : Edges n} {u v : Fin n} {G : Graph n} {A : Finset (Fin n)}

theorem edge_gain (hne : u ≠ v) (he : s(u,v) ∉ F) :
    (2+rate F u+rate F v)*cnt F ∅ success ≤ cnt (insert s(u,v) F) ∅ success := by
  have hh : cnt F ∅ (sep u v) ≤ cnt F ∅ (pivot success s(u,v)) := by
    unfold cnt
    apply Nat.cast_le.mpr
    apply card_le_card
    intro X hx
    obtain ⟨hf,hs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hf,fun hc => hs.2 ((show (g (∅ ∪ X)).Connected from hc) u v),?_⟩
    exact reach_when_insert (S := {u})
      (cross_iff.mpr ⟨hne,by simp [Ne.symm hne]⟩) hs.1
  have h₁ := (nonedge_ratio hne he).trans hh
  have hmono : Monotone (success (n := n)) := by
    intro X Y hxy hx
    exact Connected.mono (grow hxy) hx
  rw [cnt_split _ he]
  linarith only [h₁,delta hmono F ∅ s(u,v)]

def val (G : Graph n) (u : Fin n) := {v : Fin n | G.Adj u v}.ncard

lemma star_val (G : Graph n) (u : Fin n) :
    (cut G.edgeSet.toFinset {u}).card = val G u := by
  let A := univ.filter (fun v => G.Adj u v)
  have hA : A.card = val G u := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext v; simp [A])
  have hin : Function.Injective (fun v => s(u,v)) := by
    intro a b hab
    rcases Sym2.eq_iff.mp hab with h|h
    · exact h.2
    exact h.2.trans h.1
  have hE : cut G.edgeSet.toFinset {u} = A.image (fun v => s(u,v)) := by
    ext e
    refine Sym2.inductionOn e ?_
    intro i j
    rw [cut,mem_inter,Set.mem_toFinset,mem_edgeSet,cross_iff,mem_image]
    constructor
    · rintro ⟨h,_,hn⟩
      by_cases hi : i=u
      · subst i
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      have hj : j=u := by by_contra h'; exact hn (by simp [hi,h'])
      subst j
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h.symm⟩,Sym2.eq_swap⟩
    rintro ⟨v,hv,he⟩
    have h := (mem_filter.mp hv).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h,h.ne,by simp [h.ne.symm]⟩
    · exact ⟨h.symm,h.ne.symm,by simp [h.ne.symm]⟩
  rw [hE,card_image_of_injective _ hin,hA]

lemma new_val (G : Graph n) (A : Finset (Fin n)) :
    val (addVertex G A) 0 = A.card := by
  have h : {i : Fin (n+1) | (addVertex G A).Adj 0 i} =
      Fin.succ '' (↑A : Set (Fin n)) := by
    ext i
    induction i using Fin.cases <;> simp
  rw [val,h,Set.ncard_image_of_injective _ (Fin.succ_injective n),Set.ncard_coe_finset]

lemma prior_val (G : Graph n) (hu : u ∉ A) :
    val (addVertex G A) u.succ = val G u := by
  have h : {i : Fin (n+1) | (addVertex G A).Adj u.succ i} =
      Fin.succ '' {i : Fin n | G.Adj u i} := by
    ext i
    induction i using Fin.cases <;> simp [hu]
  rw [val,h,Set.ncard_image_of_injective _ (Fin.succ_injective n),val]

lemma spoke_edges (G : Graph n) (A : Finset (Fin n)) (u : Fin n) :
    (addVertex G (insert u A)).edgeSet.toFinset =
      insert s(0,u.succ) (addVertex G A).edgeSet.toFinset := by
  ext e
  refine Sym2.inductionOn e ?_
  intro i j
  rw [Set.mem_toFinset,mem_edgeSet,mem_insert,Set.mem_toFinset,mem_edgeSet,Sym2.eq_iff]
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  exact (Fin.succ_ne_zero u).symm

def price (k : ℕ) : ℝ := ((2:ℝ)^k-1)⁻¹

lemma price_nonneg (k : ℕ) : 0 ≤ price k :=
  inv_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem spoke_gain (G : Graph n) (hu : u ∉ A) :
    (2+price A.card+price (val G u)) * (connectingCount (addVertex G A):ℝ) ≤
    connectingCount (addVertex G (insert u A)) := by
  have he : s(0,u.succ) ∉ (addVertex G A).edgeSet.toFinset := by simp [hu]
  have h := edge_gain (Fin.succ_ne_zero u).symm he
  rwa [← spoke_edges,success_count,success_count,rate,rate,star_val,star_val,
    new_val,prior_val G hu] at h

#print axioms edge_gain
#print axioms spoke_gain
end OMA.S_half_connected_spanning_subgraphs.CutFlower
