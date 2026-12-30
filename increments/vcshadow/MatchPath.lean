import MatchChoice

/-!
# An alternating obstruction in each oversized matching

Moving to a negative representative obliges every lower tail in
that negative member to move too. Reachability propagates these
requirements. The obstruction persists after any deletions that
still leave more pairs than the point budget.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F R D : Finset (Finset α)}
    {x : α} {k d : ℕ} {U V : Finset α} {f : Finset α → Finset α}

def jump (R : Finset (Finset α)) (f : Finset α → Finset α) (A B : Finset α) : Prop :=
  A ∈ R ∧ B ∈ R ∧ B ⊆ f A

def Conflict (d : ℕ) (F : Finset (Finset α)) (x : α) (R : Finset (Finset α))
    (f : Finset α → Finset α) : Prop :=
  ∃ A ∈ R, ∃ B ∈ R, ¬ Realized d (F.nonMemberSubfamily x) A ∧
    Relation.ReflTransGen (jump R f) A B ∧ ¬ Realized d (F.memberSubfamily x) (f B)

theorem avoids_iff : ¬ Conflict d F x R f ↔
    ∃ D ⊆ R, ClosedSelection R D f ∧
      (∀ U ∈ R \ D, Realized d (F.nonMemberSubfamily x) U) ∧
      (∀ U ∈ D, Realized d (F.memberSubfamily x) (f U)) := by
  classical
  constructor
  · intro hh
    let bad := fun A => ¬ Realized d (F.nonMemberSubfamily x) A
    let D := R.filter fun B => ∃ A ∈ R, bad A ∧ Relation.ReflTransGen (jump R f) A B
    refine ⟨D,filter_subset _ _,?_,?_,?_⟩
    · intro U hu V hv hsub
      obtain ⟨hu',A,ha,hb,hp⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hv,A,ha,hb,hp.tail ⟨hu',hv,hsub⟩⟩
    · intro U hu
      by_contra hbad
      obtain ⟨hu',hn⟩ := mem_sdiff.mp hu
      exact hn (mem_filter.mpr ⟨hu',U,hu',hbad,.refl⟩)
    intro V hv
    obtain ⟨hv',A,ha,hb,hp⟩ := mem_filter.mp hv
    exact by_contradiction fun hne => hh ⟨A,ha,V,hv',hb,hp,hne⟩
  rintro ⟨G,_,hc,hp,hn⟩ ⟨A,ha,B,_,hb,hpath,hno⟩
  have hA : A ∈ G := by_contradiction fun h => hb (hp A (mem_sdiff.mpr ⟨ha,h⟩))
  apply hno
  apply hn
  clear hno
  induction hpath with
  | refl => exact hA
  | tail _ he ih => exact hc _ (ih he.1) _ he.2.1 he.2.2

theorem Matching.forced_path (h : Matching F x R f) (ha : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (hs : SolvesAt α k) (hm : budget (k+1) F x < R.card) :
    Conflict (k+1) F x R f := by
  by_contra hn
  obtain ⟨S,hS,hc,hp,hq⟩ := avoids_iff.mp hn
  exact hm.not_ge (h.bound ha hv hl hs hS hc hp hq)

theorem Matching.robust (h : Matching F x R f) (ha : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (hs : SolvesAt α k) (he : D ⊆ R)
    (hm : budget (k+1) F x + D.card < R.card) :
    Conflict (k+1) F x (R \ D) f := by
  have hh : Matching F x (R \ D) f := ⟨sdiff_subset.trans h.tails,
    fun _ hu _ hV => h.distinct (mem_sdiff.mp hu).1 (mem_sdiff.mp hV).1,
    fun _ hu => h.target _ (mem_sdiff.mp hu).1⟩
  exact hh.forced_path ha hv hl hs (by rw [card_sdiff_of_subset he];omega)

theorem Least.path [Fintype α] (h : Least (k+1) F) (hx : x ∈ usedPoints F) :
    ∃ R f, Matching F x R f ∧ budget (k+1) F x < R.card ∧
      Conflict (k+1) F x R f := by
  obtain ⟨S,hs,hc,g,hi,hg⟩ := partial_matching _ _ _ (h.demand hx)
  have hm : Matching F x S g := ⟨hs,hi,hg⟩
  have hk := h.toResidualFamily.dimension
  exact ⟨S,g,hm,hc,hm.forced_path h.ac h.vc h.large (h.below k (by omega) (by omega)) hc⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.avoids_iff
#print axioms VCShadow.Descent.Least.path
