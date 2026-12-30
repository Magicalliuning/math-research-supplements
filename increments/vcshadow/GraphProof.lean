import GraphRead

/-! Five-vertex graph bounds extracted from the two closed equalities. -/
namespace VCShadow.FiveGraph
open Finset Column
variable {i : ℕ} {A B S : Edge} {E : Finset Edge} {f : V → ℕ}

theorem negative (hi : i < 2^20) (x : ℕ) :
    (Column.neg 20 x).testBit i = true ↔ ¬ x.testBit i = true := by
  rw [Column.neg_test hi]
  cases x.testBit i <;> decide

theorem forest_value (h : Reads i E A B) (he : E ⊆ univ.powersetCard 2)
    (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) :
    (if (forestTest f).testBit i then 1 else 0) = rebate E S := by
  have hiff : (forestTest f).testBit i = true ↔
      (within E S).card < S.card ∧ (triplesIn E S).card = 0 := by
    rw [forestTest,Nat.testBit_and,Bool.and_eq_true,below_plus h.bound,negative h.bound,
      induced_count h he hf,vertex_count hf,inside_test h hf,not_nonempty_iff_eq_empty,card_eq_zero]
  simp only [rebate,hiff]

theorem joint_test (h : Reads i E A B) (he : E ⊆ univ.powersetCard 2)
    (hf : ∀ v, (f v).testBit i = true ↔ v ∈ S) :
    (jointSide f).testBit i = true ↔
      3 ≤ S.card ∧ S.card+2 ≤ (within E S).card + (A ∩ B).card := by
  rw [jointSide,Nat.testBit_and,Bool.and_eq_true,threshold_test h.bound,below_test h.bound,
    count_cons,count_cons,ones_test,if_pos (decide_eq_true h.bound),
    count_append,induced_count h he hf,overlap_count h,vertex_count hf]
  omega

def Admissible {α : Type*} [DecidableEq α] (W A B : Finset α) (E : Finset (Finset α)) : Prop :=
  E ⊆ W.powersetCard 2 ∧ 5 ≤ E.card ∧ A ⊆ W ∧ B ⊆ W ∧
    ∀ x ∈ W, 1 ≤ degree E x ∧ degree E x + (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) ≤ 4

theorem fits (h : Reads i E A B) (ha : Admissible univ A B E) :
    admissible.testBit i = true := by
  rw [admissible,Nat.testBit_and,Bool.and_eq_true,threshold_test h.bound,
    edge_count h ha.1,allCols_test h.bound]
  refine ⟨ha.2.1,?_⟩
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  have hd := ha.2.2.2.2 v (mem_univ _)
  rw [degreeTest,Nat.testBit_and,Bool.and_eq_true,negative h.bound,
    threshold_test h.bound,threshold_test h.bound,count_cons,count_cons,degree_count h ha.1]
  simp only [h.left,h.right]
  omega

theorem free_bound (ha : Admissible univ A B E) (hv : 4 ≤ A.card)
    (hh : A.card+1 ≤ (within E A).card) :
    E.card ≤ 7 ∧ (triplesIn E univ).card ≤ 2 ∧ B.card ≤ 3 := by
  obtain ⟨i,h⟩ := exists_reads E A B
  have hl : count i va = A.card := vertex_count h.left
  have hr : count i vb = B.card := vertex_count h.right
  have hs : freeSide.testBit i = true := by
    rw [freeSide,Nat.testBit_and,Bool.and_eq_true,threshold_test h.bound,below_plus h.bound,
      hl,induced_count h ha.1 h.left]
    exact ⟨hv,hh⟩
  have hn := congrArg (fun m : ℕ => m.testBit i) free_check
  change (admissible &&& freeSide &&& Column.neg 20 freeConclusion).testBit i = _ at hn
  rw [Nat.testBit_and,Nat.testBit_and,fits h ha,hs,Column.neg_test h.bound] at hn
  have hc : freeConclusion.testBit i = true := by simpa using hn
  simp only [freeConclusion,Nat.testBit_and,Bool.and_eq_true,negative h.bound,
    threshold_test h.bound,edge_count h ha.1,triangle_count h,hr] at hc
  omega

theorem joint_bound (ha : Admissible univ A B E) (hv : 3 ≤ A.card) (hw : 3 ≤ B.card)
    (hl : A.card+2 ≤ (within E A).card + (A ∩ B).card)
    (hr : B.card+2 ≤ (within E B).card + (A ∩ B).card) :
    E.card ≤ 6 ∧ (within E A).card ≤ A.card ∧ (within E B).card ≤ B.card ∧
    (triplesIn E univ).card ≤ rebate E A + rebate E B := by
  obtain ⟨i,h⟩ := exists_reads E A B
  have ha' := (joint_test h ha.1 h.left).mpr ⟨hv,hl⟩
  have hb' := (joint_test h ha.1 h.right).mpr ⟨hw,hr⟩
  have hn := congrArg (fun m : ℕ => m.testBit i) joint_check
  change (admissible &&& jointSide a &&& jointSide b &&& Column.neg 20 jointConclusion).testBit i = _ at hn
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,fits h ha,ha',hb',Column.neg_test h.bound] at hn
  have hc : jointConclusion.testBit i = true := by simpa using hn
  have hA : count i va = A.card := vertex_count h.left
  have hB : count i vb = B.card := vertex_count h.right
  have h0 : count i [] = 0 := rfl
  simp only [jointConclusion,Nat.testBit_and,Bool.and_eq_true,negative h.bound,
    threshold_test h.bound,edge_count h ha.1,below_test h.bound,hA,hB,triangle_count h,
    count_cons,h0,forest_value h ha.1 h.left,forest_value h ha.1 h.right,
    induced_count h ha.1 h.left,induced_count h ha.1 h.right] at hc
  omega

end VCShadow.FiveGraph
#print axioms VCShadow.FiveGraph.free_bound
#print axioms VCShadow.FiveGraph.joint_bound
