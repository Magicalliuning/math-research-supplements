import ClassAverages
import Mathlib.Tactic.Tauto

/-!
# Two-sided class regularity implies density domination on each edge

For any two incident classes, count edges twice, both in the whole
block and out of the chosen part of the left class. No assumption
that a nonempty block is complete is needed.
-/
namespace VCShadow.Hall
open Finset
variable {α β ι κ : Type*} [DecidableEq β] [DecidableEq ι] [DecidableEq κ]
    {L S : Finset α} {R T : Finset β} {c : α → ι} {e : β → κ}
    {N : α → Finset β} {a : α} {b : β} {m : ℕ}

def leftDeg (R : Finset β) (N : α → Finset β) (a : α) :=
  (R.filter fun b => b ∈ N a).card

def rightDeg (L : Finset α) (N : α → Finset β) (b : β) :=
  (L.filter fun a => b ∈ N a).card

structure Equitable (L : Finset α) (R : Finset β) (N : α → Finset β)
    (c : α → ι) (e : β → κ) : Prop where
  inside : ∀ a ∈ L, N a ⊆ R
  left : ∀ a ∈ L, ∀ u ∈ L, c a = c u → ∀ j,
    leftDeg (part R e j) N a = leftDeg (part R e j) N u
  right : ∀ b ∈ R, ∀ v ∈ R, e b = e v → ∀ i,
    rightDeg (part L c i) N b = rightDeg (part L c i) N v

theorem edge_sum (L : Finset α) (R : Finset β) (N : α → Finset β) :
    (∑ a ∈ L, leftDeg R N a) = ∑ b ∈ R, rightDeg L N b := by
  have h1 (a : α) : leftDeg R N a = ∑ b ∈ R, if b ∈ N a then 1 else 0 := by
    rw [← sum_filter]
    simp [leftDeg]
  have h2 (b : β) : rightDeg L N b = ∑ a ∈ L, if b ∈ N a then 1 else 0 := by
    rw [← sum_filter]
    simp [rightDeg]
  simp_rw [h1,h2]
  exact sum_comm

theorem Equitable.balance (h : Equitable L R N c e) (ha : a ∈ L) (hb : b ∈ R) :
    (part L c (c a)).card * leftDeg (part R e (e b)) N a =
      (part R e (e b)).card * rightDeg (part L c (c a)) N b := by
  have hh := edge_sum (part L c (c a)) (part R e (e b)) N
  have hl (u : α) (hu : u ∈ part L c (c a)) :
      leftDeg (part R e (e b)) N u = leftDeg (part R e (e b)) N a :=
    h.left u (mem_part.mp hu).1 a ha (mem_part.mp hu).2 _
  have hr (v : β) (hv : v ∈ part R e (e b)) :
      rightDeg (part L c (c a)) N v = rightDeg (part L c (c a)) N b :=
    h.right v (mem_part.mp hv).1 b hb (mem_part.mp hv).2 _
  rwa [sum_congr rfl hl,sum_congr rfl hr,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh

theorem Equitable.partial (h : Equitable L R N c e) (ha : a ∈ L) (hb : b ∈ R)
    (hs : S ⊆ L) (ht : S.biUnion N ⊆ T) (hr : T ⊆ R) :
    (part S c (c a)).card * leftDeg (part R e (e b)) N a ≤
      (part T e (e b)).card * rightDeg (part L c (c a)) N b := by
  have hl (u : α) (hu : u ∈ part S c (c a)) :
      leftDeg (part T e (e b)) N u = leftDeg (part R e (e b)) N a := by
    obtain ⟨huS,hc⟩ := mem_part.mp hu
    rw [← h.left u (hs huS) a ha hc]
    unfold leftDeg
    congr 1
    ext v
    simp only [mem_filter,mem_part]
    have h1 : v ∈ T → v ∈ R := fun hv => hr hv
    have h2 : v ∈ N u → v ∈ T := fun hv => ht (mem_biUnion.mpr ⟨u,huS,hv⟩)
    tauto
  have hh (v : β) (hv : v ∈ part T e (e b)) :
      rightDeg (part S c (c a)) N v ≤ rightDeg (part L c (c a)) N b := by
    obtain ⟨hvT,he⟩ := mem_part.mp hv
    rw [← h.right v (hr hvT) b hb he]
    exact card_le_card (filter_subset_filter _ (part_mono hs c _))
  have he := (edge_sum (part S c (c a)) (part T e (e b)) N).trans_le (sum_le_sum hh)
  rwa [sum_congr rfl hl,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he

theorem Equitable.increasing (h : Equitable L R N c e) (hm : L.card ≤ m) (hm' : R.card ≤ m)
    (hs : S ⊆ L) (ha : a ∈ L) (he : b ∈ N a) :
    weight m L S c (c a) ≤ weight m R (S.biUnion N) e (e b) := by
  have hb := h.inside a ha he
  have hr : S.biUnion N ⊆ R := biUnion_subset.mpr fun u hu => h.inside _ (hs hu)
  have hp : 0 < (part L c (c a)).card * leftDeg (part R e (e b)) N a := by
    refine Nat.mul_pos (card_pos.mpr ⟨a,mem_part.mpr ⟨ha,rfl⟩⟩) ?_
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_part.mpr ⟨hb,rfl⟩,he⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = m.factorial * ((part S c (c a)).card * leftDeg (part R e (e b)) N a) := by
      rw [← mul_assoc,weight_mul hm hs,mul_assoc]
    _ ≤ m.factorial * ((part (S.biUnion N) e (e b)).card *
        rightDeg (part L c (c a)) N b) :=
      Nat.mul_le_mul_left _ (h.partial ha hb hs Subset.rfl hr)
    _ = _ := by rw [h.balance ha hb,← mul_assoc,← mul_assoc,weight_mul hm' hr]

end VCShadow.Hall
#print axioms VCShadow.Hall.Equitable.increasing
