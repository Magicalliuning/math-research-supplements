import Shape
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
namespace Pyramid
open Finset
abbrev Vtx := ℝ × ℝ × ℝ
def upPoint (X Y : ℕ → ℝ) (i : ℕ) : Vtx := (X i,Y i,0)
def downPoint (X Y : ℕ → ℝ) (i : ℕ) : Vtx := (X i,-Y i,0)

noncomputable def vertices (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) : Finset Vtx :=
  insert (a,0,h) (((range (k+1)).image (upPoint X Y)) ∪
    ((range (k+1)).image (downPoint X Y)))

def equilibrium (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) (p : Vtx) : Prop :=
  (p=(a,0,h) ∧ topCorner k X a h) ∨
  (∃ i, i ≤ k ∧ corner k X Y a h i ∧ (p=upPoint X Y i ∨ p=downPoint X Y i))

namespace Graph
variable {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h)
include g

theorem strictX (i j : ℕ) (hi : i < j) (hj : j ≤ k) : X i < X j :=
  (g.inc i (by omega)).trans_le (g.monoX (i+1) j hi hj)

theorem injX (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (he : X i = X j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((g.strictX _ _ h hj).ne he).elim
  · exact h
  · exact ((g.strictX _ _ h hi).ne he.symm).elim

theorem uniqueness :
    (∃! p, equilibrium k X Y a h p) ↔ atMostOne k X Y a h := by
  constructor
  · rintro ⟨p,_,hu⟩ i hi hc
    have hp := hu (upPoint X Y i) (.inr ⟨i,hi,hc,.inl rfl⟩)
    have hn := hu (downPoint X Y i) (.inr ⟨i,hi,hc,.inr rfl⟩)
    refine ⟨?_,?_,?_⟩
    · have hx := congrArg (fun q : Vtx => q.2.1) (hp.trans hn.symm)
      change Y i = -Y i at hx
      linarith
    · intro j hj hc'
      have hq := hu (upPoint X Y j) (.inr ⟨j,hj,hc',.inl rfl⟩)
      exact g.injX _ _ hj hi (congrArg Prod.fst (hq.trans hp.symm))
    · intro ht
      have he := hu (a,0,h) (.inl ⟨rfl,ht⟩)
      have hz := congrArg (fun q : Vtx => q.2.2) (he.trans hp.symm)
      exact g.height.ne' hz
  · intro h
    obtain ⟨_,hy,hc,ht⟩ := g.root_shape h
    refine ⟨upPoint X Y 0,.inr ⟨0,by omega,hc,.inl rfl⟩,?_⟩
    rintro p (⟨_,hp⟩|⟨j,hj,hj',he⟩)
    · exact (ht hp).elim
    · have h0 := (h 0 (by omega) hc).2.1 _ hj hj'
      subst j
      simpa only [upPoint,downPoint,hy,neg_zero,or_self] using he

theorem vertex_card (hm : atMostOne k X Y a h) :
    (vertices k X Y a h).card = 2*k+2 := by
  have rim := (g.to_mirror hm).toRim
  let U := (range (k+1)).image (upPoint X Y)
  let L := (range (k+1)).image (downPoint X Y)
  have hu : U.card = k+1 := by
    unfold U
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact g.injX _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) (congrArg Prod.fst he)
  have hl : L.card = k+1 := by
    unfold L
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact g.injX _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) (congrArg Prod.fst he)
  have hi : U ∩ L = {upPoint X Y 0} := by
    ext p
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨i,hi,hp⟩ := mem_image.mp h1
      obtain ⟨j,hj,hq⟩ := mem_image.mp h2
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have he := hp.trans hq.symm
      have he' := g.injX i j hi' hj' (congrArg Prod.fst he)
      subst j
      have hy := congrArg (fun q : Vtx => q.2.1) he
      change Y i = -Y i at hy
      have hz : i=0 := by
        by_contra hn
        linarith [rim.positive i (by omega) hi']
      subst i
      exact hp.symm
    · rintro rfl
      exact ⟨mem_image.mpr ⟨0,by simp,rfl⟩,mem_image.mpr
        ⟨0,by simp,by simp [upPoint,downPoint,rim.root.2]⟩⟩
  have ht : (a,0,h) ∉ U ∪ L := by
    intro he
    rcases mem_union.mp he with hu|hl
    · obtain ⟨i,_,hi⟩ := mem_image.mp hu
      exact g.height.ne (congrArg (fun q : Vtx => q.2.2) hi)
    · obtain ⟨i,_,hi⟩ := mem_image.mp hl
      exact g.height.ne (congrArg (fun q : Vtx => q.2.2) hi)
  have he := card_union_add_card_inter U L
  rw [hi,card_singleton,hu,hl] at he
  unfold vertices
  rw [card_insert_of_notMem ht]
  change (U ∪ L).card + 1 = 2*k+2
  omega
end Graph
#print axioms Graph.strictX
#print axioms Graph.injX
#print axioms Graph.uniqueness
#print axioms Graph.vertex_card
end Pyramid
