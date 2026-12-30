import AvoidBranch
import StateEdit

/-! Counts for a genuine branch after deletion and contraction. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R : Edges n} {s t i j v w : Fin n}

def joins (X : Edges n) := (g X).Connected
def sep (s t : Fin n) (X : Edges n) := touches (g X) s t ∧ ¬(g X).Reachable s t
def survives (W : Edges n) (s t v : Fin n) (X : Edges n) :=
  joins X ∧ bypass (side v (g W)) s t X

lemma edit_block (R : Edges n) (t : Fin n) (hs : s ∉ side v (g W)) :
    cnt R W (survives W s t v) ≤
      2^(cut R (side v (g W))).card * cnt R W (together s t) := by
  apply edits
  intro x hx h
  obtain ⟨Y,hY,hy,ht⟩ := isolate h.1 subset_union_left hs h.2
  have hwy : W ⊆ Y := (keep (side_ok W v) subset_union_left).trans hy
  have heq : W ∪ (x ∩ Y) = Y := by
    ext e
    exact ⟨fun h => (mem_union.mp h).elim (@hwy _) (fun h => (mem_inter.mp h).2),
      fun h => mem_union.mpr ((mem_union.mp (hY h)).imp id
        (fun h' => mem_inter.mpr ⟨h',h⟩))⟩
  refine ⟨x ∩ Y,inter_subset_left.trans hx,heq.symm ▸ ht,?_⟩
  ext e
  rw [mem_sdiff,mem_sdiff,mem_inter]
  constructor
  · rintro ⟨hm,hn⟩
    have hn' : e ∉ allcross (side v (g W)) :=
      fun h => hn (mem_inter.mpr ⟨hx hm,h⟩)
    exact ⟨⟨hm,hy (mem_sdiff.mpr ⟨mem_union_right W hm,hn'⟩)⟩,hn⟩
  exact fun h => ⟨h.1.1,h.2⟩

lemma few_survive (hw : width W R s t r) (he : essential W R s t r)
    (hr : 0 < r) (hn : ¬(g W).Reachable s t) (hs : s ∉ side v (g W)) :
    4*cnt R W (survives W s t v) ≤ ((2:ℝ)^r)^2 * cnt R W (together s t) := by
  have hpos := cnt_nonneg R W (together s t)
  by_cases h : ∃ x ⊆ R, survives W s t v (W ∪ x)
  · obtain ⟨x,hx,hh⟩ := h
    have hk := small_block hw he hr hn hs (union_subset_union (Subset.refl _) hx) hh.2
    have hk' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
    rw [pow_add,pow_mul 2 2 r,show ((2:ℝ)^2)^r = (2^r)^2 by rw [← pow_mul,← pow_mul,mul_comm]]
      at hk'
    linarith only [edit_block R t hs,mul_le_mul_of_nonneg_right hk' hpos]
  push Not at h
  rw [cnt_zero h,mul_zero]
  positivity

structure Fork (W R : Edges n) (s : Fin n) (i v j w : Fin n) : Prop where
  hi : i ∈ side s (g W)
  hj : j ∈ side s (g W)
  he : (g R).Adj i v
  hf : (g R).Adj j w
  hv : s ∉ side v (g W)
  hw : s ∉ side w (g W)
  ne : w ∉ side v (g W)

lemma open_arms (hf : Fork W R s i v j w) (t : Fin n) :
    cnt R W joins ≤ 4*(cnt R W (survives W s t v) + cnt R W (survives W s t w)) := by
  let D : Edges n := {s(i,v),s(j,w)}
  let A := fun X => joins X ∧ D ⊆ X
  have hd : D ⊆ R := insert_subset (adj_iff.mp hf.he).1
    (singleton_subset_iff.mpr (adj_iff.mp hf.hf).1)
  have h₁ : cnt R W joins ≤ 2^D.card * cnt R W A := by
    apply edits
    intro x hx hc
    have hl : W ∪ x ⊆ W ∪ (x ∪ D) := union_subset_union (Subset.refl _) subset_union_left
    refine ⟨x ∪ D,union_subset hx hd,⟨Connected.mono (grow hl) hc,?_⟩,?_⟩
    · exact subset_union_right.trans subset_union_right
    ext a
    simp only [mem_sdiff,mem_union]
    tauto
  have h₂ : cnt R W A ≤ cnt R W (survives W s t v) + cnt R W (survives W s t w) := by
    apply subadd
    intro x _ h
    have h₃ : (g (W ∪ x)).Adj i v := adj_iff.mpr ⟨h.2 (mem_insert_self _ _),hf.he.ne⟩
    have h₄ : (g (W ∪ x)).Adj j w := adj_iff.mpr ⟨h.2 (by simp [D]),hf.hf.ne⟩
    exact (two_arms h.1 subset_union_left hf.hi hf.hj h₃ h₄ hf.hv hf.hw hf.ne t).imp
      (fun h' => ⟨h.1,h'⟩) (fun h' => ⟨h.1,h'⟩)
  have h₃ : D.card ≤ 2 := by
    unfold D
    exact (card_insert_le _ _).trans (by simp)
  have h₄ : (2:ℝ)^D.card ≤ 4 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₃).trans (by norm_num)
  exact h₁.trans (mul_le_mul h₄ h₂ (cnt_nonneg _ _ _) (by norm_num))

theorem branch_count (hw : width W R s t r) (he : essential W R s t r)
    (hr : 0 < r) (hn : ¬(g W).Reachable s t) (hf : Fork W R s i v j w) :
    cnt R W joins ≤ 2*((2:ℝ)^r)^2*cnt R W (together s t) := by
  linarith only [open_arms hf t,few_survive hw he hr hn hf.hv,few_survive hw he hr hn hf.hw]

#print axioms branch_count
end OMA.S_half_connected_spanning_subgraphs.CutFlower
