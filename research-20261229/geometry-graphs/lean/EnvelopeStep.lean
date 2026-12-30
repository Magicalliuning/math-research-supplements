import CutMinors
import BranchEnvelope

/-! The value of some integer number of r-edge bundles dominates
the objective. A strict comparison is retained on the all-deletion
branch, so the initial simple graph has strict inequality when r ≥ 2. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R : Edges n} {s t v : Fin n} {e : Sym2 (Fin n)} {u : ℝ}

def Dominated (W R : Edges n) (s t : Fin n) (r : ℕ) (u : ℝ) : Prop :=
  ∃ k, cnt R W (sep s t) + u * cnt R W joins ≤
      (2:ℝ)^R.card * line (2^r-1) u k ∧
    (W = ∅ → 2 ≤ r → cnt R W (sep s t) + u * cnt R W joins <
      (2:ℝ)^R.card * line (2^r-1) u k)

lemma strict_dom (h : ∃ k, cnt R W (sep s t) + u * cnt R W joins <
      (2:ℝ)^R.card * line (2^r-1) u k) : Dominated W R s t r u := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.le,fun _ _ => hk⟩

lemma combine (he : e ∈ R)
    (h₀ : Dominated W (R.erase e) s t r u)
    (h₁ : Dominated (insert e W) (R.erase e) s t r u) : Dominated W R s t r u := by
  obtain ⟨a,ha,hsa⟩ := h₀
  obtain ⟨b,hb,_⟩ := h₁
  let f := fun k => (2:ℝ)^(R.erase e).card * line (2^r-1) u k
  obtain ⟨k,hak,hbk⟩ : ∃ k, f a ≤ f k ∧ f b ≤ f k := by
    rcases le_total (f a) (f b) with h|h
    · exact ⟨b,h,le_rfl⟩
    · exact ⟨a,le_rfl,h⟩
  have heq : (2:ℝ)^R.card * line (2^r-1) u k = f k + f k := by
    rw [← card_erase_add_one he,pow_succ]
    unfold f
    ring
  refine ⟨k,?_⟩
  rw [count_erase he,count_erase he joins,heq,mul_add,add_add_add_comm]
  exact ⟨add_le_add (ha.trans hak) (hb.trans hbk),
    fun h hr => add_lt_add_of_lt_of_le ((hsa h hr).trans_le hak) (hb.trans hbk)⟩

lemma line_shift {d C B : ℝ} {j m : ℕ} (hd : 0 < d) (he : d+1 = (2:ℝ)^r)
    (h : B + (u+1/d)*C ≤ (2:ℝ)^m * line d (u+1/d) j) :
    C + d*B + u*(d*C) ≤ (2:ℝ)^(m+r) * line d u (j+1) := by
  calc
    _ = d*(B+(u+1/d)*C) := by field_simp; ring
    _ ≤ d*((2:ℝ)^m * line d (u+1/d) j) := mul_le_mul_of_nonneg_left h hd.le
    _ = _ := by
      unfold line
      rw [pow_add,← he,pow_succ]
      push_cast
      have h₁ : 0 < d+1 := by positivity
      field_simp
      ring

lemma prepend (hf : tight W R s t r (side s (g W))) (hr : 0 < r)
    (h : Bundle W (cut R (side s (g W))) s v)
    (h' : Dominated (W ∪ cut R (side s (g W))) (R \ cut R (side s (g W)))
        s t r (u+1/(2^r-1))) : Dominated W R s t r u := by
  let D := cut R (side s (g W))
  have hd : D ⊆ R := inter_subset_left
  have hm : R.card = (R \ D).card+r := by
    rw [card_sdiff_of_subset hd,show r = D.card from hf.2.symm]
    exact (Nat.sub_add_cancel (card_le_card hd)).symm
  obtain ⟨k,hk,_⟩ := h'
  obtain ⟨hc,hb⟩ := bundle_counts h (t := t) hf.1.dst
  have hp : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hr.ne')
  refine ⟨k+1,?_,?_⟩
  · rw [hc,hb,hf.2,hm]
    exact line_shift hp (sub_add_cancel _ _) hk
  intro hw hr'
  subst W
  have h₀ := simple_bundle h
  rw [hf.2] at h₀
  omega

#print axioms combine
#print axioms prepend
end OMA.S_half_connected_spanning_subgraphs.CutFlower
