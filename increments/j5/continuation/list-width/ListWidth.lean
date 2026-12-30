import Rank
import ListDual

/-! Locality in the gap index for arbitrary real bills, via endpoint
descent along the kernel-preserving directions of the Li–Wang argument.
No realization of the bill by a quantum operator is required. -/
noncomputable section
open Matrix Set
namespace Qutrit.CommonList

def activeGaps (x : Spec) : Finset (Fin 8) :=
  Finset.univ.filter fun i => gap x i ≠ 0

def smallMask (T : Finset (Fin 8)) : Prop :=
  T.card ≤ 3 ∨ (5 ∈ T ∧ T.card ≤ 5)

def surplus (b : Fees) (x : Spec) : ℝ := bill b x - x 8

theorem linear_surplus (b : Fees) (x v : Spec) (t : ℝ) :
    surplus b (move x v t) = surplus b x + t * surplus b v := by
  have he (i : Fin 8) : gap (move x v t) i * b i =
      gap x i * b i + t * (gap v i * b i) := by rw [gap_move]; ring
  have h : bill b (move x v t) = bill b x + t*bill b v := by
    change (∑ i, gap (move x v t) i * b i) = _
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
    rfl
  rw [surplus,h,surplus,surplus]
  simp only [move,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem descend_bill {S : Mask} {b : Fees} {x : Spec} (hx : Feasible x)
    (hs : usesGaps S x) (hb : 0 < surplus b x) :
    ∃ y, Feasible y ∧ Rigid y ∧ usesGaps S y ∧ 0 < surplus b y := by
  suffices aux : ∀ n : ℕ, ∀ z, Feasible z → usesGaps S z → 0 < surplus b z →
      Module.finrank ℝ (directions z) ≤ n →
      ∃ y, Feasible y ∧ Rigid y ∧ usesGaps S y ∧ 0 < surplus b y from
    aux _ x hx hs hb le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hg hf hn
    by_cases hr : Rigid z
    · exact ⟨z,hz,hr,hg,hf⟩
    unfold Rigid at hr
    push Not at hr
    obtain ⟨v,hv,hne⟩ := hr
    have hu : ∃ u ∈ directions z, u ≠ 0 ∧ 0 ≤ surplus b u := by
      rcases le_total 0 (surplus b v) with hl|hl
      · exact ⟨v,hv,hne,hl⟩
      refine ⟨-v,(directions z).neg_mem hv,neg_ne_zero.mpr hne,?_⟩
      have he : surplus b (-v) = -surplus b v := by
        have hm := linear_surplus b 0 v (-1)
        simpa [move,surplus,bill] using hm
      rw [he]; exact neg_nonneg.mpr hl
    obtain ⟨u,hu,hne',hpos⟩ := hu
    obtain ⟨t,ht,hmove,hlt⟩ := endpoint hz hu hne'
    refine ih _ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hn)
      _ hmove ?_ ?_ le_rfl
    · intro i hi
      have h0 : gap z i = 0 := hg i hi
      change gap (move z u t) i = 0
      rw [gap_move,h0,hu.2.2.1 i h0,mul_zero,add_zero]
    · rw [linear_surplus]
      exact add_pos_of_pos_of_nonneg hf (mul_nonneg ht hpos)

theorem count_gaps (x : Spec) : ties x + (activeGaps x).card = 8 := by
  unfold ties Ties activeGaps
  rw [Fintype.card_subtype]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => gap x i = 0)
    |>.trans (Fintype.card_fin 8)

theorem sparse_of_rigid {x : Spec} (hx : Feasible x) (hr : Rigid x) :
    smallMask (activeGaps x) := by
  rcases (hx.1 (by decide : (0 : Fin 9) ≤ 7)).eq_or_lt with he|hs
  · have hu : activeGaps x ⊆ {7} := by
      intro i hi
      by_contra hn
      have hi7 : i ≠ 7 := by simpa only [Finset.mem_singleton] using hn
      have h0 : x i.castSucc ≤ x 0 := hx.1 (Fin.zero_le _)
      have hstep : ∀ j : Fin 8, j ≠ 7 → j.succ ≤ (7 : Fin 9) := by decide
      have h7 : x 7 ≤ x i.succ := hx.1 (hstep i hi7)
      have hg := (Finset.mem_filter.mp hi).2
      exact hg (sub_eq_zero.mpr (le_antisymm (h0.trans (he.symm.trans_le h7))
        (hx.1 (Fin.castSucc_le_succ i))))
    left
    exact (Finset.card_le_card hu).trans (by simp)
  have h := count_gaps x
  rcases rank_budget hx hs hr with ht|⟨ht,hg,_⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_ne_zero.mpr hg⟩,by omega⟩

theorem sparse_failure {S : Mask} {b : Fees} (h : ¬ ValidOn S b) :
    ∃ T : Finset (Fin 8), (↑T : Mask) ⊆ S ∧ smallMask T ∧ ¬ ValidOn (↑T) b := by
  unfold ValidOn at h
  push Not at h
  obtain ⟨x,hx,hS,hb⟩ := h
  obtain ⟨y,hy,hr,hm,hf⟩ := descend_bill hx hS (show 0 < surplus b x from sub_pos.mpr hb)
  refine ⟨activeGaps y,?_,sparse_of_rigid hy hr,?_⟩
  · intro i hi
    exact Classical.byContradiction fun hn => (Finset.mem_filter.mp hi).2 (hm i hn)
  · intro ho
    have hh : usesGaps (↑(activeGaps y)) y := by
      intro i hi
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact (sub_pos.mp hf).not_ge (ho y hy hh)

theorem sparse_iff (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∀ T : Finset (Fin 8), (↑T : Mask) ⊆ S → smallMask T → ValidOn (↑T) b := by
  constructor
  · exact fun h _ ht _ x hx hg => h x hx (fun i hi => hg i (fun h' => hi (ht h')))
  · intro h
    by_contra hn
    obtain ⟨T,hs,ht,hb⟩ := sparse_failure hn
    exact hb (h T hs ht)

theorem width_five (b : Fees) :
    Valid b ↔ ∀ T : Finset (Fin 8), T.card ≤ 5 → ValidOn (↑T) b := by
  constructor
  · exact fun h _ _ x hx _ => h x hx
  · intro h
    apply (valid_univ b).mp
    apply (sparse_iff _ _).mpr
    intro T _ ht
    exact h T (ht.elim (fun h' => by omega) And.right)

theorem width_three {S : Mask} (hs : (5 : Fin 8) ∉ S) (b : Fees) :
    ValidOn S b ↔ ∀ T : Finset (Fin 8), (↑T : Mask) ⊆ S → T.card ≤ 3 → ValidOn (↑T) b := by
  rw [sparse_iff]
  exact ⟨fun h T ht hn => h T ht (Or.inl hn),
    fun h T ht hn => h T ht (hn.resolve_right (fun he => hs (ht he.1)))⟩

#print axioms descend_bill
#print axioms sparse_of_rigid
#print axioms sparse_failure
#print axioms sparse_iff
#print axioms width_five
#print axioms width_three
end Qutrit.CommonList
