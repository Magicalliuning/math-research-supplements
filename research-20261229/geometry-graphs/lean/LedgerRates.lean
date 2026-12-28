import LedgerLocal
import Mathlib.Tactic.IntervalCases

/-! Rates for one or two groups of open edges around a fixed component. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

lemma one_rate {c I B : ℝ} {d : ℕ} (hd : d ≤ 11) (_hc : 0 ≤ c) (hi : 0 ≤ I)
    (hb : 0 ≤ B) (h : (d:ℝ)*c ≤ (2^d-1)*I) (hm : c ≤ (2^d-1)*B) :
    2*(12-d)*c ≤ 15*I + 3960*B := by
  interval_cases d <;> norm_num at h hm ⊢ <;> linarith

lemma half_rate {c I : ℝ} {d : ℕ} (hd : 0 < d) (hc : 0 ≤ c) (hi : 0 ≤ I)
    (h : (d:ℝ)*c ≤ (2^d-1)*I) : 2*(6-d)*c ≤ 15*I := by
  by_cases he : d ≤ 5
  · interval_cases d <;> norm_num at h ⊢ <;> linarith
  have ha : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
  linarith only [hi,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hc]

variable {n : ℕ} {R W : Edges n} {S : Set (Fin n)}

lemma needs_cut (s : Fin n) (hc : 0 < conn R W) (hS : stable W S)
    (hs : S.Nonempty) (ht : Sᶜ.Nonempty) : 0 < (cut R S).card := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  by_contra! hm
  apply hc.not_ge
  apply upper
  intro x hx
  have hx' : stable (W ∪ x) S := by
    apply stable_of_away
    refine Finset.disjoint_union_left.mpr ⟨hS.away,?_⟩
    exact Finset.disjoint_left.mpr fun e he h =>
      hm.not_gt (card_pos.mpr ⟨e,mem_inter.mpr ⟨hx he,h⟩⟩)
  have hn : ¬ components (W ∪ x) ≤ 1 :=
    fun h => hb ((hx'.reach (((one_region s _).mp h) a b)).mp ha)
  simp [level,mark,hn]

lemma half_cut (s : Fin n) (hd : Disjoint W R)
    (hS : stable W S) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    2*(6-(cut R S).card)*conn R W ≤ 15*localI R W S := by
  have hc : 0 ≤ conn R W := (mark_bounds _ _ _).1
  have hi := localI_nonneg s R W S
  rcases hc.eq_or_lt with hc|hc
  · rw [← hc,mul_zero]
    positivity
  exact half_rate (needs_cut s hc hS hs ht) hc.le hi (cut_price s hd hS)

#print axioms one_rate
#print axioms half_cut

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
