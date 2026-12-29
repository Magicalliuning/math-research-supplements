import StarWeights
import FirstBit
import Mathlib.Data.Int.ModEq

/-! A signed count on the partitions of the core alone. -/
namespace OMA.S_half_connected_spanning_subgraphs.Stars
open SimpleGraph Finset Colors
open scoped Classical
variable {n k q : ℕ}

noncomputable def term (G : SimpleGraph (Fin n)) (S : Fans n k) (p : Partition n) : ℤ :=
  (-1:ℤ)^(blocks p-1) * (blocks p-1).factorial * 2^internal G p * ∏ i, (weight p (S i) : ℤ)

lemma int_sum {ι : Type} {f g : ι → ℤ} {m : ℤ} (s : Finset ι)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

lemma int_prod {ι : Type} {f g : ι → ℤ} {m : ℤ} (s : Finset ι)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

lemma to_sign {t : ℕ} (h : t ≤ q) :
    (q.descFactorial t:ℤ) ≡ (-1:ℤ)^t * t.factorial [ZMOD (q:ℤ)+1] := by
  have hh := Int.natCast_modEq_iff.mpr (falling q t h)
  push_cast at hh
  have he : (q:ℤ) ≡ -1 [ZMOD (q:ℤ)+1] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  exact hh.trans ((he.pow t).mul_right _)

lemma residue_signed (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) (hq : n ≤ q) :
    (connectingCount (attach G S):ℤ) ≡ ∑ p, term G S p [ZMOD (q:ℤ)+1] := by
  have h := Int.natCast_modEq_iff.mpr (reduced r G S q)
  push_cast at h
  apply h.trans
  apply int_sum
  intro p
  have hb : blocks p ≤ n := by
    unfold blocks
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_quotient_le p
  apply Int.ModEq.mul ((to_sign (show blocks p - 1 ≤ q by omega)).mul_right _)
  apply int_prod
  intro i
  exact Int.add_modEq_left

theorem formula (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) :
    (connectingCount (attach G S):ℤ) = ∑ p, term G S p := by
  let z := (∑ p, term G S p) - (connectingCount (attach G S):ℤ)
  let q := n + z.natAbs
  have h : (q:ℤ)+1 ∣ z :=
    (residue_signed r G S (show n ≤ q by unfold q;omega)).dvd
  by_contra hn
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have := Int.natAbs_le_of_dvd_ne_zero h hz
  unfold q at this
  omega

theorem half_iff (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) :
    IsHalfConnected (attach G S) ↔
    2 * (∑ p, term G S p) = 2^G.edgeSet.ncard * ∏ i, (2:ℤ)^(S i).card := by
  rw [← formula r G S,IsHalfConnected,total]
  norm_cast

#print axioms formula
#print axioms half_iff
end OMA.S_half_connected_spanning_subgraphs.Stars
