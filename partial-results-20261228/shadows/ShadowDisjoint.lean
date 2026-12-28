import ShadowLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Disjointness on a uniform layer

A sum of squares identity for the disjointness operator. Only finite
double counting and the binomial recurrence are used.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {Q X Y : Finset α} {r z d : ℕ}

def avoid (f : Q.powersetCard r → ℚ) (X : Q.powersetCard r) : ℚ :=
  ∑ Y : Q.powersetCard r, if Disjoint X.val Y.val then f Y else 0

def sqSum {ι : Type*} [Fintype ι] (f : ι → ℚ) : ℚ :=
  ∑ i, f i * f i

theorem choose_by_subsets (z : ℕ) (h : X.card ≤ r) :
    ∑ S ∈ X.powerset, z.choose (r - S.card) = (z + X.card).choose r := by
  induction X using Finset.induction_on generalizing r with
  | empty => simp
  | @insert i X hi ih =>
    rw [card_insert_of_notMem hi] at h
    have hd : Disjoint X.powerset (X.powerset.image (insert i)) := by
      refine disjoint_left.mpr ?_
      intro A ha hb
      obtain ⟨B,_,rfl⟩ := mem_image.mp hb
      exact hi (mem_powerset.mp ha (mem_insert_self _ _))
    have hinj : Set.InjOn (insert i) (X.powerset : Set (Finset α)) := by
      intro A ha B hb he
      have hnA : i ∉ A := fun h' => hi (mem_powerset.mp ha h')
      have hnB : i ∉ B := fun h' => hi (mem_powerset.mp hb h')
      have he' := congrArg (fun C : Finset α => C.erase i) he
      simpa only [erase_insert hnA,erase_insert hnB] using he'
    cases r with
    | zero => omega
    | succ r =>
      rw [powerset_insert, sum_union hd, sum_image hinj, card_insert_of_notMem hi,
        ← Nat.add_assoc, Nat.choose_succ_succ, ih (by omega : X.card ≤ r+1), add_comm]
      congr 1
      rw [← ih (by omega : X.card ≤ r)]
      refine sum_congr rfl ?_
      intro S hs
      rw [card_insert_of_notMem (show i ∉ S from fun hiS => hi (mem_powerset.mp hs hiS))]
      simp

theorem pair_count (hq : 2*r ≤ Q.card) (U V : Q.powersetCard r) :
    (∑ W : Q.powersetCard r, (if Disjoint W.val U.val ∧ Disjoint W.val V.val
        then (1 : ℚ) else 0)) =
    ∑ S ∈ Q.powerset, if S ⊆ U.val ∧ S ⊆ V.val
      then (((Q.card - 2*r).choose (r-S.card)) : ℚ) else 0 := by
  obtain ⟨hu,huc⟩ := mem_powersetCard.mp U.property
  obtain ⟨hv,hvc⟩ := mem_powersetCard.mp V.property
  have hL : (Q.powersetCard r).filter (fun W => Disjoint W U.val ∧ Disjoint W V.val) =
      (Q \ (U.val ∪ V.val)).powersetCard r := by
    ext W
    simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_union_right]
    tauto
  have hR : Q.powerset.filter (fun S => S ⊆ U.val ∧ S ⊆ V.val) =
      (U.val ∩ V.val).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    exact and_iff_right_of_imp fun h => h.1.trans hu
  have hcard := card_union_add_card_inter U.val V.val
  have hnum : (Q \ (U.val ∪ V.val)).card = (Q.card - 2*r) + (U.val ∩ V.val).card := by
    rw [card_sdiff_of_subset (union_subset hu hv)]
    omega
  rw [sum_coe_sort (Q.powersetCard r)
    (fun W => if Disjoint W U.val ∧ Disjoint W V.val then (1 : ℚ) else 0),
    sum_boole, hL, card_powersetCard, hnum, ← sum_filter, hR, ← Nat.cast_sum]
  have hle : (U.val ∩ V.val).card ≤ r := (card_le_card inter_subset_left).trans huc.le
  rw [choose_by_subsets _ hle]

theorem avoid_energy (hq : 2*r ≤ Q.card) (f : Q.powersetCard r → ℚ) :
    sqSum (avoid f) =
      ∑ S ∈ Q.powerset, ((Q.card - 2*r).choose (r-S.card) : ℚ) *
        (moment f S * moment f S) := by
  let L := fun W U V : Q.powersetCard r =>
    (if Disjoint W.val U.val ∧ Disjoint W.val V.val then (1 : ℚ) else 0) * (f U * f V)
  let R := fun (S : Finset α) (U V : Q.powersetCard r) =>
    (if S ⊆ U.val ∧ S ⊆ V.val then (((Q.card - 2*r).choose (r-S.card)) : ℚ) else 0) *
      (f U * f V)
  have hL : sqSum (avoid f) =
      ∑ W : Q.powersetCard r, ∑ U : Q.powersetCard r, ∑ V : Q.powersetCard r, L W U V := by
    refine sum_congr rfl ?_
    intro W _
    unfold avoid
    rw [sum_mul_sum]
    refine sum_congr rfl ?_
    intro U _
    refine sum_congr rfl ?_
    intro V _
    by_cases hu : Disjoint W.val U.val <;> by_cases hv : Disjoint W.val V.val <;>
      simp [L,hu,hv]
  have hR : (∑ S ∈ Q.powerset, ((Q.card - 2*r).choose (r-S.card) : ℚ) *
      (moment f S * moment f S)) =
      ∑ S ∈ Q.powerset, ∑ U : Q.powersetCard r, ∑ V : Q.powersetCard r, R S U V := by
    refine sum_congr rfl ?_
    intro S _
    unfold moment
    rw [sum_mul_sum,mul_sum]
    refine sum_congr rfl ?_
    intro U _
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro V _
    by_cases hu : S ⊆ U.val <;> by_cases hv : S ⊆ V.val <;> simp [R,hu,hv]
  rw [hL,hR, sum_comm, sum_comm (s := Q.powerset)]
  refine sum_congr rfl ?_
  intro U _
  rw [sum_comm, sum_comm (s := Q.powerset)]
  refine sum_congr rfl ?_
  intro V _
  unfold L R
  rw [← sum_mul,← sum_mul,pair_count hq]

theorem avoid_split (hq : 2*r ≤ Q.card) (f : Q.powersetCard r → ℚ) :
    sqSum (avoid f) = sqSum f +
      ∑ S ∈ Q.powerset \ Q.powersetCard r,
      ((Q.card - 2*r).choose (r-S.card) : ℚ) * (moment f S * moment f S) := by
  let g := fun S : Finset α => ((Q.card - 2*r).choose (r-S.card) : ℚ) * (moment f S * moment f S)
  have hsub : Q.powersetCard r ⊆ Q.powerset :=
    fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
  have he : ∑ S ∈ Q.powersetCard r, g S = sqSum f := by
    rw [← sum_coe_sort]
    refine sum_congr rfl ?_
    intro S _
    have hself : moment f S.val = f S := by
      unfold moment
      rw [sum_eq_single S]
      · simp
      · intro T _ hne
        exact if_neg fun h => hne (Subtype.ext
          (eq_of_subset_of_card_le h (by
            rw [(mem_powersetCard.mp T.property).2,(mem_powersetCard.mp S.property).2])).symm)
      · exact fun hn => (hn (mem_univ _)).elim
    unfold g
    rw [hself, (mem_powersetCard.mp S.property).2, Nat.sub_self,Nat.choose_zero_right,
        Nat.cast_one,one_mul]
  rw [avoid_energy hq]
  exact ((sum_sdiff (f := g) hsub).symm.trans (by rw [he,add_comm]))

theorem avoid_ge (hq : 2*r ≤ Q.card) (f : Q.powersetCard r → ℚ) :
    sqSum f ≤ sqSum (avoid f) := by
  rw [avoid_split hq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))

theorem avoid_eq_zero_moment (hq : 2*(d+1) < Q.card)
    {f : Q.powersetCard (d+1) → ℚ} (he : sqSum (avoid f) = sqSum f)
    (S : Finset α) (hc : S.card = d) : moment f S = 0 := by
  by_cases hs : S ⊆ Q
  · rw [avoid_split hq.le] at he
    have hz := add_left_cancel (he.trans (add_zero _).symm)
    have hn : S ∈ Q.powerset \ Q.powersetCard (d+1) :=
      mem_sdiff.mpr ⟨mem_powerset.mpr hs,fun h => by
        have := (mem_powersetCard.mp h).2; omega⟩
    have hterm := (sum_eq_zero_iff_of_nonneg (f := fun T : Finset α =>
      ((Q.card - 2*(d+1)).choose (d+1-T.card) : ℚ) * (moment f T * moment f T))
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))).mp hz S hn
    have hpos : (((Q.card - 2*(d+1)).choose (d+1-S.card)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hpos)
  · exact sum_eq_zero fun T _ =>
      if_neg fun hst => hs (hst.trans (mem_powersetCard.mp T.property).1)

end VCShadow
