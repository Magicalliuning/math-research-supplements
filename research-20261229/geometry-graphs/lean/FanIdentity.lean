import FanBridge
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact pointed cut identity, with c counted on the full bit cube. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F : Edges n} {u v : Fin n}

def fanCharge (F : Edges n) (u v : Fin n) (Y : Edges n) : ℝ :=
  if sep u v Y then 2^(fan F u v Y).card-1 else 0

lemma fan_bij (F : Edges n) (hne : u ≠ v) :
    (cells F ∅ success).card =
      ((cells F ∅ (sep u v)).sigma (fun Y => (fan F u v Y).powerset.erase ∅)).card := by
  refine card_bij' (fun X _ => ⟨detach u v X,removed u v X⟩)
    (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro X hx
    obtain ⟨h,hc⟩ := mem_filter.mp hx
    rw [empty_union] at hc
    have hf := mem_powerset.mp h
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ((avoid_sub _ _).trans hf),?_⟩,
      mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (removed_nonempty hne hc),
        mem_powerset.mpr (removed_fan hf _ _)⟩⟩
    rw [empty_union]
    exact detach_sep hne hc
  · rintro ⟨Y,D⟩ hp
    obtain ⟨hy,hd⟩ := mem_sigma.mp hp
    obtain ⟨h,hs⟩ := mem_filter.mp hy
    rw [empty_union] at hs
    obtain ⟨hn,hm⟩ := mem_erase.mp hd
    have hh := mem_powerset.mp hm
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset (mem_powerset.mp h)
      (fun _ he => (mem_inter.mp (mem_inter.mp (hh he)).1).1)),?_⟩
    rw [empty_union]
    exact fan_joins hs hh (nonempty_iff_ne_empty.mpr hn)
  · intro X _
    exact sdiff_union_inter X (allcross (pocket u v X))
  · rintro ⟨Y,D⟩ hp
    obtain ⟨hy,hd⟩ := mem_sigma.mp hp
    have hs := (mem_filter.mp hy).2
    rw [empty_union] at hs
    have hh := fan_inverse hs (mem_powerset.mp (mem_erase.mp hd).2)
    exact Sigma.ext hh.1 (heq_of_eq hh.2)

theorem fan_identity (F : Edges n) (hne : u ≠ v) :
    cnt F ∅ success = ∑ Y ∈ F.powerset, fanCharge F u v Y := by
  have h := fan_bij F hne
  rw [card_sigma] at h
  rw [cnt,h,Nat.cast_sum]
  unfold cells fanCharge
  simp only [empty_union,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),
    card_powerset,Nat.cast_sub (one_le_pow₀ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sum_filter]

theorem fan_mean (F : Edges n) (hne : u ≠ v) :
    avg F ∅ (mark success) = avg F ∅ (fanCharge F u v) := by
  rw [avg_mark,fan_identity F hne,avg]
  simp only [empty_union]

#print axioms fan_bij
#print axioms fan_identity
#print axioms fan_mean
end OMA.S_half_connected_spanning_subgraphs.CutFlower
