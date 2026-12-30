import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Winding detection by layer sums on a periodic three-dimensional slice.
Coordinates (k,x,y) can be permuted to detect all three spatial periods. -/
namespace YangMillsFluxSlice
open scoped BigOperators
variable {L : ℕ} [NeZero L]
abbrev Axis (L : ℕ) := ZMod L
abbrev Sites (L : ℕ) := Axis L × Axis L × Axis L
variable {K : Type*} [AddCommGroup K]

def plane (j : Sites L → K) (k : Axis L) : K :=
  ∑ x, ∑ y, j (k,x,y)

private theorem translate_sum (f : Axis L → K) : (∑ x, f (x+1)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight 1) f

/-- Taking a plane flux kills transverse lattice divergences. -/
theorem plane_step (a b c : Sites L → K)
    (closed : ∀ k x y, a (k+1,x,y) - a (k,x,y) +
      (b (k,x+1,y)-b (k,x,y)) + (c (k,x,y+1)-c (k,x,y))=0)
    (k : Axis L) : plane a (k+1) = plane a k := by
  have z := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (x : Axis L) _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun (y : Axis L) _ => closed k x y))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const_zero] at z
  have hb := translate_sum (fun x => ∑ y, b (k,x,y))
  have hc (x : Axis L) := translate_sum (fun y => c (k,x,y))
  rw [hb,sub_self,add_zero] at z
  simp_rw [hc] at z
  simpa [plane,sub_eq_zero] using z

theorem plane_constant (a b c : Sites L → K)
    (closed : ∀ k x y, a (k+1,x,y) - a (k,x,y) +
      (b (k,x+1,y)-b (k,x,y)) + (c (k,x,y+1)-c (k,x,y))=0)
    (k : Axis L) : plane a k = plane a 0 := by
  have all (n : ℕ) : plane a (n : Axis L) = plane a 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,plane_step a b c closed,ih]
  simpa using all k.val

theorem plane_length [DecidableEq K] (a : Sites L → K)
    (nonzero : ∀ k, plane a k ≠ 0) :
    L ≤ (Finset.univ.filter fun p => a p ≠ 0).card := by
  classical
  have witness (k : Axis L) : ∃ xy : Axis L × Axis L, a (k,xy) ≠ 0 := by
    by_contra! h
    exact nonzero k (by simp [plane,h])
  choose p hp using witness
  let e : Axis L ↪ Sites L := ⟨fun k => (k,p k), fun _ _ he => congrArg Prod.fst he⟩
  have subset : Finset.univ.map e ⊆ (Finset.univ.filter fun t => a t ≠ 0) := by
    intro t ht
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp k⟩
  simpa using Finset.card_le_card subset

/-- The period of a link coboundary is zero under any choice of lifts. -/
theorem curl_period (b c : Sites L → K) (k : Axis L) :
    (∑ x, ∑ y, (b (k,x+1,y)-b (k,x,y) + (c (k,x,y+1)-c (k,x,y)))) = 0 := by
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [translate_sum (fun x => ∑ y, b (k,x,y)),sub_self,zero_add]
  have hc (x : Axis L) := translate_sum (fun y => c (k,x,y))
  simp_rw [hc]
  exact sub_self _

end YangMillsFluxSlice
