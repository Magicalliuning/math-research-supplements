import YangMillsWilsonLink

/-! Counting parallel neighbors of unfixed links in any maximal-tree gauge.
The six translations in the two transverse directions for each of three
axes are permutations of the oriented links. The counting argument alone
does not require distinct translates. -/
namespace YangMillsFreeNeighbors
open Finset
open scoped BigOperators

theorem some_free_edge {Edge : Type*} [Fintype Edge] [DecidableEq Edge]
    (tree : Finset Edge) (step : Fin 6 → Edge ≃ Edge)
    (hc : 6 * tree.card < 2 * (univ \ tree).card) :
    ∃ e ∈ univ \ tree, ((univ : Finset (Fin 6)).filter (fun i => step i e ∈ tree)).card ≤ 1 := by
  let k (e : Edge) := ((univ : Finset (Fin 6)).filter (fun i => step i e ∈ tree)).card
  have all : ∑ e, k e = 6 * tree.card := by
    simp only [k,card_filter]
    rw [sum_comm]
    have per (i : Fin 6) : (∑ e : Edge, if step i e ∈ tree then 1 else 0) = tree.card := by
      calc
        _ = ∑ e : Edge, if e ∈ tree then 1 else 0 := (step i).sum_comp _
        _ = tree.card := by simp
    simp [per]
  by_contra hbad
  have two : ∀ e ∈ univ \ tree, 2 ≤ k e := by
    intro e he
    by_contra h
    exact hbad ⟨e,he,Nat.le_of_lt_succ (Nat.lt_of_not_ge h)⟩
  have lower := sum_le_sum two
  have upper : (∑ e ∈ univ \ tree, k e) ≤ ∑ e, k e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have lo : 2 * (univ \ tree).card ≤ 6 * tree.card := by
    rw [← all]
    apply le_trans _ upper
    simpa [Nat.mul_comm] using lower
  exact (not_le_of_gt hc) lo

theorem torus_tree {Edge : Type*} [Fintype Edge] [DecidableEq Edge] (sites : ℕ)
    (hp : 0 < sites) (hE : Fintype.card Edge = 4*sites)
    (tree : Finset Edge) (ht : tree.card = sites-1) (step : Fin 6 → Edge ≃ Edge) :
    ∃ e ∈ univ \ tree, ((univ : Finset (Fin 6)).filter (fun i => step i e ∈ tree)).card ≤ 1 := by
  apply some_free_edge
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hE,ht]
  omega

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills YangMillsWilsonLink

def displacement (l : ℕ+) (i : Fin 6) (k : Axis) : Site l :=
  let j : Fin 2 × Fin 3 := finProdFinEquiv.symm i
  Pi.single (k.succAbove j.2) (if j.1 = 0 then 1 else -1)

def parallel (l : ℕ+) (i : Fin 6) : Edge l ≃ Edge l where
  toFun e := (e.1 + displacement l i e.2, e.2)
  invFun e := (e.1 - displacement l i e.2, e.2)
  left_inv e := by simp
  right_inv e := by simp

theorem wilson_tree (l : ℕ+) (tree : Finset (Edge l))
    (ht : tree.card = Fintype.card (Site l)-1) :
    ∃ e ∈ univ \ tree, ((univ : Finset (Fin 6)).filter (fun i => parallel l i e ∈ tree)).card ≤ 1 := by
  apply torus_tree (Fintype.card (Site l)) Fintype.card_pos _ tree ht (parallel l)
  simp [Edge,Axis,Fintype.card_prod,Nat.mul_comm]

end YangMillsFreeNeighbors
