import CutLattice
import CubeDrop

/-! Components are represented by their vertex sets, also on graphs
with loops ignored and already-open edges. -/
noncomputable section
open SimpleGraph Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {W X R : Edges n} {i j v : Fin n} {S : Set (Fin n)}

def regions (W : Edges n) := univ.image (fun i => side i (g W))
def components (W : Edges n) : ℝ := (regions W).card

lemma here (W : Edges n) (i : Fin n) : side i (g W) ∈ regions W :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma from_region (h : S ∈ regions W) : ∃ i, side i (g W) = S := by
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact ⟨i,he⟩

lemma region_eq {H : Graph n} : side i H = side j H ↔ H.Reachable i j := by
  constructor
  · intro he
    exact (show j ∈ side i H by rw [he]; exact Reachable.refl _)
  intro h
  ext w
  exact ⟨h.symm.trans,h.trans⟩

lemma region_mem (h : S ∈ regions W) : i ∈ S ↔ S = side i (g W) := by
  obtain ⟨u,rfl⟩ := from_region h
  exact region_eq.symm

lemma fixed_region (hx : W ⊆ X) (hv : stable X (side v (g W))) :
    side v (g X) = side v (g W) := by
  ext u
  exact ⟨fun h => (hv.reach (show (g X).Reachable v u from h)).mp (side_self _ _),
    Reachable.mono (grow hx)⟩

lemma after_one (h : stable W S) (hi : i ∈ S ↔ j ∈ S) : stable (insert s(i,j) W) S := by
  intro u v he
  rcases mem_insert.mp (adj_iff.mp he).1 with ha|ha
  · rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hi
    · exact hi.symm
  exact h _ _ (adj_iff.mpr ⟨ha,he.ne⟩)

lemma still (h : i ∈ side v (g W) ↔ j ∈ side v (g W)) :
    side v (g (insert s(i,j) W)) = side v (g W) :=
  fixed_region (subset_insert _ _) (after_one (side_ok W v) h)

lemma no_drop (h : (g W).Reachable i j) : regions (insert s(i,j) W) = regions W := by
  unfold regions
  apply image_congr
  intro v _
  exact still ((side_ok _ v).reach h)

lemma merge (h : ¬(g W).Reachable i j) :
    (regions (insert s(i,j) W)).erase (side i (g (insert s(i,j) W))) =
      ((regions W).erase (side i (g W))).erase (side j (g W)) := by
  let X := insert s(i,j) W
  have hx : W ⊆ X := subset_insert _ _
  have hne : i ≠ j := by rintro rfl; exact h (Reachable.refl _)
  have hij : (g X).Reachable i j :=
    (adj_iff.mpr ⟨mem_insert_self _ _,hne⟩).reachable
  have unchanged (v : Fin n) (hi : ¬(g W).Reachable v i) (hj : ¬(g W).Reachable v j) :
      side v (g X) = side v (g W) := still (iff_of_false hi hj)
  ext S
  change S ∈ (regions X).erase (side i (g X)) ↔ _
  simp only [mem_erase]
  constructor
  · rintro ⟨hi,hS⟩
    obtain ⟨v,rfl⟩ := from_region hS
    have hn := mt region_eq.mpr hi
    have hvi : ¬(g W).Reachable v i := fun r => hn (r.mono (grow hx))
    have hvj : ¬(g W).Reachable v j := fun r => hn ((r.mono (grow hx)).trans hij.symm)
    rw [unchanged v hvi hvj]
    exact ⟨mt region_eq.mp hvj,mt region_eq.mp hvi,here W v⟩
  rintro ⟨hj,hi,hS⟩
  obtain ⟨v,rfl⟩ := from_region hS
  have he := unchanged v (mt region_eq.mpr hi) (mt region_eq.mpr hj)
  refine ⟨?_,he ▸ here X v⟩
  intro hv
  exact hi ((region_mem hS).mp (by rw [hv]; exact side_self _ _))

theorem drop_formula (W : Edges n) (i j : Fin n) :
    drop components W s(i,j) = if (g W).Reachable i j then 0 else 1 := by
  unfold drop components
  by_cases h : (g W).Reachable i j
  · rw [if_pos h,no_drop h,sub_self]
  rw [if_neg h]
  have hj : side j (g W) ∈ (regions W).erase (side i (g W)) :=
    mem_erase.mpr ⟨fun he => h (region_eq.mp he.symm),here _ _⟩
  have hh := congrArg Finset.card (merge h)
  have h₁ := card_erase_add_one (here (insert s(i,j) W) i)
  have h₂ := card_erase_add_one (here W i)
  have h₃ := card_erase_add_one hj
  have hc : (regions W).card = (regions (insert s(i,j) W)).card + 1 := by omega
  rw [hc,Nat.cast_add,Nat.cast_one]
  ring

theorem drop_values (W : Edges n) (e : Sym2 (Fin n)) :
    drop components W e = 0 ∨ drop components W e = 1 := by
  refine Sym2.inductionOn e ?_
  intro i j
  rw [drop_formula]
  split <;> simp

theorem drop_anti (hx : W ⊆ X) (e : Sym2 (Fin n)) :
    drop components X e ≤ drop components W e := by
  refine Sym2.inductionOn e ?_
  intro i j
  rw [drop_formula,drop_formula]
  by_cases h : (g W).Reachable i j
  · rw [if_pos h,if_pos (h.mono (grow hx))]
  rw [if_neg h]
  split <;> norm_num

#print axioms drop_formula
#print axioms drop_anti
end OMA.S_half_connected_spanning_subgraphs.CutFlower
