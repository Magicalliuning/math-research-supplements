import Triple

open Set
noncomputable section
namespace V13.Weight

variable {ι : Type} {v : ι → E}

/-- No triangulation or generic-position hypothesis. The three selected
labels have the three lowest projection levels, with ties allowed. -/

theorem threeLowest (h : Body (hull v)) (u : E) (r i j k : ι)
    (lo : inner ℝ u (v i) ≤ inner ℝ u (v k))
    (sec : inner ℝ u (v j) ≤ inner ℝ u (v k))
    (rest : ∀ t, t ≠ i → t ≠ j → inner ℝ u (v k) ≤ inner ℝ u (v t)) :
    inner ℝ u (v r) + inner ℝ u (v i) + inner ℝ u (v j) + inner ℝ u (v k) ≤
      4 * inner ℝ u (centroid (hull v)) := by
  let d := -inner ℝ u (v k)
  have ni : aff d u (v i) ≤ 0 := by unfold aff d; linarith
  have nj : aff d u (v j) ≤ 0 := by unfold aff d; linarith
  have valid : ∀ x ∈ range v, x ≠ v i → x ≠ v j → 0 ≤ aff d u x := by
    rintro _ ⟨t,rfl⟩ a b
    have q := rest t (fun e => a (congrArg v e)) (fun e => b (congrArg v e))
    unfold aff d; linarith only [q]
  have m := pairLoss h (mem_range_self i) (mem_range_self j)
    (subset_convexHull ℝ _ (mem_range_self r)) ni nj valid
  unfold aff d at m
  unfold hull
  linarith only [m]

def triLimits (v : ι → E) (g : E) :=
  ∀ u r, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    inner ℝ u (v i-g) ≤ inner ℝ u (v j-g) ∧
    inner ℝ u (v j-g) ≤ inner ℝ u (v k-g) ∧
    inner ℝ u (v r-g) + inner ℝ u (v i-g) +
      inner ℝ u (v j-g) + inner ℝ u (v k-g) ≤ 0

theorem tripleNecessary [Fintype ι] (h : Body (hull v)) (size : 3 ≤ Fintype.card ι) :
    triLimits v (centroid (hull v)) := by
  classical
  intro u r
  obtain ⟨i,_,fst⟩ := Finset.univ.exists_min_image (fun i => inner ℝ u (v i))
    ⟨r,Finset.mem_univ _⟩
  let T := Finset.univ.erase i
  have card : T.card = Fintype.card ι - 1 := by simp [T]
  obtain ⟨j,jt,snd⟩ := T.exists_min_image (fun j => inner ℝ u (v j))
    (Finset.card_pos.mp (by omega))
  have card' := Finset.card_erase_of_mem jt
  obtain ⟨k,kt,third⟩ := (T.erase j).exists_min_image (fun k => inner ℝ u (v k))
    (Finset.card_pos.mp (by omega))
  obtain ⟨kj,ki⟩ := Finset.mem_erase.mp kt
  have ij := (Finset.mem_erase.mp jt).1.symm
  have ik := (Finset.mem_erase.mp ki).1.symm
  have x := fst j (Finset.mem_univ _)
  have y := snd k ki
  have z := threeLowest h u r i j k (x.trans y) y
    (fun t ti tj => third t (Finset.mem_erase.mpr ⟨tj,Finset.mem_erase.mpr ⟨ti,Finset.mem_univ _⟩⟩))
  refine ⟨i,j,k,ij,ik,kj.symm,?_,?_,?_⟩ <;> simp only [inner_sub_right] <;>
    linarith only [x,y,z]

theorem toPair {g : E} (h : triLimits v g) : Cut.pairLimits v g := by
  intro u r
  obtain ⟨i,j,k,d,_,_,a,b,c⟩ := h u r
  exact ⟨i,j,d,a,by linarith only [b,c]⟩

end V13.Weight
