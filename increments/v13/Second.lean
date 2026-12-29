import Shear

open Set MeasureTheory
noncomputable section
namespace V13.Cut

variable {ι : Type} [Fintype ι] {v : ι → E}

theorem twoLowest (h : Body (hull v)) {j k : ι} (diff : j ≠ k) (inj : Function.Injective v)
    (u : E) (lowest : ∀ i, inner ℝ u (v j) ≤ inner ℝ u (v i))
    (second : ∀ i, i ≠ j → inner ℝ u (v k) ≤ inner ℝ u (v i)) (r : ι) :
    inner ℝ u (v r) + inner ℝ u (v j) + 2*inner ℝ u (v k) ≤
      4*inner ℝ u (centroid (hull v)) := by
  let b := -inner ℝ u (v k)
  have ok : ∀ x ∈ range v, x ≠ v j → 0 ≤ aff b u x := by
    rintro _ ⟨l,rfl⟩ ne
    unfold aff b
    linarith only [second l (fun eq => ne (congrArg v eq))]
  rcases (lowest k).eq_or_lt with eq|lt
  · have all (i) : 0 ≤ aff b u (v i) := by unfold aff b;linarith only [lowest i,eq]
    have q := onePoint h (affHull all) (subset_convexHull ℝ _ (mem_range_self r))
    unfold aff b at q
    linarith only [q,eq]
  have neg : aff b u (v j) < 0 := by unfold aff b;linarith only [lt]
  obtain ⟨s,_,top⟩ := Finset.univ.exists_max_image (fun l => inner ℝ u (v l))
    ⟨r,Finset.mem_univ _⟩
  have tr := top r (Finset.mem_univ _)
  rcases lt_or_ge 0 (aff b u (v s)) with pos|non
  · have q := cutBound h (mem_range_self j) (mem_range_self s) ok neg pos
    unfold aff b at q
    unfold hull
    linarith only [q,tr]
  · have hh : ∀ x ∈ hull v, aff b u x ≤ 0 := by
      have sub : range v ⊆ {x | aff b u x ≤ 0} := by
        rintro _ ⟨i,rfl⟩
        change aff b u (v i) ≤ 0
        unfold aff at non ⊢
        linarith only [top i (Finset.mem_univ _),non]
      have cv : Convex ℝ {x | aff b u x ≤ 0} := by
        intro x a y c p q hp hq e
        change aff b u _ ≤ 0
        rw [affCombo e]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp a) (mul_nonpos_of_nonneg_of_nonpos hq c)
      exact fun _ hx => convexHull_min sub cv hx
    have o : (range v \ {v j}).Nonempty := ⟨v k,mem_range_self _,inj.ne diff.symm⟩
    have full : left (hull v) b u = hull v :=
      inter_eq_self_of_subset_left (fun x hx => hh x hx)
    have q := lowMoment h.compact (mem_range_self j) o ok neg
    change mass (left (hull v) b u)*aff b u (v j) ≤
      4*∫ x in left (hull v) b u, aff b u x at q
    rw [full,affMean h,mul_left_comm,(mul_le_mul_iff_right₀ h.pos)] at q
    unfold aff b at q non
    linarith only [q,non,tr]

def pairLimits (v : ι → E) (g : E) :=
  ∀ (u : E) (r : ι), ∃ j k : ι, j ≠ k ∧ inner ℝ u (v j-g) ≤ inner ℝ u (v k-g) ∧
    inner ℝ u (v r-g) + inner ℝ u (v j-g) + 2*inner ℝ u (v k-g) ≤ 0

theorem pairNecessary [Nontrivial ι] (h : Shape v) : pairLimits v (centroid (hull v)) := by
  classical
  intro u r
  obtain ⟨j,_,lo⟩ := Finset.univ.exists_min_image (fun i => inner ℝ u (v i))
    ⟨r,Finset.mem_univ _⟩
  obtain ⟨p,ne⟩ := exists_ne j
  obtain ⟨k,mem,sec⟩ := (Finset.univ.erase j).exists_min_image
    (fun i => inner ℝ u (v i)) ⟨p,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  have diff := (Finset.mem_erase.mp mem).1.symm
  have q := twoLowest h.body diff h.inj u (fun i => lo i (Finset.mem_univ _))
    (fun i n => sec i (Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩)) r
  refine ⟨j,k,diff,?_,?_⟩
  · rw [inner_sub_right,inner_sub_right]
    linarith only [lo k (Finset.mem_univ _)]
  · simp only [inner_sub_right]
    linarith only [q]

open Tet Relax.Counter in
theorem cutsOffExample : ¬pairLimits pts refPoint.vec := by
  let U : P := ⟨-1,8,-8⟩
  have exactZ : ∀ j k : Fin 8, j ≠ k →
      0 < U.dot (vertices 2) + U.dot (vertices j) + 2*U.dot (vertices k) - 4*U.dot refPoint :=
    by decide +kernel
  intro test
  obtain ⟨j,k,ne,_,bad⟩ := test U.vec 2
  have z : (0:ℝ) < (U.dot (vertices 2):ℝ) + U.dot (vertices j) +
      2*(U.dot (vertices k):ℝ) - 4*(U.dot refPoint:ℝ) := by exact_mod_cast exactZ j k ne
  simp only [P.dot_cast] at z
  simp only [pts,labels,inner_sub_right] at bad
  linarith only [z,bad]

end V13.Cut
