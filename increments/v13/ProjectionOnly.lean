import RelaxCore

open Set
noncomputable section
namespace V13.Relax
variable {ι : Type} {v : ι → E} {g : E}

def limits (v : ι → E) (g : E) :=
  ∀ (u : E) (i : ι), ∃ j, inner ℝ u (v i-g) ≤ -3 * inner ℝ u (v j-g)

def relaxed (n : ℕ) := ∃ (v : Fin n → E) (g : E), Shape v ∧ g ∈ interior (hull v) ∧
  limits v g ∧ ∃! x, unstable (hull v) g x

theorem weaken {n} (h : attainable n) : relaxed n := by
  obtain ⟨v,h,i,u⟩ := h
  exact ⟨v,_,h,i,opposite h.body,u⟩

theorem lowerRelaxed {n} (h : relaxed n) : 8 ≤ n := by
  obtain ⟨v,g,h,i,low,x,hx,uniq⟩ := h
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) i).mp hx).1
  let w := fun j => v j - g
  have nr : w r ≠ 0 := sub_ne_zero.mpr fun eq => hx.1.2 (eq.symm ▸ i)
  have s : support w := by simpa [support,w,limits] using low
  have c (j) (ne : j ≠ r) : ∃ k, climb w k j := by
    have nt : ¬touch (range v) g (v j) :=
      fun t => h.inj.ne ne (uniq _ ((boundaryIff (finite_range v) i).mpr t))
    unfold touch at nt
    have bad := mt (And.intro (mem_range_self (f:=v) j)) nt
    push Not at bad
    obtain ⟨_,⟨k,rfl⟩,diff,p⟩ := bad
    refine ⟨k,?_⟩
    simp only [climb,edge,V,w,sub_zero]
    exact ⟨(step_iff _ _ _).mp p,rise diff p⟩
  simpa using necessary s nr c

/-- Reflect through the proposed reference point and scale by one third. -/
def mirror (g x : E) := (1/3:ℝ) • ((4:ℝ) • g-x)

theorem insideMirror (h : Shape v) (m : ∀ i, mirror g (v i) ∈ hull v) :
    g ∈ interior (hull v) := by
  have cv : Convex ℝ (hull v) := convex_convexHull _ _
  have pre : Convex ℝ {x | mirror g x ∈ hull v} := by
    intro x hx y hy a b ha hb e
    change mirror g (a • x+b • y) ∈ hull v
    have eq : mirror g (a • x+b • y) = a • mirror g x + b • mirror g y := by
      have eq : (4:ℝ) • g = (a+b) • ((4:ℝ) • g) := by rw [e,one_smul]
      calc
        _ = (1/3:ℝ) • ((a+b) • ((4:ℝ) • g) - (a • x + b • y)) :=
          congrArg (fun z => (1/3:ℝ) • (z-(a • x + b • y))) eq
        _ = _ := by unfold mirror; module
    rw [eq];exact cv hx hy ha hb e
  have sub : range v ⊆ {x | mirror g x ∈ hull v} := by rintro _ ⟨i,rfl⟩; exact m i
  obtain ⟨x,hx⟩ := h.full
  have hm : mirror g x ∈ hull v := convexHull_min sub pre (interior_subset hx)
  have r := cv.combo_interior_self_mem_interior hx hm
    (show (0:ℝ)<1/4 by norm_num) (show (0:ℝ)≤3/4 by norm_num) (by norm_num)
  have eq : (1/4:ℝ) • x + (3/4:ℝ) • mirror g x = g := by unfold mirror; module
  exact eq ▸ r

theorem mirrorLimits [Fintype ι] (m : ∀ i, mirror g (v i) ∈ hull v) :
    limits v g := by
  intro u i
  obtain ⟨j,_,lo⟩ := Finset.exists_min_image Finset.univ
    (fun k => inner ℝ u (v k)) ⟨i,Finset.mem_univ i⟩
  have nz (k) : 0 ≤ aff (-inner ℝ u (v j)) u (v k) := by
    unfold aff; linarith only [lo k (Finset.mem_univ _)]
  have hh := affHull nz _ (m i)
  simp only [aff,mirror,real_inner_smul_right,inner_sub_right] at hh
  refine ⟨j,?_⟩
  rw [inner_sub_right,inner_sub_right]
  linarith only [hh]

end V13.Relax
