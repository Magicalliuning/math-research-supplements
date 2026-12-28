import TiltCurve
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

def aVal (u : ℝ) (i : Idx) :=
  if i.1=i.2 then (1:ℝ) else if i.1.val < i.2.val then 1-u else u
def bVal (v : ℝ) (i : Idx) := if i.1=i.2 then (0:ℝ) else v
theorem a_table (u : ℝ) :
    aVal u (0,0)=1 ∧ aVal u (0,1)=1-u ∧ aVal u (0,2)=1-u ∧
    aVal u (1,0)=u ∧ aVal u (1,1)=1 ∧ aVal u (1,2)=1-u ∧
    aVal u (2,0)=u ∧ aVal u (2,1)=u ∧ aVal u (2,2)=1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def part (p : ℕ) (u v : ℝ) : Op := Matrix.of fun i j =>
  (if i=j then mask p i * (aVal u i:ℂ) else 0) +
  (if i.swap=j then mask p i * (bVal v i:ℂ) else 0)
def plane (p : ℕ) (u v : ℝ) : Op := 1-part p u v

theorem b_swap (v : ℝ) (i : Idx) : bVal v i.swap=bVal v i := by
  simp only [bVal,Prod.fst_swap,Prod.snd_swap,eq_comm]
theorem part_herm (p : ℕ) (u v : ℝ) : (part p u v).IsHermitian := by
  ext i j
  change star (part p u v j i) = part p u v i j
  by_cases h : i=j
  · subst j; simp [part,apply_ite star,mask_star]
  by_cases g : i.swap=j
  · subst j; simp [part,h,Ne.symm h,mask_star,mask_swap,b_swap]
  · have h' : j.swap ≠ i := fun e => g (by rw [← e,Prod.swap_swap])
    simp [part,h,Ne.symm h,g,h']

theorem part_times (p : ℕ) (u v : ℝ) (B : Op) (i j : Idx) :
    (part p u v * B) i j = mask p i * (aVal u i:ℂ) * B i j +
        mask p i * (bVal v i:ℂ) * B i.swap j := by
  simp [Matrix.mul_apply,part,add_mul,Finset.sum_add_distrib]

theorem law {u v : ℝ} (hm : u*(1-u)=v^2) (i : Idx) :
    aVal u i*aVal u i + bVal v i*bVal v i = aVal u i ∧
    aVal u i*bVal v i + bVal v i*aVal u i.swap = bVal v i := by
  rcases i with ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · have a : i.val < j.val := h
    have b : ¬j.val < i.val := not_lt.mpr a.le
    simp [aVal,bVal,h.ne,Ne.symm h.ne,a,b]
    constructor
    · linarith only [hm]
    · ring
  · subst j; simp [aVal,bVal]
  · have a : j.val < i.val := h
    have b : ¬i.val < j.val := not_lt.mpr a.le
    simp [aVal,bVal,h.ne,Ne.symm h.ne,a,b]
    constructor
    · linarith only [hm]
    · ring

theorem part_idem (p : ℕ) {u v : ℝ} (hm : u*(1-u)=v^2) :
    part p u v*part p u v=part p u v := by
  ext i j
  have e1 : (aVal u i:ℂ)*aVal u i + (bVal v i:ℂ)*bVal v i = aVal u i :=
    by exact_mod_cast (law hm i).1
  have e2 : (aVal u i:ℂ)*bVal v i + (bVal v i:ℂ)*aVal u i.swap = bVal v i :=
    by exact_mod_cast (law hm i).2
  have s : mask p i=0 ∨ mask p i=1 := by unfold mask; split <;> simp
  rw [part_times]
  simp only [part,of_apply,mask_swap,Prod.swap_swap,b_swap]
  rcases s with g|g
  · simp [g]
  simp only [g,one_mul]
  split_ifs <;> first | ring1 | linear_combination e1 | linear_combination e2 |
    linear_combination e1+e2

theorem projection {p : ℕ} {T u v : ℝ} (h : Layout p T u v) : IsProjection p (plane p u v) := by
  have hh := isHermitian_one.sub (part_herm p u v)
  have hi := compl_idem (part_idem p h.mix)
  refine ⟨hh,hi,?_⟩
  have ht : (plane p u v).trace=(p:ℂ) := by
    rcases h.row with rfl|rfl|rfl <;>
      norm_num [Matrix.trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,plane,
        part,mask,keep,a_table,bVal,indices] <;> ring
  exact_mod_cast (trace_rank hh hi).symm.trans ht

end
end Wave.Tilt
#print axioms Wave.Tilt.part_idem
#print axioms Wave.Tilt.projection

