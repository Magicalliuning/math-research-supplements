import GramSeven
import Minimum

open Set
noncomputable section
namespace V13

theorem fullPathSeven {v : Fin 7 → E} {r : Fin 7} (h : Shape v) (m : monoAt (hull v) (v r)) :
    ∃ l : Fin 7 → Fin 7, Function.Surjective l ∧
      ∀ i : Fin 6, climb v (l i.castSucc) (l i.succ) := by
  obtain ⟨z,miss⟩ := depthSix h (by simp) m
  obtain ⟨p,hp⟩ := works_of_mono h m
  have up {i : Fin 7} {n} (path : within v i z n) (le : n ≤ 5) :
      ∃ j, climb v j i ∧ within v j z (n+1) := by
    have ne : i ≠ r := by rintro rfl; exact miss (path.pad le)
    obtain ⟨diff,w⟩ := hp i ne
    have q := (arrow_iff h i _).mp w
    have c : climb v (p i) i := ⟨(step_iff _ _ _).mp q,rise (h.inj.ne diff) q⟩
    exact ⟨p i,c,⟨i,c.1,path⟩⟩
  obtain ⟨f,fz,pf⟩ := up (within.self v z) (by decide)
  obtain ⟨e,ef,pe⟩ := up pf (by decide)
  obtain ⟨d,de,pd⟩ := up pe (by decide)
  obtain ⟨c,cd,pc⟩ := up pd (by decide)
  obtain ⟨b,bc,pb⟩ := up pc (by decide)
  obtain ⟨a,ab,_⟩ := up pb (by decide)
  let l : Fin 7 → Fin 7 := ![a,b,c,d,e,f,z]
  have chain : ∀ i : Fin 6, climb v (l i.castSucc) (l i.succ) := by
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fz
  have strict : StrictAnti (fun i => ‖V v (l i)‖^2) :=
    Fin.strictAnti_iff_succ_lt.mpr (fun i => (chain i).2)
  exact ⟨l,Finite.surjective_of_injective (fun _ _ e =>
    strict.injective (congrArg (fun j => ‖V v j‖^2) e)),chain⟩

open Gram in
theorem noSeven : ¬attainable 7 := by
  rintro ⟨v,h,_,x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  have m : monoAt (hull v) (v r) := fun y => ⟨uniq y,by rintro rfl;exact hx⟩
  obtain ⟨l,onto,path⟩ := fullPathSeven h m
  let X := fun i => V v (l i)
  have nr : X 0 ≠ 0 := sub_ne_zero.mpr (climb_ne (path 0))
  have ok (i : Fin 6) : signed X (one i.succ,one i.succ-one i.castSucc) := by
    simp only [signed,lin_one,lin_sub,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm,sub_nonpos]
    exact (path i).1
  have all : ∀ t ∈ chain7, signed X t := by
    simp only [chain7,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ok 0,ok 1,ok 2,ok 3,ok 4,ok 5⟩
  have far (a : Row 7) (i : Fin 7) : ∃ j, signed X (farTerm a i j) := by
    obtain ⟨k,lo⟩ := opposite h.body (lin X a) (l i)
    obtain ⟨j,rfl⟩ := onto k
    change inner ℝ (lin X a) (X i) ≤ -3 * inner ℝ (lin X a) (X j) at lo
    refine ⟨j,?_⟩
    simp only [signed,farTerm,lin_add,lin_one,inner_add_right]
    linarith only [lo]
  exact impossible nr all (far _ _) (far _ _)

theorem intervalEight : 8 ≤ minimum ∧ minimum ≤ 14 := by
  refine ⟨?_,interval.2⟩
  have lo := interval.1
  have ne : minimum ≠ 7 := fun eq => noSeven (eq ▸ (show attainable minimum from least.1))
  omega

end V13
