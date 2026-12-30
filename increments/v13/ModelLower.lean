import RelaxPositions

open Set
noncomputable section
namespace V13.Relax
open Gram Cases

def pairModel (n : ℕ) :=
  ∃ (v : Fin n → E) (g : E), Shape v ∧ g ∈ interior (hull v) ∧
    Cut.pairLimits v g ∧ ∃! x, unstable (hull v) g x

def triModel (n : ℕ) :=
  ∃ (v : Fin n → E) (g : E), Shape v ∧ g ∈ interior (hull v) ∧
    Weight.triLimits v g ∧ ∃! x, unstable (hull v) g x

theorem triToPair {n : ℕ} (h : triModel n) : pairModel n := by
  obtain ⟨v,g,s,i,t,m⟩ := h
  exact ⟨v,g,s,i,Weight.toPair t,m⟩

theorem trueToTri {n : ℕ} (h : attainable n) : triModel n := by
  have size := lower h
  obtain ⟨v,s,i,m⟩ := h
  exact ⟨v,_,s,i,Weight.tripleNecessary s.body (by simp; omega),m⟩

theorem toWeak {n : ℕ} (h : pairModel n) : relaxed n := by
  obtain ⟨v,g,s,i,t,m⟩ := h
  refine ⟨v,g,s,i,?_,m⟩
  intro u r
  obtain ⟨j,k,_,hh,ll⟩ := t u r
  exact ⟨j,by linarith only [hh,ll]⟩

theorem referenceTree {n : ℕ} (h : pairModel n) :
    ∃ (v : Fin n → E) (r : Fin n), Data v ∧ Rooted v r := by
  obtain ⟨v,g,s,i,t,x,hx,uniq⟩ := h
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) i).mp hx).1
  let w := fun j => v j - g
  have nr : w r ≠ 0 := sub_ne_zero.mpr fun eq => hx.1.2 (eq.symm ▸ i)
  have inj : Function.Injective w := fun _ _ eq => s.inj (sub_left_inj.mp eq)
  have test : Cut.pairLimits w 0 := by simpa [Cut.pairLimits,w] using t
  refine ⟨w,r,⟨inj,test⟩,nr,?_⟩
  intro j ne
  have nt : ¬touch (range v) g (v j) :=
    fun q => s.inj.ne ne (uniq _ ((boundaryIff (finite_range v) i).mpr q))
  unfold touch at nt
  have bad := mt (And.intro (mem_range_self (f:=v) j)) nt
  push Not at bad
  obtain ⟨_,⟨k,rfl⟩,diff,p⟩ := bad
  refine ⟨k,?_⟩
  simp only [climb,edge,V,w,sub_zero]
  exact ⟨(step_iff _ _ _).mp p,rise diff p⟩

theorem pairAvailable {v : I → E} (h : Data v) {l : I → I} (onto : Function.Surjective l) :
    available (Relax.V v ∘ l) := by
  let X := Relax.V v ∘ l
  intro a r
  let u := lin X a
  obtain ⟨p,q,diff,order,ineq⟩ := h.two u (l r)
  obtain ⟨i,rfl⟩ := onto p
  obtain ⟨j,rfl⟩ := onto q
  change inner ℝ u (X i) ≤ inner ℝ u (X j) at order
  change inner ℝ u (X r)+inner ℝ u (X i)+2*inner ℝ u (X j) ≤ 0 at ineq
  have chk (p q) (le : inner ℝ u (X r)+inner ℝ u (X p)+2*inner ℝ u (X q) ≤ 0) :
      signed X (pair a r p q) := by
    simp only [signed,pair,lin_add,lin_one,inner_add_right]
    unfold u at le
    linarith only [le]
  have first := chk i j ineq
  have second := chk j i (by linarith only [order,ineq])
  have different : i ≠ j := fun e => diff (congrArg l e)
  rcases different.lt_or_gt with a|a
  · exact ⟨i,j,a,first,second⟩
  · exact ⟨j,i,a,second,first⟩

theorem noPairEight : ¬pairModel 8 := by
  intro model
  obtain ⟨v,r,h,m⟩ := referenceTree model
  obtain ⟨l,onto,first,⟨a,b,c,d,e⟩,f,tail⟩ := Chart.three h m
  let X := Relax.V v ∘ l
  have nz : X 0 ≠ 0 := by simpa [X,V,first] using m.ne
  have ok (i j : I) (p : edge v (l i) (l j)) : signed X (one j,one j-one i) := by
    simp only [signed,lin_sub,lin_one,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm,sub_nonpos];exact p
  have no (k : I) (z : edge v (l k) (l 7)) (proof : ban (chain k)) : False := by
    apply proof X nz (pairAvailable h onto)
    simp only [chain,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ok _ _ a,ok _ _ b,ok _ _ c,ok _ _ d,ok _ _ e,ok _ _ f,ok _ _ z⟩
  exact tail.elim (fun q => no 0 q p0) (fun w => w.elim (fun q => no 5 q p5) (fun q => no 6 q p6))

theorem pairLower {n : ℕ} (h : pairModel n) : 9 ≤ n := by
  have le := lowerRelaxed (toWeak h)
  have ne : n ≠ 8 := fun e => noPairEight (e ▸ h)
  omega

end V13.Relax
