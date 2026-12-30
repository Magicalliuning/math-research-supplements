import ScreenSlot

/-! Transfer a crossing ray from one transverse plane to another.
A segment in the original convex body furnishes the new direction. -/
open V13.Partition Set
open scoped Classical
noncomputable section
namespace V13.Screen
variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}
  {f g : Form} {ne : i ≠ j} {t : Star v r i j} {c d : ℝ}

theorem slot.sign (h : slot ne t f g c) (k : slot ne t f g d)
    (nz : fa ne t f ≠ 0) : 0 ≤ c*d := by
  obtain ⟨u,w,_,pw,l,m⟩ := h
  obtain ⟨x,y,_,py,a,b⟩ := k
  rw [evalRay] at l m a b
  have e : u*y=x*w := by
    apply mul_right_cancel₀ nz
    linarith only [congrArg (fun z : ℝ => z*y) l,congrArg (fun z : ℝ => z*w) a]
  have q : y*c=w*d := by rw [← m,← b];linarith only [congrArg (fun z => z*fa ne t g) e]
  apply (mul_le_mul_iff_right₀ py).mp
  rw [← mul_assoc y,q,mul_zero,mul_assoc,← sq]
  exact mul_nonneg pw.le (sq_nonneg _)

theorem crossFrom (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f)
    (s : Star v r i j) {x : E} (hx : x ∈ hull v) (eq : f (x-v i)=0)
    (nz : g (x-v i) ≠ 0) :
    ∃ t : Star v r i j, sector ne t f ∧ slot ne t f g (g (x-v i)) := by
  obtain ⟨t,u,w,hu,hw,ev⟩ := directionCover body o ne s hx
  have vf : u*fa ne t f+w*fb ne t f=0 := (ev f pair.left).symm.trans eq
  have vg : u*fa ne t g+w*fb ne t g=g (x-v i) := (ev g pair.right).symm
  have up : 0 < u := by
    by_contra! fail
    have e := hu.antisymm fail
    rw [← e,zero_mul,zero_add,mul_eq_zero,or_iff_left (cf t).2] at vf
    rw [← e,vf,zero_mul,zero_mul,zero_add] at vg
    exact nz vg.symm
  have wp : 0 < w := by
    by_contra! fail
    rw [← hw.antisymm fail,zero_mul,add_zero] at vf
    exact (mul_ne_zero up.ne' (cf t).1) vf
  refine ⟨t,?_,u,w,up,wp,by rw [evalRay];exact vf,by rw [evalRay];exact vg⟩
  unfold sector
  apply (mul_lt_mul_iff_right₀ up).mp
  linarith only [congrArg (fun z : ℝ => z*fb ne t f) vf,
    mul_pos wp (sq_pos_of_ne_zero (cf t).2)]

theorem mixCross (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f)
    (s : Star v r i j) {x y : E} (hx : x ∈ hull v) (hy : y ∈ hull v)
    (opp : f (x-v i)*f (y-v i)<0) (zero : g (x-v i)=0) (nz : g (y-v i) ≠ 0) :
    ∃ t : Star v r i j, sector ne t f ∧ slot ne t f g (g (y-v i)) := by
  have pos : ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ u*f (x-v i)+w*f (y-v i)=0 := by
    rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨_,_,neg_pos.mpr b,a,by ring⟩
    exact ⟨_,_,b,neg_pos.mpr a,by ring⟩
  obtain ⟨u,w,pu,pw,e⟩ := pos
  have p := add_pos pu pw
  let z := (u/(u+w)) • x+(w/(u+w)) • y
  have sum : u/(u+w)+w/(u+w)=1 := by rw [← add_div,div_self p.ne']
  have mem : z ∈ hull v := body.convex hx hy (div_nonneg pu.le p.le) (div_nonneg pw.le p.le) sum
  have cmp (h : Form) : h (z-v i) = (u*h (x-v i)+w*h (y-v i))/(u+w) := by
    rw [show z-v i=(u/(u+w)) • (x-v i)+(w/(u+w)) • (y-v i) by
          rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul],
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have e1 : f (z-v i)=0 := by rw [cmp,e,zero_div]
  have e2 : g (z-v i)=w/(u+w)*g (y-v i) := by rw [cmp,zero];ring
  obtain ⟨t,st,hit⟩ := crossFrom body o pair cf s mem e1 (e2.symm ▸ mul_ne_zero
    (div_pos pw p).ne' nz)
  rw [e2] at hit
  have v1 := div_pos pw p
  have k := hit.scale (inv_pos.mpr v1)
  rw [inv_mul_cancel_left₀ v1.ne'] at k
  exact ⟨t,st,k⟩

def twoSides (v : ι → E) (i : ι) (f : Form) :=
  ∃ k l, f (dir v i k) < 0 ∧ 0 < f (dir v i l)

theorem otherSide (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cg : clean v r ne g)
    (s : Star v r i j) (op : twoSides v i f) {z : ℝ} (nz : z ≠ 0) :
    ∃ k, z*f (dir v i k)<0 ∧ g (dir v i k) ≠ 0 := by
  obtain ⟨k,l,n,p⟩ := op
  obtain ⟨a0,bad⟩ : ∃ m, z*f (dir v i m)<0 := by
    rcases nz.lt_or_gt with q|q
    · exact ⟨l,mul_neg_of_neg_of_pos q p⟩
    exact ⟨k,mul_neg_of_pos_of_neg q n⟩
  obtain ⟨t,u,w,hu,hw,h⟩ := directionCover body o ne s
    (show v a0 ∈ hull v from subset_convexHull ℝ _ (mem_range_self _))
  have e : f (dir v i a0)=u*fa ne t f+w*fb ne t f := h f pair.left
  by_cases a' : z*fa ne t f < 0
  · exact ⟨a ne t,a',(cg t).1⟩
  refine ⟨b ne t,?_,(cg t).2⟩
  change z * fb ne t f < 0
  by_contra! h'
  rw [e] at bad
  linarith only [bad,mul_nonneg hu (le_of_not_gt a'),mul_nonneg hw h']

end V13.Screen
#print axioms V13.Screen.slot.sign
#print axioms V13.Screen.crossFrom
#print axioms V13.Screen.mixCross
#print axioms V13.Screen.otherSide
