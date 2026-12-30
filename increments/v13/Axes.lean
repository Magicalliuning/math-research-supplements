import Positions

noncomputable section
namespace V13.Cases
open Gram

abbrev I := Fin 8

/-- A branch records both orderings of the two coefficients. -/
def pair (a : Row 8) (r i j : I) : Term 8 := (a,one r+one i+one j+one j)
def extra (a : Row 8) (r i j : I) (h : List (Term 8)) :=
  pair a r i j :: pair a r j i :: h
def chain (p : I) : List (Term 8) :=
  [(one 1,one 1-one 0), (one 2,one 2-one 1), (one 3,one 3-one 2),
   (one 4,one 4-one 3), (one 5,one 5-one 4), (one 6,one 6-one 5),
   (one 7,one 7-one p)]

def available (X : I → E) :=
  ∀ (a : Row 8) (r : I), ∃ i j : I, i < j ∧
    signed X (pair a r i j) ∧ signed X (pair a r j i)

theorem fromHull {v : I → E} (h : Shape v) {l : I → I} (onto : Function.Surjective l) :
    available (V v ∘ l) := by
  let X := V v ∘ l
  intro a r
  let u := lin X a
  obtain ⟨p,q,diff,order,ineq⟩ := Cut.pairNecessary h u (l r)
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

def ban (h : List (Term 8)) :=
  ∀ X : I → E, X 0 ≠ 0 → available X → (∀ t ∈ h, signed X t) → False

theorem split (h : List (Term 8)) (a : Row 8) (r : I)
    (branches : ∀ i j, i < j → ban (extra a r i j h)) : ban h := by
  intro X nz av ok
  obtain ⟨i,j,lt,s,t⟩ := av a r
  exact branches i j lt X nz av
    (List.forall_mem_cons.mpr ⟨s,List.forall_mem_cons.mpr ⟨t,ok⟩⟩)

theorem leaf (h : List (Term 8)) (weights : List ℕ) (d : ℕ)
    (L : List (ℕ × Row 8)) (hd : 0 < d)
    (id : ∀ i j, combine h weights i j = squares ((d,one (0:I))::L) i j) :
    ban h := fun _ nz _ ok => refute nz ok weights d L hd id

theorem reduce (h0 : ban (chain 0)) (h5 : ban (chain 5)) (h6 : ban (chain 6)) :
    ¬attainable 8 := by
  rintro ⟨v,h,_,x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (Set.finite_range v) h.body.inside).mp hx).1
  have m : monoAt (hull v) (v r) := fun y => ⟨uniq y,by rintro rfl; exact hx⟩
  obtain ⟨l,onto,first,⟨a,b,c,d,e⟩,f,tail⟩ := Chart.three h m
  let X := V v ∘ l
  have nz : X 0 ≠ 0 := by
    change v (l 0) - _ ≠ 0
    rw [first]; exact sub_ne_zero.mpr (rootNe h.body m)
  have ok (i j : I) (p : edge v (l i) (l j)) : signed X (one j,one j-one i) := by
    simp only [signed,lin_sub,lin_one,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm,sub_nonpos];exact p
  have no (k : I) (z : edge v (l k) (l 7)) (proof : ban (chain k)) : False := by
    apply proof X nz (fromHull h onto)
    simp only [chain,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ok _ _ a,ok _ _ b,ok _ _ c,ok _ _ d,ok _ _ e,ok _ _ f,ok _ _ z⟩
  exact tail.elim (fun q => no 0 q h0) (fun w => w.elim (fun q => no 5 q h5) (fun q => no 6 q h6))

end V13.Cases
