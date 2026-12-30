import DiameterCore

/-! The four terminal types are encoded with a common ten-coordinate
matrix. Unused coordinates are zero and may be charged a squared norm. -/
open V13.Gram V13.Separation
noncomputable section
namespace V13.Diameter

variable {R A B C U V W T u P : E} {a : Coeff} {i : Ten} {s : List Test} {k : Fin 4}

def closes (s : List Test) (a : Coeff) (i : Ten) (k : Fin 4) :=
  ∀ Y : Ten → E, Y 0 ≠ 0 → accepts Y (s ++ extra k a i) → False

theorem usingPivots (q : List ℕ)
    (pass : pivots (weighted 100000 (s ++ extra k a i) q) = true) : closes s a i k :=
  fun _ nz ok => ruleOut nz ok q pass

def seen (R A B C U V W : E) (s : List Test) (a : Coeff) (i : Ten) (u P : E) :=
  ∀ x y z : E, let Y := rowSpace R A B C U V W x y z
    accepts Y s ∧ lin Y a=u ∧ Y i=P

theorem shortImpossible (nz : R ≠ 0) (h : seen R A B C U V W s a i u P)
    (c0 : closes s a i 0) (c1 : closes s a i 1) (c2 : closes s a i 2)
    (hit : inner ℝ u (P+T+T+T) ≤ 0) (w : lowReach R A B T) : False := by
  rcases w with rfl|at'|⟨y,by',yt⟩
  · obtain ⟨base,eq,pt⟩ := h 0 0 0
    refine c0 _ nz (join base ?_)
    change accepts _ [pad 7,pad 8,pad 9,query a i 0]
    simp only [accepts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨padOK rfl,padOK rfl,padOK rfl,pay (paidOfSign ?_)⟩
    rw [eq,pt]
    exact hit
  · obtain ⟨base,eq,pt⟩ := h 0 0 T
    refine c1 _ nz (join base ?_)
    change accepts _ [pad 7,pad 8,edge 1 9,query a i 9]
    simp only [accepts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨padOK rfl,padOK rfl,edgeOK at',pay (paidOfSign ?_)⟩
    rw [eq,pt]
    exact hit
  obtain ⟨base,eq,pt⟩ := h 0 y T
  refine c2 _ nz (join base ?_)
  change accepts _ [pad 7,edge 2 8,edge 8 9,query a i 9]
  simp only [accepts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨padOK rfl,edgeOK by',edgeOK yt,pay (paidOfSign ?_)⟩
  rw [eq,pt]
  exact hit

theorem wholeImpossible (nz : R ≠ 0) (h : seen R A B C U V W s a i u P)
    (all : ∀ j, closes s a i j)
    (hit : inner ℝ u (P+T+T+T) ≤ 0) (w : reach R A B C T) : False := by
  rcases w with left'|⟨x,y,cx,xy,yt⟩
  · exact shortImpossible nz h (all 0) (all 1) (all 2) hit left'
  obtain ⟨base,eq,pt⟩ := h x y T
  refine all 3 _ nz (join base ?_)
  change accepts _ [edge 3 7,edge 7 8,edge 8 9,query a i 9]
  simp only [accepts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨edgeOK cx,edgeOK xy,edgeOK yt,pay (paidOfSign ?_)⟩
  rw [eq,pt]
  exact hit

theorem initialSeen (h : canStep R A) (e : canStep A B) (f : canStep B C) :
    seen R A B C 0 0 0 start initial 0 (R+A) R := by
  intro x y z
  refine ⟨ready h e f x y z,?_,rfl⟩
  rw [initial,lin_add,lin_one,lin_one]
  rfl

def less (A B : E) := inner ℝ ((3:ℝ) • B-(2:ℝ) • A) ((3:ℝ) • B+(2:ℝ) • A) ≤ 0

def dSmall (A B : E) := (33:ℝ) • A + (100:ℝ) • B

def dLarge (R A B C V W : E) :=
  (2:ℝ) • R + (2:ℝ) • A + (50:ℝ) • B + (36:ℝ) • C - (5:ℝ) • V - (3:ℝ) • W

theorem armsSeen (base : ∀ x y z, accepts (rowSpace R A B C U V W x y z) more) :
    (less A B → seen R A B C U V W low leanA 1 (dSmall A B) A) ∧
    (¬less A B → seen R A B C U V W high leanB 2 (dLarge R A B C V W) B) := by
  constructor
  · intro h x y z
    refine ⟨join (base x y z) ?_,?_,rfl⟩
    · simp only [accepts,List.mem_singleton,forall_eq]
      simp only [fits,left,right,lin_sub,lin_add,scaleLin,lin_one,Int.cast_ofNat,Int.cast_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    simp only [leanA,lin_add,scaleLin,lin_one,Int.cast_ofNat]
    rfl
  intro h x y z
  refine ⟨join (base x y z) ?_,?_,rfl⟩
  · simp only [accepts,List.mem_singleton,forall_eq]
    simp only [fits,left,right,lin_sub,lin_add,scaleLin,lin_one,Int.cast_ofNat,Int.cast_zero,
      zero_mul,linZero]
    rw [zero_sub,inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (le_of_not_ge h))
  simp only [leanB,lin_sub,lin_add,scaleLin,lin_one,Int.cast_ofNat]
  rfl

end V13.Diameter
#print axioms V13.Diameter.usingPivots
#print axioms V13.Diameter.wholeImpossible
#print axioms V13.Diameter.armsSeen
