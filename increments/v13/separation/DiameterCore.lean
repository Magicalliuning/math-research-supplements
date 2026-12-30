import SlackGram
import MarkedReach

/-!
A centered family with the one-third support property cannot fit in
a tree of undirected radius three. The local test uses a chain R,A,B,C
and four classes of endpoints. No actual edge adjacency is needed.
-/
open V13.Gram V13.Separation
namespace V13.Diameter

abbrev Ten := Fin 10
abbrev Test := Entry 10
abbrev Coeff := Row 10

def edge (i j : Ten) : Test := link i j
def pad (i : Ten) : Test := ((one i,one i),0)
def route (k : Fin 4) : List Test :=
  ![[pad 7,pad 8,pad 9],[pad 7,pad 8,edge 1 9],
    [pad 7,edge 2 8,edge 8 9],[edge 3 7,edge 7 8,edge 8 9]] k

def query (a : Coeff) (i j : Ten) := fromSupport a i j
def last (k : Fin 4) : Ten := if k=0 then 0 else 9
def extra (k : Fin 4) (a : Coeff) (i : Ten) := route k ++ [query a i (last k)]
def stem : List Test := [edge 0 1,edge 1 2,edge 2 3]
def start : List Test := stem ++ [pad 4,pad 5,pad 6]
def initial : Coeff := one 0 + one 1
def more : List Test := stem ++ [edge 3 4,edge 4 5,edge 5 6,query initial 0 6]
def left : Coeff := (3:ℤ) • one 2 - (2:ℤ) • one 1
def right : Coeff := (3:ℤ) • one 2 + (2:ℤ) • one 1
def low : List Test := more ++ [((left,right),0)]
def high : List Test := more ++ [((left,(0 : Coeff)-right),0)]
def leanA : Coeff := (33:ℤ) • one 1 + (100:ℤ) • one 2
def leanB : Coeff := (2:ℤ) • one 0 + (2:ℤ) • one 1 + (50:ℤ) • one 2 +
  (36:ℤ) • one 3 - (5:ℤ) • one 5 - (3:ℤ) • one 6

noncomputable section

def rowSpace (R A B C U V W x y z : E) : Ten → E := ![R,A,B,C,U,V,W,x,y,z]

def accepts (Y : Ten → E) (L : List Test) := ∀ e ∈ L, fits 100000 Y e

theorem join {Y : Ten → E} {L G : List Test} (a : accepts Y L) (b : accepts Y G) :
    accepts Y (L++G) := fun e h => (List.mem_append.mp h).elim (a e) (b e)

def paid (Y : Ten → E) (a : Coeff) (i j : Ten) :=
  (100000:ℝ) * inner ℝ (lin Y a) (Y i + Y j + Y j + Y j) ≤
    (3:ℝ)*(price a:ℝ)*‖Y 0‖^2

theorem pay {Y : Ten → E} {a : Coeff} {i j : Ten} (h : paid Y a i j) :
    fits 100000 Y (query a i j) := by
  simpa only [paid,fits,query,fromSupport,Nat.cast_ofNat,lin_add,lin_one,Int.cast_mul,Int.cast_ofNat]
    using h

theorem padOK {Y : Ten → E} {i : Ten} (h : Y i = 0) : fits 100000 Y (pad i) := by
  simp [fits,pad,lin_one,h]

theorem edgeOK {Y : Ten → E} {i j : Ten} (h : canStep (Y i) (Y j)) :
    fits 100000 Y (edge i j) := by
  apply (fits_link (by decide : 0 < 100000)).mpr
  rw [weakEdge,real_inner_comm (Y i) (Y j)]
  exact (sub_nonpos.mpr h).trans (by positivity)

theorem paidOfSign {Y : Ten → E} {a : Coeff} {i j : Ten}
    (h : inner ℝ (lin Y a) (Y i + Y j + Y j + Y j) ≤ 0) : paid Y a i j := by
  have nn : 0 ≤ price a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 100000) h).trans
    (by positivity)

theorem scaleLin (v : Ten → E) (z : ℤ) (q : Coeff) :
    lin v (z • q) = (z:ℝ) • lin v q := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_smul,Finset.smul_sum]

theorem linZero (v : Ten → E) : lin v (0 : Coeff) = 0 := by simp [lin]

def lowReach (R A B T : E) :=
  T=R ∨ canStep A T ∨ ∃ x : E, canStep B x ∧ canStep x T

def reach (R A B C T : E) :=
  lowReach R A B T ∨ ∃ x y : E, canStep C x ∧ canStep x y ∧ canStep y T

def offered (R A B C : E) :=
  ∀ u : E, ∀ a, a=R ∨ a=A ∨ a=B →
    ∃ T : E, reach R A B C T ∧ inner ℝ u (a+T+T+T) ≤ 0

variable {R A B C U V W : E}

theorem ready (h : canStep R A) (e : canStep A B) (f : canStep B C)
    (x y z : E) : accepts (rowSpace R A B C 0 0 0 x y z) start := by
  let Y := rowSpace R A B C 0 0 0 x y z
  change accepts Y _
  simp only [accepts,start,stem,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨edgeOK h,edgeOK e,edgeOK f,padOK rfl,padOK rfl,padOK rfl⟩

theorem chain (h : canStep R A) (e : canStep A B) (f : canStep B C)
    (g : canStep C U) (i : canStep U V) (j : canStep V W)
    (k : inner ℝ (R+A) (R+W+W+W) ≤ 0) (x y z : E) :
    accepts (rowSpace R A B C U V W x y z) more := by
  let Y := rowSpace R A B C U V W x y z
  change accepts Y _
  simp only [accepts,more,stem,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨edgeOK h,edgeOK e,edgeOK f,edgeOK g,edgeOK i,edgeOK j,pay (paidOfSign ?_)⟩
  rw [initial,lin_add,lin_one,lin_one]
  exact k

end
end V13.Diameter
#print axioms V13.Diameter.ready
#print axioms V13.Diameter.chain
