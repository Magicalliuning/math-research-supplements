import Alternating
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
def lookupG : Slot → I3 × I3 × I3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(0,2,2),(1,1,1),(1,1,2),(1,2,2),(2,2,2),
    (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
def lookupX : Slot → I3 × I3 :=
  ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
def xi : I3 → I3 → Slot := ![![10,11,12],![13,14,15],![16,17,10]]
def point (p : Slot) : Line := fun q => if q=p then 1 else 0
def encodeT (T : Alt3) : Coord := fun p =>
  if p.val < 10 then
    let s := lookupG p
    ((sliceT T s.1 s.2.1 s.2.2).trace / 6) • (1:Mat)
  else columnT T (lookupX p).1 (lookupX p).2

theorem enc_valid {T : Alt3} (h : Skew T) : ValidX (encodeT T) := by
  constructor
  · intro p hp
    rw [encodeT,if_pos hp]
    exact ⟨_,rfl⟩
  · intro p hp
    rw [encodeT,if_neg (not_lt.mpr hp),column_trace h]

theorem point_line (X : Coord) (p : Slot) : line X (point p) = X p := by
  simp [point,line,ite_smul]
theorem lookup_x : ∀ i j, ¬ (i=2 ∧ j=2) →
    10 ≤ (xi i j).val ∧ lookupX (xi i j) = (i,j) := by decide +kernel
theorem xc_rule : ∀ i j p, xc i j p =
    (if i=2 ∧ j=2 then -point 10 - point 14 else point (xi i j)) p := by decide +kernel
theorem encode_x {T : Alt3} (h : Skew T) : xx (encodeT T) = columnT T := by
  funext i j
  have e := funext (xc_rule i j)
  rw [xx,e]
  by_cases ht : i=2 ∧ j=2
  · rcases ht with ⟨rfl,rfl⟩
    rw [if_pos (by decide),show -point 10 - point 14 =
        (-1:ℤ) • (point 10 + point 14) by simp [sub_eq_add_neg],
       line_smul,line_add,point_line,point_line]
    rw [show encodeT T 10 = columnT T 0 0 from rfl,show encodeT T 14 = columnT T 1 1 from rfl]
    have he := column_sum h
    rw [neg_one_smul]
    exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans he)
  · obtain ⟨hp,hx⟩ := lookup_x i j ht
    rw [if_neg ht,point_line,encodeT,if_neg (not_lt.mpr hp),hx]
theorem lookup_g : ∀ i j k, let p := lookupG (sg i j k)
    p=(i,j,k) ∨ p=(i,k,j) ∨ p=(j,i,k) ∨ p=(j,k,i) ∨ p=(k,i,j) ∨ p=(k,j,i) := by
  decide +kernel
theorem encode_g {T : Alt3} (h : Skew T) (i j k : I3) :
    encodeT T (sg i j k) = ((sliceT T i j k).trace / 6) • (1:Mat) := by
  rw [encodeT,if_pos (sg_pure i j k)]
  have abc := slice_sym h i j k
  have bca := slice_sym h j i k
  have cab := slice_sym h k i j
  have abc' := trace_sym h i j k
  have bca' := trace_sym h i k j
  rcases lookup_g i j k with e|e|e|e|e|e <;> rw [e] <;> dsimp only
  · rw [abc]
  · rw [abc']
  · rw [bca,abc']
  · rw [bca',abc]
  · rw [cab,bca',abc]
theorem encode_slice {T : Alt3} (h : Skew T) : tensorD (encodeT T) = sliceT T := by
  funext i j k
  rw [tensorD_eq,encode_x h,encode_g h]
  exact slice_recover h _ _ _
end
end Wave.Cube
#print axioms Wave.Cube.encode_slice
