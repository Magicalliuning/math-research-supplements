import WorkCheck

/-!
A linear, integral description of the four ordered stack counts and of
the entire balance equation. The east variable can absorb the west bit
of the adjacent site. The split is local and needs no consistency pass.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorGrid
open Finset RotorCycles OMA.S_oeis_a402155
open RotorDual (Pt)

def N (z : ZTable) (p : Pt) := (z p+1)/4
def D (z : ZTable) (p : Pt) := (z p+3)/4 - N z p
def A (z : ZTable) (p : Pt) := (z p+2)/4 - N z p
def B (z : ZTable) (p : Pt) := N z p - z p/4
def right (p : Pt) : Pt := (p.1+1,p.2)
def left (p : Pt) : Pt := (p.1-1,p.2)
def T (z : ZTable) (p : Pt) := A z p + B z (right p)

lemma bits (z : ZTable) (p : Pt) :
    0 ≤ D z p ∧ D z p ≤ 1 ∧ 0 ≤ A z p ∧ A z p ≤ D z p ∧
    0 ≤ B z p ∧ B z p ≤ 1-D z p := by
  unfold D A B N
  omega

lemma counts_eq (z : ZTable) (p : Pt) :
    z p = 4*N z p + D z p + A z p - B z p := by
  unfold D A B N
  omega

def div (v d t : ZTable) (x y : ℤ) : ℤ :=
  4*v (x,y) - v (x+1,y) - v (x-1,y) - v (x,y-1) - v (x,y+1)
    + d (x,y) - d (x,y+1) + t (x,y) - t (x-1,y)

theorem div_eq (z : ZTable) (x y : ℤ) :
    div (N z) (D z) (T z) x y = z (x,y) - ZA z x y := by
  have rr : right (x-1,y) = (x,y) := by simp [right]
  have e := counts_eq z (x,y)
  simp only [div,T,rr,right,ZA,A,B,D,N,sub_add_cancel] at e ⊢
  linarith only [e]

def Bounds (n : ℕ) (v d t : ZTable) :=
  ∀ p, 0 ≤ v p ∧ 0 ≤ d p ∧ d p ≤ 1 ∧ v p + d p ≤ n ∧
    0 ≤ t p ∧ t p ≤ 1 + d p - d (right p)

def On (C : Pt → Prop) (v d t : ZTable) :=
  (∀ p, ¬C p → v p = 0 ∧ d p = 0) ∧
  (∀ p, ¬C p → ¬C (right p) → t p = 0)

def System (n : ℕ) (C : Pt → Prop) (v d t : ZTable) : Prop :=
  Bounds n v d t ∧ On C v d t ∧
  ∀ x y : ℤ, 1 ≤ y → div v d t x y = injection n x y

theorem encode {n : ℕ} {C : Pt → Prop} {z : ZTable} (hz : Balanced n z)
    (range : ∀ p, 0 ≤ z p ∧ z p ≤ 4*(n:ℤ)) (ext : ∀ p, ¬ C p → z p = 0) :
    System n C (N z) (D z) (T z) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro p
    have a := bits z p
    have b := bits z (right p)
    have u := range p
    have e : N z p + D z p = (z p+3)/4 := by unfold D;ring
    have m : 0 ≤ N z p := by unfold N;omega
    unfold T
    omega
  · intro p no
    norm_num [N,D,ext _ no]
  · intro p no ne
    norm_num [T,N,A,B,ext _ no,ext _ ne]
  · intro x y h
    rw [div_eq]
    have := hz.2.2 x y h
    omega

def takeEast (d t : ZTable) (p : Pt) := min (d p) (t p)
def takeWest (d t : ZTable) (p : Pt) := t (left p) - takeEast d t (left p)
def recover (v d t : ZTable) (p : Pt) :=
  4*v p + d p + takeEast d t p - takeWest d t p

variable {n : ℕ} {C : Pt → Prop} {v d t : ZTable}

lemma unpack (h : Bounds n v d t) (p : Pt) :
    N (recover v d t) p = v p ∧ D (recover v d t) p = d p ∧
      A (recover v d t) p = takeEast d t p ∧ B (recover v d t) p = takeWest d t p := by
  have a := h p
  have b := h (left p)
  have r : right (left p) = p := by simp [right,left]
  rw [r] at b
  have x : 0 ≤ takeEast d t p ∧ takeEast d t p ≤ d p := by
    unfold takeEast
    omega
  have y : 0 ≤ takeWest d t p ∧ takeWest d t p ≤ 1-d p := by
    unfold takeWest takeEast
    omega
  simp only [D,A,B,N,recover]
  omega

theorem right_inverse (h : Bounds n v d t) :
    N (recover v d t) = v ∧ D (recover v d t) = d ∧ T (recover v d t) = t := by
  refine ⟨funext (fun p => (unpack h p).1),funext (fun p => (unpack h p).2.1),?_⟩
  funext p
  rw [T,(unpack h p).2.2.1,(unpack h (right p)).2.2.2,takeWest,
    show left (right p) = p by simp [left,right]]
  ring

lemma recover_off (h : System n C v d t) {p : Pt} (a : ¬ C p) (b : ¬ C (left p)) :
    recover v d t p = 0 := by
  obtain ⟨u,k⟩ := h.2.1.1 _ a
  obtain ⟨_,g⟩ := h.2.1.1 _ b
  have x := h.2.1.2 _ b (by simpa [right,left] using a)
  have y : 0 ≤ t p := (h.1 p).2.2.2.2.1
  simp [recover,takeEast,takeWest,u,k,g,x,min_eq_left y]

theorem decode (h : System n C v d t) (f : ∃ S : Finset Pt, ∀ p, C p → p ∈ S)
    (pos : ∀ p, C p → 1 ≤ p.2) : Balanced n (recover v d t) := by
  obtain ⟨S,hS⟩ := f
  refine ⟨⟨S ∪ S.image right,?_⟩,?_,?_⟩
  · intro p ne
    by_cases a : C p
    · exact mem_union.mpr (Or.inl (hS _ a))
    have b : C (left p) := by by_contra b;exact ne (recover_off h a b)
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨left p,hS _ b,by simp [right,left]⟩))
  · intro p hp
    apply recover_off h
    · intro a;have := pos _ a;omega
    · intro a;have := pos _ a;change 1 ≤ p.2 at this;omega
  · intro x y hy
    obtain ⟨a,b,c⟩ := right_inverse h.1
    have eq := div_eq (recover v d t) x y
    rw [a,b,c,h.2.2 x y hy] at eq
    omega

theorem read (h : System n C v d t) (f : ∃ S : Finset Pt, ∀ p, C p → p ∈ S)
    (pos : ∀ p, C p → 1 ≤ p.2) (m : ℤ) :
    v (m,1)+d (m,1) = (c n m:ℤ) := by
  obtain ⟨a,b,_⟩ := right_inverse h.1
  rw [← boundary_count (decode h f pos)]
  have p := congrFun a (m,1)
  have q := congrFun b (m,1)
  unfold D at q
  omega

end RotorGrid
end
#print axioms RotorGrid.encode
#print axioms RotorGrid.right_inverse
#print axioms RotorGrid.decode
#print axioms RotorGrid.read
