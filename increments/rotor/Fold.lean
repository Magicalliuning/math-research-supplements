import Optimal

/-!
Two sheets of the actual current, with the seam retained.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
Motivation: the single-sheet comparison and seam warning in Ho2ru's
Left to Solve board note 2744167.
-/
noncomputable section
namespace RotorFold
open RotorDual OMA.S_oeis_a402155

abbrev Board := ℤ → ℤ → ℤ

def H (f : Board) (i j : ℤ) := f i j - f (i+1) j
def V (f : Board) (i j : ℤ) := f i j - f i (j-1)

def FiniteBoard (f : Board) : Prop :=
  (∀ i : ℤ, 0 ≤ i → f i (-1) = 0) ∧
  ∃ L : ℤ, ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → (L ≤ i ∨ L ≤ j) → f i j = 0

def Weak (f : Board) : Prop := FiniteBoard f ∧
  ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
    |H f i j + H f j i| ≤ 2 ∧ |V f i j - V f j i| ≤ 2

def source (n : ℕ) (i j : ℤ) : ℤ := if i=0 ∧ j=0 then n else 0
def Pair (n : ℕ) (p q : Board) : Prop := FiniteBoard p ∧ FiniteBoard q ∧
  ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
    |H p i j - H q j i| ≤ 1 ∧
    0 ≤ source n i j - V p i j - V q j i ∧ source n i j - V p i j - V q j i ≤ 2

def sheets (u : Pt → ℤ) (i j : ℤ) := u (i,j+1) + u (-i-1,j+1)
def cutStream (R : ℤ) (n : ℕ) (p : Pt) :=
  if p ∈ faces R then canonical R n p else 0
def conjugate (R : ℤ) (n : ℕ) (i j : ℤ) :=
  cutStream R n (-j-2,i) - cutStream R n (j,i)

variable {n : ℕ} {R : ℤ} {u : Pt → ℤ}

lemma global_diff (b : Fits R n) {e : Edge} (h : 0 ≤ e.2.2) :
    diff (cutStream R n) e = flow n e - baseCurrent n e := by
  obtain ⟨van,rel⟩ := baseline b
  by_cases he : e ∈ edges R
  · obtain ⟨a,c⟩ := ends he
    rw [← rel _ he]
    simp [diff,cutStream,a,c]
  have zero : flow n e = 0 := outside (fits_support b) he
  have nd : e ≠ direct := fun h => he (h ▸ direct_mem (le_trans (by decide) b.1))
  rw [zero,baseCurrent,if_neg nd,sub_zero,diff]
  have nil (p : Pt) (hp : ¬(p.1 > -R ∧ p.1 < R ∧ 0 ≤ p.2 ∧ p.2 < R)) :
      cutStream R n p = 0 := by
    unfold cutStream
    split
    · rename_i m
      apply van _ m
      simp only [faces,Finset.mem_product,Finset.mem_Icc] at m
      omega
    · rfl
  rcases e with ⟨a,x,y⟩
  cases a <;> simp [edges,hedges,vedges] at he <;>
    rw [nil _ (by simp only [edgeTip];dsimp only at h;omega),
      nil _ (by dsimp only at h ⊢;omega),sub_zero]

lemma fin_sheets (hu : Compact u) : FiniteBoard (sheets u) := by
  obtain ⟨B,h⟩ := hu
  constructor
  · intro i _
    simp [sheets,h _ (by simp [verts] : (i,(0:ℤ)) ∉ verts B),
      h _ (by simp [verts] : (-i-1,(0:ℤ)) ∉ verts B)]
  · refine ⟨B+2,fun i j _ _ hi => ?_⟩
    rw [sheets,h _ (by simp [verts];omega),h _ (by simp [verts];omega),add_zero]

lemma fin_stream (R : ℤ) (n : ℕ) : FiniteBoard (conjugate R n) := by
  constructor
  · intro i _
    norm_num [conjugate]
  · refine ⟨R+2,fun i j _ _ hi => ?_⟩
    have a : (-j-2,i) ∉ faces R := by simp [faces];omega
    have b : (j,i) ∉ faces R := by simp [faces];omega
    simp [conjugate,cutStream,a,b]

lemma h_current (b : Fits R n) (i j : ℤ) (hj : 0 ≤ j) :
    H (conjugate R n) j i = flow n (false,i,j) - flow n (false,-i-2,j) := by
  have edge (x : ℤ) : cutStream R n (x,j+1) - cutStream R n (x,j) = flow n (false,x,j) := by
    simpa only [diff,edgeTip,baseCurrent,direct,Prod.mk.injEq,Bool.false_eq_true,
      false_and,if_false,sub_zero] using global_diff b (e:=(false,x,j)) hj
  rw [H,conjugate,conjugate,← edge,← edge]
  ring

lemma v_current (b : Fits R n) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    source n i j - V (conjugate R n) j i =
    flow n (true,i-1,j) + flow n (true,-i-2,j) := by
  have a := global_diff b (e:=(true,i-1,j)) hj
  have c := global_diff b (e:=(true,-i-2,j)) hj
  have s : baseCurrent n (true,i-1,j) = source n i j := by
    simp [source,baseCurrent,direct,show i-1 = -1 ↔ i=0 by omega]
  have t : baseCurrent n (true,-i-2,j) = 0 := by
    simp [baseCurrent,direct,show -i-2 ≠ -1 by omega]
  rw [s,diff] at a
  rw [t,diff] at c
  simp only [V,conjugate,edgeTip,sub_add_cancel,show -(i-1)-2 = -i-1 by omega,
    show -i-2+1 = -i-1 by omega] at a c ⊢
  omega

/-- The two half-planes give a coupled system with no unrecorded seam term. -/
theorem actual_pair (b : Fits R n) (hu : best n u) :
    Pair n (sheets u) (conjugate R n) := by
  refine ⟨fin_sheets hu.1,fin_stream _ _,fun i j hi hj => ?_⟩
  have cal := (best_iff.mp hu).2
  have a := cal (false,i,j)
  have c := cal (false,-i-2,j)
  have s := cal (true,i-1,j)
  have t := cal (true,-i-2,j)
  have v := v_current b i j hi hj
  rw [h_current b i j hj]
  simp only [H,V,sheets,grad,if_true,Bool.false_eq_true,if_false,
    sub_add_cancel,show -i-2+1 = -i-1 by omega,show -(i+1)-1 = -i-2 by omega] at a c s t ⊢
  unfold V at v
  rw [abs_le]
  omega

theorem forget {p q : Board} (h : Pair n p q) : Weak (p-q) := by
  obtain ⟨⟨ap,A,a⟩,⟨bq,B,b⟩,c⟩ := h
  refine ⟨⟨fun i hi => by simp [ap i hi,bq i hi],max A B,?_⟩,?_⟩
  · intro i j hi hj w
    simp [a i j hi hj (by omega),b i j hi hj (by omega)]
  · intro i j hi hj
    have x := c i j hi hj
    have y := c j i hj hi
    have e : source n j i = source n i j := by simp only [source,and_comm]
    rw [e] at y
    simp only [H,V,Pi.sub_apply,abs_le] at x y ⊢
    omega

set_option maxHeartbeats 1400000 in
theorem seam (b : Fits R n) (hu : best n u) :
    let a := (sheets u - conjugate R n) 0 0
    let e := 2*((c n 0:ℤ) + c n (-1)) - n
    0 ≤ e-a ∧ e-a ≤ 2 := by
  have t := v_current b 0 0 le_rfl le_rfl
  have a := read_all hu 0
  have c' := read_all hu (-1)
  have q := (fin_stream R n).1 0 le_rfl
  have f := floor_flow n (-1)
  have g := floor_flow n 0
  have eq : -(0:ℤ)-2 = -1-1 := by decide
  rw [eq,f,g,V,zero_sub,q,source,if_pos ⟨rfl,rfl⟩] at t
  change 0 ≤ 2*((c n 0:ℤ)+c n (-1))-n -
    (u (0,1)+u (-1,1)-conjugate R n 0 0) ∧
    2*((c n 0:ℤ)+c n (-1))-n-(u (0,1)+u (-1,1)-conjugate R n 0 0) ≤ 2
  omega

end RotorFold
end
#print axioms RotorFold.actual_pair
#print axioms RotorFold.forget
#print axioms RotorFold.seam
