import MonoCheck
/-!
# The exact interior difference of repeated rotor patterns
Liuning Peng (Magicalliuning), with OpenAI Codex, GPT-6.
-/

noncomputable section
namespace RotorBlock
open OMA.S_oeis_a402155 RotorCycles RotorTrace Finset

/-- Difference of total departures in two length-h blocks. -/
def turns4 (a b h : ℕ) (p : Point) : ℤ :=
  realTable (a+h) p - realTable a p - (realTable (b+h) p-realTable b p)

/-- d=3,2,1,0 is the additive offset for south, east, north, west respectively. -/
def directed (a b h : ℕ) (p : Point) (d : ℤ) : ℤ :=
  (realTable (a+h) p+d)/4 - (realTable a p+d)/4 -
  ((realTable (b+h) p+d)/4 - (realTable b p+d)/4)

lemma complete_difference {F : Finset Point} {a b h : ℕ} (e : both F a b h)
    {v : Point} (hv : v ∈ F) (d : ℤ) : 4*directed a b h v d = turns4 a b h v := by
  have r := real_match e.1 v hv
  have t := real_match e.2 v hv
  unfold turns4 directed
  have id (x y : ℤ) (k : x%4=y%4) : 4*((x+d)/4-(y+d)/4) = x-y := by omega
  linarith only [id _ _ r,id _ _ t]

lemma bottom_difference (a b h : ℕ) (x : ℤ) :
    directed a b h (x,1) 3 = count a h x - count b h x := by
  unfold directed count
  rw [boundary_count (actual _) x,boundary_count (actual _) x,
    boundary_count (actual _) x,boundary_count (actual _) x]

lemma no_restart (a b h : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    turns4 a b h (x,y) =
      directed a b h (x,y+1) 3 + directed a b h (x-1,y) 2 +
      directed a b h (x,y-1) 1 + directed a b h (x+1,y) 0 := by
  unfold turns4
  rw [(actual (a+h)).2.2 x y hy,(actual a).2.2 x y hy,
    (actual (b+h)).2.2 x y hy,(actual b).2.2 x y hy]
  simp only [ZA,directed,add_zero,injection,Nat.cast_add]
  split_ifs <;> ring

def box (R : ℕ) : Finset Point :=
  Icc (-(R:ℤ)) R ×ˢ Icc 0 ((R:ℤ)+1)

def wide (R : ℕ) (F : Finset Point) : Prop :=
  box R ⊆ F ∧ translates (Icc (-(R:ℤ)) R) F

theorem enlarge (R : ℕ) (E : Finset Point) :
    ∃ F, E ⊆ F ∧ wide R F := by
  obtain ⟨G,hG⟩ := finite_translation (Icc (-(R:ℤ)) R)
  refine ⟨E ∪ box R ∪ G,?_,?_,?_⟩
  · intro v hv; simp [hv]
  · intro v hv; simp [hv]
  · exact fun a b h e => hG a b h (both_of_subset subset_union_right e)

def shift (a b h : ℕ) : ℤ := count a h 0 - count b h 0

theorem tilt {R : ℕ} {F : Finset Point} (g : wide R F) {a b h : ℕ} (e : both F a b h)
    (y : ℕ) (x : ℤ) (limit : |x|+y ≤ (R:ℤ)+1) :
    turns4 a b h (x,y) = 4 * shift a b h * y := by
  induction y using Nat.twoStepInduction generalizing x with
  | zero =>
    have ground (n : ℕ) : realTable n (x,0)=0 := (actual n).2.1 (x,0) le_rfl
    simp [turns4,ground]
  | one =>
    have u : -(R:ℤ) ≤ x ∧ x ≤ R := abs_le.mp (by omega : |x| ≤ (R:ℤ))
    have hv : (x,1) ∈ F := g.1 (mem_product.mpr ⟨mem_Icc.mpr u,mem_Icc.mpr (by omega)⟩)
    rw [Nat.cast_one, ← complete_difference e hv 3,bottom_difference,
       g.2 a b h e x (mem_Icc.mpr u),mul_one]
    rfl
  | more y ih jh =>
    have xx := abs_le.mp (show |x| ≤ (R:ℤ)-y-1 by omega)
    have sites (i j : ℤ) (il : x-1 ≤ i) (ir : i ≤ x+1)
        (jl : (y:ℤ) ≤ j) (jr : j ≤ y+2) : (i,j) ∈ F := by
      apply g.1
      simp only [box,mem_product,mem_Icc]
      omega
    have law := no_restart a b h x (y+1) (by omega)
    rw [show (y:ℤ)+1+1=↑(y+2:ℕ) by omega,show (y:ℤ)+1-1=↑y by omega,
       show (y:ℤ)+1=↑(y+1:ℕ) by omega] at law
    have p := complete_difference e (sites x (y+2:ℕ) (by omega) (by omega) (by omega) (by omega)) 3
    have l := complete_difference e (sites (x-1) (y+1:ℕ) (by omega) (by omega) (by omega) (by omega)) 2
    have d := complete_difference e (sites x y (by omega) (by omega) (by omega) (by omega)) 1
    have r := complete_difference e (sites (x+1) (y+1:ℕ) (by omega) (by omega) (by omega) (by omega)) 0
    have left := jh (x-1) (by rw [← le_sub_iff_add_le,abs_le];omega)
    have right := jh (x+1) (by rw [← le_sub_iff_add_le,abs_le];omega)
    have down := ih x (by omega)
    have cur := jh x (by omega)
    push_cast at *
    linarith only [law,p,l,d,r,left,right,down,cur]

theorem edge_tilt {R : ℕ} {F : Finset Point} (g : wide R F)
    {a b h : ℕ} (e : both F a b h) (y : ℕ) (x : ℤ) (d : ℤ)
    (hy : 1 ≤ y) (limit : |x|+y ≤ (R:ℤ)+1) :
    directed a b h (x,y) d = shift a b h*y := by
  have u : -(R:ℤ) ≤ x ∧ x ≤ R := abs_le.mp (by omega : |x| ≤ (R:ℤ))
  have m : (x,(y:ℤ)) ∈ F := g.1 (mem_product.mpr
    ⟨mem_Icc.mpr u,mem_Icc.mpr (by have := abs_nonneg x;omega)⟩)
  linarith only [complete_difference e m d,tilt g e _ _ limit]

end RotorBlock
end
#print axioms RotorBlock.tilt
#print axioms RotorBlock.edge_tilt
