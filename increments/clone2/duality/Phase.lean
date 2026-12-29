import duality.Separate
import Mathlib.Analysis.Real.Sqrt

/-! The two-qubit phase flag and its occupied signed spectral weights. -/
namespace Clone2.Duality
namespace Phase
abbrev Bit := Fin 2

-- Wire order R1 R2 A1 A2 B1 B2. Count unnormalized Bell overlaps for
-- a fixed first referee bit i before multiplying the 10 column by z_i.
def aligned (i j k l : Bit) : Bit × Bit × Bit × Bit × Bit × Bit :=
  (i,j,i,j,k,l)
def left (i j k l : Bit) : Bit × Bit × Bit × Bit × Bit × Bit :=
  (i,j,i,k,j,l)
def right (i j k l : Bit) : Bit × Bit × Bit × Bit × Bit × Bit :=
  (i,j,j,k,i,l)

def count (a b : Bit → Bit × Bit × Bit × Bit × Bit × Bit) : ℕ :=
  (if a 0 = b 0 then 1 else 0) + (if a 1 = b 1 then 1 else 0)

theorem mixed : ∀ i k l p q,
    count (fun j => left i j k l) (fun j => right i j p q) =
      if (k,l) = (p,q) then 1 else 0 := by decide +kernel

theorem from_left : ∀ i k l,
    count (fun j => left i j k l) (fun j => aligned i j 0 0) =
      if (k,l) = (0,0) then 1 else 0 := by decide +kernel

theorem from_right : ∀ i k l,
    count (fun j => right i j k l) (fun j => aligned i j 0 0) =
      if i = 0 ∧ (k,l) = (0,0) then 1 else 0 := by decide +kernel

noncomputable section
abbrev Point := Set.Icc (-2:ℝ) 2

def opp (x : Point) : Point :=
  ⟨-x.val, by constructor <;> linarith [x.property.1,x.property.2]⟩

def weight (x : Point) := (5+2*x.val)/2

theorem weights (x : Point) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ 2*a = x.val ∧
      ((2+a)^2+b^2)/2 = weight x ∧ ((2-a)^2+b^2)/2 = weight (opp x) := by
  have h : 0 ≤ 1-(x.val/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr x.property.1)]
  refine ⟨x.val/2,Real.sqrt (1-(x.val/2)^2),?_⟩
  rw [Real.sq_sqrt h]
  simp only [weight,opp]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem lower (x : Point) : 1/2 ≤ weight x := by
  unfold weight
  linarith [x.property.1]

def law (x : Point) : Law Point :=
  Finsupp.single x (weight x) + Finsupp.single (opp x) (weight (opp x))

theorem occupied (x : Point) : 1/2 ≤ law x x := by
  classical
  rw [law,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_apply]
  split <;> linarith [lower x,lower (opp x)]

def inverse (s : ℝ) (x : Point) := 1/(s-x.val)

theorem schur_duality {d : ℕ} {F : Point → Vec d} (hf : coordinates F)
    {s : ℝ} (hs : 2 < s) (S : Set (Datum Point))
    (hc : Convex ℝ S) (hp : ∀ z ∈ S, positive z.1)
    (hphase : ∀ x : Point, (law x,s) ∈ S) :
    (localTest F (inverse s) S ↔ globalTest F (inverse s) S) ∧
    (globalTest F (inverse s) S ↔ quadrature F (inverse s) S) := by
  have hr : rich S := by
    refine ⟨⟨_,hphase ⟨0,by norm_num⟩⟩,hc,hp,?_⟩
    intro x
    exact ⟨_,hphase x,lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (occupied x)⟩
  exact all_degrees hf (fun x => div_nonneg zero_le_one
    (sub_nonneg.mpr (le_trans x.property.2 hs.le))) hr

end
end Phase
end Clone2.Duality
