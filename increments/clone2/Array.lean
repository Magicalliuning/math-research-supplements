import Fidelity

/-! Exact compression of the three-measurement array for the two-copy cloning game.
See Nazeeh Abdul-Hadi, *Fixing one player in the two-copy quantum cloning game*,
Section 6 (the section entitled "A formulation with three measurements").
The matrix convention for a local rotation on the right is its transpose.
-/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder

abbrev Label := Fin 4
abbrev Cell := Label × Label
abbrev Op (H : Type) := Matrix H H ℂ

variable {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

/-- Effect lists. The comparison itself works even without any relations on these operators. -/
structure Tests (H : Type) where
  joint : Cell → Op H
  row : Label → Op H
  col : Label → Op H

structure Rotations (K : Type) [Fintype K] [DecidableEq K] where
  globalU : Cell → Op K
  rowU : Cell → Op K
  colU : Cell → Op K
  gUnit : ∀ x, globalU x ∈ unitaryGroup K ℂ
  rUnit : ∀ x, rowU x ∈ unitaryGroup K ℂ
  cUnit : ∀ x, colU x ∈ unitaryGroup K ℂ

def marg (X : Cell → Matrix H K ℂ) (x : Cell) : Op H := X x * (X x)ᴴ

def weight (R : Cell → Op H) : ℝ := ∑ x, (R x).trace.re

def jointScore (T : Tests H) (R : Cell → Op H) : ℝ :=
  ∑ x, (T.joint x * R x * (T.joint x)ᴴ).trace.re

def score (T : Tests H) (X : Cell → Matrix H K ℂ) (U : Rotations K) : ℝ :=
  (∑ x, mass (T.joint x * X x)) +
  mass (∑ x, X x * U.globalU x) / 16 +
  (∑ i, mass (∑ j, T.row i * (X (i,j) * U.rowU (i,j)))) / 4 +
  (∑ j, mass (∑ i, T.col j * (X (i,j) * U.colU (i,j)))) / 4

/-- One positive square factor for each of the nine sums. -/
structure Factors (H : Type) where
  whole : Op H
  row : Label → Op H
  col : Label → Op H

def Factors.positive (A : Factors H) : Prop :=
  A.whole.PosSemidef ∧ (∀ i, (A.row i).PosSemidef) ∧ (∀ j, (A.col j).PosSemidef)

def value (T : Tests H) (R : Cell → Op H) (A : Factors H) : ℝ :=
  jointScore T R +
  benefit 1 A.whole R / 16 +
  (∑ i, benefit (T.row i) (A.row i) (fun j => R (i,j))) / 4 +
  (∑ j, benefit (T.col j) (A.col j) (fun i => R (i,j))) / 4

omit [DecidableEq H] [DecidableEq K] in
theorem joint_eq (T : Tests H) (X : Cell → Matrix H K ℂ) :
    jointScore T (marg X) = ∑ x, mass (T.joint x * X x) := by
  simp only [jointScore, marg, mass, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype H] [DecidableEq H] in
theorem marg_right (X : Matrix H K ℂ) (U : Op K) (hu : U ∈ unitaryGroup K ℂ) :
    X * U * (X * U)ᴴ = X * Xᴴ := by
  have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X U, h, Matrix.mul_one]

theorem to_positive (T : Tests H) (X : Cell → Matrix H K ℂ) (U : Rotations K) :
    ∃ A : Factors H, A.positive ∧ score T X U ≤ value T (marg X) A := by
  obtain ⟨a, ha, h⟩ := upper_list (1 : Op H) (fun x => X x * U.globalU x)
  choose b hb hr using fun i => upper_list (T.row i) (fun j => X (i,j) * U.rowU (i,j))
  choose c hc hs using fun j => upper_list (T.col j) (fun i => X (i,j) * U.colU (i,j))
  refine ⟨⟨a,b,c⟩, ⟨ha,hb,hc⟩, ?_⟩
  simp only [score, value, joint_eq, marg]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [Matrix.one_mul, fun x => marg_right (X x) (U.globalU x) (U.gUnit x)] at h
    exact h
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    simpa only [fun x => marg_right (X x) (U.rowU x) (U.rUnit x)] using hr i
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro j _
    simpa only [fun x => marg_right (X x) (U.colU x) (U.cUnit x)] using hs j

/-- A single canonical list works for every choice of the nine factors.
All rotations act on a space of dimension exactly that of H. -/
theorem from_positive (T : Tests H) (R : Cell → Op H) (hR : ∀ x, (R x).PosSemidef)
    (A : Factors H) :
    ∃ U : Rotations H, value T R A ≤ score T (fun x => root (R x)) U := by
  let X := fun x => root (R x)
  have he (x) : X x * (X x)ᴴ = R x := root_gram (hR x)
  have hm : marg X = R := funext he
  obtain ⟨u, hu, h⟩ := lower_list 1 A.whole X
  choose v hv hr using fun i => lower_list (T.row i) (A.row i) (fun j => X (i,j))
  choose w hw hs using fun j => lower_list (T.col j) (A.col j) (fun i => X (i,j))
  let U : Rotations H := ⟨u, fun x => v x.1 x.2, fun x => w x.2 x.1, hu,
    fun x => hv x.1 x.2, fun x => hw x.2 x.1⟩
  refine ⟨U, ?_⟩
  change value T R A ≤ score T X U
  simp only [score, value, ← joint_eq, hm, U]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [Matrix.one_mul, he] using h
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun i _ => by simpa only [he] using hr i
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun j _ => by simpa only [he] using hs j

theorem compress (T : Tests H) (X : Cell → Matrix H K ℂ) (U : Rotations K) :
    ∃ V : Rotations H, score T X U ≤ score T (fun x => root (marg X x)) V := by
  obtain ⟨A, _, ha⟩ := to_positive T X U
  obtain ⟨V, hv⟩ := from_positive T (marg X) (fun x => posSemidef_self_mul_conjTranspose _) A
  exact ⟨V, ha.trans hv⟩

/-- All right dimensions and all strategies, at fixed left operators. -/
def unrestricted (T : Tests H) (t : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (X : Cell → Matrix H K ℂ) (U : Rotations K),
    weight (marg X) = 1 → score T X U ≤ t

/-- The unitary-free test uses just positive square matrices on H. -/
def positiveTest (T : Tests H) (t : ℝ) : Prop :=
  ∀ (R : Cell → Op H) (A : Factors H), (∀ x, (R x).PosSemidef) → weight R = 1 →
    A.positive → value T R A ≤ t

theorem criterion (T : Tests H) (t : ℝ) : unrestricted T t ↔ positiveTest T t := by
  constructor
  · intro h R A hr hw _
    obtain ⟨U, hu⟩ := from_positive T R hr A
    have hm : marg (fun x => root (R x)) = R := funext fun x => root_gram (hr x)
    exact hu.trans (h H _ U (hm.symm ▸ hw : weight (marg (fun x => root (R x))) = 1))
  · intro h K _ _ X U hw
    obtain ⟨A, hp, hu⟩ := to_positive T X U
    exact hu.trans (h (marg X) A (fun x => posSemidef_self_mul_conjTranspose _) hw hp)

theorem square_criterion (T : Tests H) (t : ℝ) :
    unrestricted T t ↔
      ∀ (R : Cell → Op H) (U : Rotations H), (∀ x, (R x).PosSemidef) →
        weight R = 1 → score T (fun x => root (R x)) U ≤ t := by
  constructor
  · intro h R U hr hw
    have hm : marg (fun x => root (R x)) = R := funext fun x => root_gram (hr x)
    apply h H
    rw [hm, hw]
  · intro h K _ _ X U hw
    obtain ⟨V, hv⟩ := compress T X U
    exact hv.trans (h (marg X) V (fun x => posSemidef_self_mul_conjTranspose _) hw)

end Clone2
