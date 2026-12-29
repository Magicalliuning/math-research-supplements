import Plane
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
abbrev Slot := Fin 18
abbrev Coef := ℤ × ℤ × ℤ
abbrev Line := Slot → ℤ
abbrev Kern := Slot → Slot → Coef
abbrev Coord := Slot → Mat
abbrev Table := I3 → I3 → Kern
def run (u v : Mat) (c : Coef) : Mat :=
  c.1 • (u * vᴴ) + c.2.1 • (vᴴ * u) + c.2.2 • normOp u v
def ev (X : Coord) (F : Kern) : Mat := ∑ p, ∑ q, run (X p) (X q) (F p q)
def make (X : Coord) (F : Table) : Op := Matrix.of fun i j => ev X (F i.1 j.1) i.2 j.2
def line (X : Coord) (f : Line) : Mat := ∑ p, (f p) • X p
def scalar (g : Slot → ℂ) (f : Line) : ℂ := ∑ p, (f p) • g p

def kL (a b : Line) : Kern := fun p q => (a p*b q,0,0)
def kR (a b : Line) : Kern := fun p q => (0,a p*b q,0)
def kN (a b : Line) : Kern := fun p q => (0,0,a p*b q)
def flipK (F : Kern) : Kern := fun p q => F q p

theorem run_zero (x y : Mat) : run x y 0 = 0 := by simp [run]
theorem run_add (x y : Mat) (a b : Coef) :
    run x y (a+b) = run x y a + run x y b := by
  simp only [run,Prod.fst_add,Prod.snd_add,add_smul]
  abel
theorem run_smul (x y : Mat) (r : ℤ) (a : Coef) :
    run x y (r • a) = r • run x y a := by
  simp only [run,Prod.smul_fst,Prod.smul_snd,smul_add,smul_assoc]
theorem run_flip (x y : Mat) (a : Coef) :
    (run x y a)ᴴ = run y x a := by
  simp only [run,conjTranspose_add,star_trivial,conjTranspose_mul,
    conjTranspose_conjTranspose,normOp,conjTranspose_smul,conjTranspose_one,← trace_conjTranspose]

theorem ev_zero (X : Coord) : ev X 0 = 0 := by
  simp only [ev,Pi.zero_apply,run_zero,Finset.sum_const_zero]
theorem ev_add (X : Coord) (A B : Kern) :
    ev X (A+B) = ev X A + ev X B := by
  simp only [ev,Pi.add_apply,run_add,Finset.sum_add_distrib]
theorem ev_sub (X : Coord) (A B : Kern) :
    ev X (A-B) = ev X A - ev X B := by
  apply eq_sub_of_add_eq
  rw [← ev_add,sub_add_cancel]
theorem ev_smul (X : Coord) (r : ℤ) (A : Kern) :
    ev X (r • A) = r • ev X A := by
  simp only [ev,Pi.smul_apply,run_smul,Finset.smul_sum]
theorem ev_flip (X : Coord) (A : Kern) :
    ev X (flipK A) = (ev X A)ᴴ := by
  simp only [ev,flipK,conjTranspose_sum,run_flip]
  rw [Finset.sum_comm]
theorem ev_neg (X : Coord) (A : Kern) :
    ev X (-A) = -ev X A := by rw [← zero_sub,ev_sub,ev_zero,zero_sub]
theorem ev_sum {α : Type} (X : Coord) (s : Finset α) (f : α → Kern) :
    ev X (∑ i ∈ s, f i) = ∑ i ∈ s, ev X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,ev_add,ih,Finset.sum_insert hi]
theorem make_add (X : Coord) (A B : Table) :
    make X (A+B) = make X A + make X B := by
  ext i j
  simp only [make,of_apply,Pi.add_apply,ev_add,Matrix.add_apply]
theorem make_smul (X : Coord) (r : ℤ) (A : Table) :
    make X (r • A) = (r:ℝ) • make X A := by
  ext i j
  simp only [make,of_apply,Pi.smul_apply,ev_smul,Matrix.smul_apply,
    Int.cast_smul_eq_zsmul]
theorem make_sum {α : Type} (X : Coord) (s : Finset α) (f : α → Table) :
    make X (∑ i ∈ s, f i) = ∑ i ∈ s, make X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [make,ev_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,make_add,ih,Finset.sum_insert hi]

theorem ev_l (X : Coord) (a b : Line) : ev X (kL a b) = line X a * (line X b)ᴴ := by
  unfold ev line
  rw [conjTranspose_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,run,kL,zero_smul,add_zero,conjTranspose_zsmul,Matrix.smul_mul,
      Matrix.mul_smul,mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
theorem ev_r (X : Coord) (a b : Line) : ev X (kR a b) = (line X b)ᴴ * line X a := by
  unfold ev line
  rw [conjTranspose_sum,Matrix.mul_sum]
  simp only [Matrix.sum_mul,run,kR,zero_smul,zero_add,add_zero,conjTranspose_zsmul,
    Matrix.mul_smul,Matrix.smul_mul,mul_smul,Finset.smul_sum]
theorem ev_n (X : Coord) (a b : Line) : ev X (kN a b) = normOp (line X a) (line X b) := by
  rw [normOp,← ev_l]
  simp only [ev,run,kN,kL,zero_smul,zero_add,add_zero,normOp,trace_sum,trace_smul,
    Finset.sum_smul,smul_assoc]

def ValidX (X : Coord) : Prop :=
  (∀ p : Slot, p.val < 10 → ∃ z : ℂ, X p = z • (1:Mat)) ∧
  (∀ p : Slot, 10 ≤ p.val → (X p).trace = 0)
def PureLine (f : Line) : Prop := ∀ p : Slot, 10 ≤ p.val → f p = 0
def MixLine (f : Line) : Prop := ∀ p : Slot, p.val < 10 → f p = 0

theorem pure_scalars {X : Coord} (hv : ValidX X) :
    ∃ g : Slot → ℂ, ∀ f : Line, PureLine f → line X f = scalar g f • (1:Mat) := by
  classical
  have hc : ∀ p : Slot, ∃ z : ℂ, p.val < 10 → X p = z • (1:Mat) := by
    intro p
    by_cases h : p.val < 10
    · obtain ⟨z,e⟩ := hv.1 p h
      exact ⟨z,fun _ => e⟩
    · exact ⟨0,fun hp => (h hp).elim⟩
  choose g hg using hc
  refine ⟨g,fun f hf => ?_⟩
  rw [line,scalar,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.val < 10
  · rw [hg p h,smul_assoc]
  · rw [hf p (by omega),zero_smul,zero_smul,zero_smul]
theorem zero_trace {X : Coord} (hv : ValidX X) {f : Line} (hf : MixLine f) :
    (line X f).trace = 0 := by
  rw [line,trace_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [trace_smul]
  by_cases h : p.val < 10
  · rw [hf p h,zero_smul]
  · rw [hv.2 p (by omega),smul_zero]
end
end Wave.Cube
#print axioms Wave.Cube.ev_n

