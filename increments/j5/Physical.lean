import Hildebrand
import JointLimit
import EffectSpectra
/-! The density-matrix version of the problem. The partial transpose
is on the first factor. The premise and conclusion quantify over every
complex global unitary. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace Qutrit
open Wick

def Density (A : Op) : Prop := A.PosSemidef ∧ Matrix.trace A = 1

def EveryOrientation (A : Op) (P : Op → Prop) : Prop :=
  ∀ V : Op, Vᴴ * V = 1 → V * Vᴴ = 1 → P (V * A * Vᴴ)

def AbsolutePPT (A : Op) : Prop := EveryOrientation A (fun M => (revA M).PosSemidef)
def AbsoluteSep (A : Op) : Prop := EveryOrientation A Sep

def PhysicalProblem : Prop := ∀ A : Op, Density A → (AbsolutePPT A ↔ AbsoluteSep A)

theorem orbit_density {U : Frame} (hu : Unitary U) {x : Spec}
    (hn : ∀ i, 0 ≤ x i) (ht : total x = 1) : Density (orbit U x) := by
  refine ⟨?_,by rw [orbit_trace hu,ht,Complex.ofReal_one]⟩
  have hd : (diagonal (fun i => (x i : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hn i
  exact hd.mul_mul_conjTranspose_same _

theorem every_orbit {U : Frame} (hu : Unitary U) (x : Spec) (P : Op → Prop) :
    EveryOrientation (orbit U x) P ↔ ∀ V : Frame, Unitary V → P (orbit V x) := by
  constructor
  · intro h V hv
    let G := V * Uᴴ
    have hG : Gᴴ * G = 1 := by
      unfold G
      rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᴴ,hv.1,Matrix.one_mul,hu.2]
    have hG' : G * Gᴴ = 1 := by
      unfold G
      rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ,hu.1,Matrix.one_mul,hv.2]
    have he : G*U = V := by unfold G; rw [Matrix.mul_assoc,hu.1,Matrix.mul_one]
    have heq : G * orbit U x * Gᴴ = orbit V x := by
      rw [orbit,orbit,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc _ Uᴴ,
        ← conjTranspose_mul,he]
    exact heq ▸ h G hG hG'
  · intro h G hG hG'
    have hv : Unitary (G*U) := by
      constructor
      · rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ,hG,Matrix.one_mul,hu.1]
      · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu.2,Matrix.one_mul,hG']
    have he : G * orbit U x * Gᴴ = orbit (G*U) x := by
      simp only [orbit,conjTranspose_mul,Matrix.mul_assoc]
    rw [he]; exact h _ hv

theorem test_on_orbit {U : Frame} (hu : Unitary U) (x : Spec) :
    AbsolutePPT (orbit U x) ↔ APPT x :=
  every_orbit hu x _

theorem sep_on_orbit {U : Frame} (hu : Unitary U) (x : Spec) :
    AbsoluteSep (orbit U x) ↔ ASep x :=
  every_orbit hu x _

theorem spectrum_of_density {A : Op} (h : Density A) :
    ∃ (V : Frame) (x : Spec), Unitary V ∧ Antitone x ∧ (∀ i, 0 ≤ x i) ∧
      total x = 1 ∧ A = orbit V x := by
  obtain ⟨U,w,hu,ho,he⟩ := decompose h.1.isHermitian
  let σ := Fin.revPerm (n:=9)
  let x := w ∘ σ
  let V := U.submatrix id σ
  have hv := hu.reorder σ
  have ha : A = orbit V x := he.trans (reordered_orbit U w σ).symm
  refine ⟨V,x,hv,fun i j hij => ho ?_,?_,?_,ha⟩
  · change Fin.rev j ≤ Fin.rev i
    exact Fin.rev_le_rev.mpr hij
  · intro i
    have hp := h.1.conjTranspose_mul_mul_same V
    rw [ha,orbit,← Matrix.mul_assoc,← Matrix.mul_assoc, hv.1,Matrix.one_mul,
      Matrix.mul_assoc,hv.1,Matrix.mul_one] at hp
    have hi := posSemidef_diagonal_iff.mp hp i
    exact_mod_cast hi
  · have ht := h.2
    rw [ha,orbit_trace hv] at ht
    exact_mod_cast ht

theorem physical_iff : PhysicalProblem ↔ Problem := by
  rw [orbit_equivalence]
  constructor
  · intro h x ho hn ht
    obtain ⟨V,_,hv,_⟩ := decompose (isHermitian_one (n:=Ix) (α:=ℂ))
    have he := h _ (orbit_density hv hn ht)
    rwa [test_on_orbit hv,sep_on_orbit hv] at he
  · intro h A ha
    obtain ⟨V,x,hv,ho,hn,ht,rfl⟩ := spectrum_of_density ha
    rw [test_on_orbit hv,sep_on_orbit hv]
    exact h x ho hn ht

theorem physical_grid :
    (¬ PhysicalProblem) ↔ ∃ V w x, GridContact V w x := by
  rw [physical_iff,grid_contact_iff]

theorem physical_eight :
    PhysicalProblem ↔ ∀ x : Spec, Feasible x → Eight x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → (∑ i, w i) = 1 →
      Block V w → 0 ≤ ∑ i, x i * w i := by
  rw [physical_iff,spectral_eight]

#check physical_grid
#print axioms physical_iff
#print axioms physical_grid
#print axioms physical_eight
end Qutrit
