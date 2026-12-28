import Mathlib

/- Degree-truncated moment functionals and the sphere. Works with any
   finite number of real coordinates; does not construct a functional. -/
namespace Ququint
open Finset
variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- A word of real coordinates. We use length as a degree bound. -/
def word (x : ι → A) (l : List ι) : A := (l.map x).prod

variable (L : A →ₗ[ℝ] ℝ)
theorem orthogonal (a b : A) (hn : L (a^2) = 0)
    (hp : ∀ t : ℝ, 0 ≤ L ((t • a + b)^2)) : L (a*b) = 0 := by
  have h (t : ℝ) : 0 ≤ 2*t*L (a*b) + L (b^2) := by
    have he : (t • a + b)^2 = t • (t • (a^2)) + (2:ℝ) • (t • (a*b)) + b^2 := by
      simp only [Algebra.smul_def, map_ofNat]; ring
    specialize hp t
    rw [he, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hn] at hp
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_assoc] using hp
  by_contra hne
  specialize h (-(L (b^2)+1)/(2*L (a*b)))
  have he : 2*(-(L (b^2)+1)/(2*L (a*b)))*L (a*b) = -(L (b^2)+1) := by
    field_simp
  linarith

variable (x : ι → A) (g : A) (d k : ℕ)

/-- Only the sphere and square-positivity instances used in the proof.
    d bounds multiplier length after degree scaling up from g to the half order.
    k is the half order itself. -/
structure SphereTests : Prop where
  null : L (g^2) = 0
  sphere : ∀ l : List ι, l.length < d →
      L ((∑ i, (x i)^2) * (g*word x l)^2) = L ((g*word x l)^2)
  square : ∀ l : List ι, l.length ≤ d → 0 ≤ L ((g*word x l)^2)
  pencil : ∀ l m : List ι, l.length ≤ d → m.length ≤ k →
      ∀ t : ℝ, 0 ≤ L ((t • (g*word x l) + word x m)^2)

variable {L x g d k}
theorem propagate (H : SphereTests L x g d k) (l : List ι) (h : l.length ≤ d) :
    L ((g*word x l)^2) = 0 := by
  induction l with
  | nil => simpa [word] using H.null
  | cons i l ih =>
    simp only [List.length_cons] at h
    have hs := H.sphere l (by omega)
    rw [ih (by omega), sum_mul, map_sum] at hs
    have eq (j : ι) : (x j)^2 * (g*word x l)^2 = (g*word x (j::l))^2 := by
      simp [word]; ring
    have hn (j : ι) (_ : j ∈ (univ : Finset ι)) : 0 ≤ L ((x j)^2 * (g*word x l)^2) := by
      rw [eq]
      exact H.square _ (by simpa only [List.length_cons] using h)
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp hs i (mem_univ i)
    rwa [eq] at hz

theorem all_words (H : SphereTests L x g d k) (l : List ι) (h : l.length ≤ d+k) :
    L (g*word x l) = 0 := by
  have hl := List.length_take_le d l
  have hr : (l.drop d).length ≤ k := by rw [List.length_drop]; omega
  have he : word x l = word x (l.take d) * word x (l.drop d) := by
    unfold word
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  rw [he, ← mul_assoc]
  exact orthogonal L _ _ (propagate H _ hl) (H.pencil _ _ hl hr)

/-- The degree-twelve case: every quartic with zero second moment is
    invisible against every linear combination of words through degree eight. -/
theorem all_multipliers (H : SphereTests L x g 2 6) {β : Type*} (s : Finset β)
    (w : β → List ι) (a : β → ℝ) (hw : ∀ i ∈ s, (w i).length ≤ 8) :
    L (g*(∑ i ∈ s, a i • word x (w i))) = 0 := by
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro i hi
  rw [mul_smul_comm, map_smul, all_words H _ (hw i hi), smul_zero]

theorem strict_thresholds : (1/13 : ℝ) < 49/625 ∧
    (3:ℝ)/13-2/13^2 < 3481/15625 ∧
    (797524790400:ℚ) / 10367822275200 = 1/13 := by norm_num

#print axioms orthogonal
#print axioms propagate
#print axioms all_words
#print axioms all_multipliers
#print axioms strict_thresholds
end Ququint
