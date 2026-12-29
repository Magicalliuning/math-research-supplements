import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Set
noncomputable section
namespace V13.Halfspace

variable {ι V : Type} [AddCommGroup V] [Module ℝ V]
def accepts (s : Finset ι) (f : ι → V →ₗ[ℝ] ℝ) (x : V) :=
  ∀ i ∈ s, f i x ≤ 0

variable {s : Finset ι} {f : ι → V →ₗ[ℝ] ℝ} {a b : V →ₗ[ℝ] ℝ}

/-- Dropping a halfspace admitting some strictly feasible point.
The other constraints need not be strict there. -/
theorem price (h : ∀ x, accepts s f x → a x ≤ 0 → b x ≤ 0)
    (strict : ∃ y, accepts s f y ∧ a y < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x, accepts s f x → b x ≤ t*a x := by
  let S : Set ℝ := {0} ∪ {q | ∃ x, accepts s f x ∧ 0 < a x ∧ q = b x / a x}
  have zero : (0:ℝ) ∈ S := Or.inl rfl
  have bound (y : V) (hy : accepts s f y) (ny : a y < 0) : ∀ q ∈ S, q ≤ b y / a y := by
    rintro _ (rfl|⟨x,hx,px,rfl⟩)
    · exact div_nonneg_of_nonpos (h y hy ny.le) ny.le
    have ok : accepts s f ((-a y) • x + (a x) • y) := by
      intro i hi
      simp only [map_add,map_smul,smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr ny.le) (hx i hi))
        (mul_nonpos_of_nonneg_of_nonpos px.le (hy i hi))
    have eq : a ((-a y) • x + (a x) • y) ≤ 0 := by
      simp only [map_add,map_smul,smul_eq_mul];exact le_of_eq (by ring)
    have ineq := h _ ok eq
    simp only [map_add,map_smul,smul_eq_mul] at ineq
    rw [le_div_iff_of_neg ny,div_mul_eq_mul_div,le_div_iff₀ px]
    linarith
  obtain ⟨y,hy,n⟩ := strict
  have bdd : BddAbove S := ⟨_,bound y hy n⟩
  refine ⟨sSup S,le_csSup bdd zero,fun x hx => ?_⟩
  rcases lt_trichotomy (a x) 0 with nx|e|px
  · exact (le_div_iff_of_neg nx).mp (csSup_le ⟨_,zero⟩ (bound x hx nx))
  · simpa only [e,mul_zero] using (h x hx e.le)
  exact (div_le_iff₀ px).mp (le_csSup bdd (Or.inr ⟨x,hx,px,rfl⟩))

theorem flatten (a : V →ₗ[ℝ] ℝ) :
    ∃ u : V, ∀ x, a (x - a x • u) = 0 := by
  by_cases h : ∃ x, a x ≠ 0
  · obtain ⟨x,hx⟩ := h
    refine ⟨(a x)⁻¹ • x,fun y => ?_⟩
    simp [map_smul,hx]
  push Not at h
  exact ⟨0,fun x => h _⟩

def represents (s : Finset ι) (f : ι → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ) :=
  ∃ w : ι → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ ∀ x, b x = ∑ i ∈ s, w i * f i x

theorem join [DecidableEq ι] {j : ι} (out : j ∉ s) (t : ℝ) (ht : 0 ≤ t)
    (w : ι → ℝ) (nn : ∀ i ∈ s, 0 ≤ w i)
    (val : ∀ x, b x = t*f j x + ∑ i ∈ s, w i*f i x) :
    represents (insert j s) f b := by
  refine ⟨Function.update w j t,?_,fun x => ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|mem
    · simpa using ht
    simpa [show i ≠ j by rintro rfl;contradiction] using nn i mem
  rw [Finset.sum_insert out,Function.update_self,val]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (show i ≠ j by rintro rfl;contradiction)]

/-- Real homogeneous Farkas alternative, including faces with no
strict witness and zero rows. No rationality or dimension restriction. -/
theorem dual (s : Finset ι) (f : ι → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (h : ∀ x, accepts s f x → b x ≤ 0) : represents s f b := by
  classical
  induction s using Finset.induction_on generalizing f b with
  | empty =>
    refine ⟨0,by simp,fun x => ?_⟩
    have neg := h (-x) (by simp [accepts])
    rw [map_neg] at neg
    rw [Finset.sum_empty]
    exact le_antisymm (h x (by simp [accepts])) (neg_nonpos.mp neg)
  | @insert j s out ih =>
    have ok (x : V) (hx : accepts s f x) (px : f j x ≤ 0) : b x ≤ 0 := by
      exact h x (by simpa [accepts] using And.intro px hx)
    by_cases strict : ∃ y, accepts s f y ∧ f j y < 0
    · obtain ⟨t,ht,bd⟩ := price ok strict
      obtain ⟨w,nn,val⟩ := ih f (b-t • f j) (fun x hx => sub_nonpos.mpr (bd x hx))
      apply join out t ht w nn
      intro x
      have eq := val x
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at eq
      linarith only [eq]
    have reverse : ∀ x, accepts s f x → (-f j) x ≤ 0 := fun x hx =>
      neg_nonpos.mpr (le_of_not_gt fun z => strict ⟨x,hx,z⟩)
    obtain ⟨q,nq,qval⟩ := ih f (-f j) reverse
    obtain ⟨u,zero⟩ := flatten (f j)
    let P := (LinearMap.id : V →ₗ[ℝ] V) - (f j).smulRight u
    obtain ⟨w,nn,val⟩ := ih (fun i => (f i).comp P) (b.comp P)
      (fun x hx => ok (P x) hx (zero x).le)
    let c := b u - ∑ i ∈ s, w i * f i u
    let k := max 0 (-c)
    have kn : 0 ≤ k := le_max_left _ _
    have tn : 0 ≤ c+k := by linarith only [show -c ≤ k from le_max_right _ _]
    apply join out (c+k) tn (fun i => w i+k*q i)
      (fun i hi => add_nonneg (nn i hi) (mul_nonneg kn (nq i hi)))
    intro x
    have eq := val x
    change b (x-f j x • u) = ∑ i ∈ s, w i * f i (x-f j x • u) at eq
    simp only [map_sub,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib] at eq
    have fac : ∑ i ∈ s, w i * (f j x*f i u) = f j x * ∑ i ∈ s, w i*f i u := by
      rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => by ring
    rw [fac] at eq
    have combine : ∑ i ∈ s, (w i+k*q i)*f i x =
        (∑ i ∈ s, w i*f i x) + k*(∑ i ∈ s, q i*f i x) := by
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    rw [combine,← qval,LinearMap.neg_apply]
    unfold c
    linarith only [eq]

end V13.Halfspace
