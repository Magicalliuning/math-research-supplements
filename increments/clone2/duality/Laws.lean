import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite spectral laws and a test on occupied points only. -/
noncomputable section
namespace Clone2.Duality
open Set

abbrev Law (X : Type*) := X →₀ ℝ
abbrev Datum (X : Type*) := Law X × ℝ
abbrev Vec (d : ℕ) := Fin d → ℝ

variable {X : Type*} {d : ℕ}

def positive (μ : Law X) := ∀ x, 0 ≤ μ x

def rich (S : Set (Datum X)) : Prop :=
  S.Nonempty ∧ Convex ℝ S ∧ (∀ z ∈ S, positive z.1) ∧
  ∀ x, ∃ z ∈ S, 0 < z.1 x

abbrev lin {E : Type*} [AddCommGroup E] [Module ℝ E] (v : X → E) :=
  Finsupp.linearCombination ℝ v

def localTest (F : X → Vec d) (g : X → ℝ) (S : Set (Datum X)) : Prop :=
  ∀ z ∈ S, ∃ p : Vec d →ₗ[ℝ] ℝ,
    (∀ x ∈ z.1.support, g x ≤ p (F x)) ∧ p (lin F z.1) ≤ z.2

def globalTest (F : X → Vec d) (g : X → ℝ) (S : Set (Datum X)) : Prop :=
  ∃ p : Vec d →ₗ[ℝ] ℝ, (∀ x, g x ≤ p (F x)) ∧ ∀ z ∈ S, p (lin F z.1) ≤ z.2

def quadrature (F : X → Vec d) (g : X → ℝ) (S : Set (Datum X)) : Prop :=
  ∀ z ∈ S, ∀ ν : Law X, positive ν → lin F ν = lin F z.1 → lin g ν ≤ z.2

theorem positive.mix {μ ν : Law X} (hμ : positive μ) (hν : positive ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : positive (a • μ + b • ν) := by
  intro x
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hμ x)) (mul_nonneg hb (hν x))

theorem on_support {F : X → Vec d} {g : X → ℝ} {p : Vec d →ₗ[ℝ] ℝ}
    {μ : Law X} (hm : positive μ) (h : ∀ x ∈ μ.support, g x ≤ p (F x)) :
    lin g μ ≤ p (lin F μ) := by
  simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hm x))

theorem cover_finite {S : Set (Datum X)} (hs : rich S) (A : Finset X) :
    ∃ z ∈ S, ∀ x ∈ A, 0 < z.1 x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := hs.1
    exact ⟨z,hz,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨y,hy,hi⟩ := hs.2.2.2 i
    refine ⟨_,hs.2.1 hy hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num),?_⟩
    intro x hx
    simp only [Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp hx with rfl|ha
    · linarith [hs.2.2.1 z hz x]
    · linarith [hs.2.2.1 y hy x, h x ha]

theorem dilute (s b c : ℝ) (hs : b < s) :
    ∃ a t : ℝ, 0 < a ∧ 0 < t ∧ a+t=1 ∧ a*b+t*c < a*s := by
  let r := (s-b)/(|c|+1)
  have hp : 0 < |c|+1 := by positivity
  have hr : 0 < r := div_pos (sub_pos.mpr hs) hp
  have hr' : r*(|c|+1)=s-b := div_mul_cancel₀ _ hp.ne'
  have h : r*c < s-b := by
    rw [←hr']
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self c]) hr
  refine ⟨1/(1+r),r/(1+r),by positivity,by positivity,?_,?_⟩
  · rw [←add_div,div_self (by positivity)]
  · rw [show 1/(1+r)*b+r/(1+r)*c = (b+r*c)/(1+r) by ring,
        show 1/(1+r)*s = s/(1+r) by ring]
    apply (div_lt_div_iff_of_pos_right (show 0 < 1+r by positivity)).mpr
    linarith

theorem adaptive_quadrature {F : X → Vec d} {g : X → ℝ} {S : Set (Datum X)}
    (hs : rich S) (ht : localTest F g S) : quadrature F g S := by
  intro z hz ν hν he
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := cover_finite hs ν.support
  obtain ⟨a,t,ha,ht',he',hb⟩ := dilute (lin g ν) z.2 (y.2-lin g y.1) h
  obtain ⟨p,hp,hb'⟩ := ht _ (hs.2.1 hz hy ha.le ht'.le he')
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,
    smul_eq_mul] at hp hb'
  have hn := on_support (F:=F) (p:=p) (g:=g) hν (by
    intro x hx
    apply hp
    rw [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.smul_apply,
        Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hs.2.2.1 z hz x))
      (mul_pos ht' (hy' x hx))).ne')
  have hy'' := on_support (F:=F) (p:=p) (g:=g) (hs.2.2.1 y hy) (by
    intro x hx
    apply hp
    rw [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.smul_apply,
        Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hs.2.2.1 z hz x))
      (mul_pos ht' (lt_of_le_of_ne (hs.2.2.1 y hy x) (Finsupp.mem_support_iff.mp hx).symm))).ne')
  rw [he] at hn
  linarith only [hb,hb',mul_le_mul_of_nonneg_left hn ha.le,
    mul_le_mul_of_nonneg_left hy'' ht'.le]

end Clone2.Duality
