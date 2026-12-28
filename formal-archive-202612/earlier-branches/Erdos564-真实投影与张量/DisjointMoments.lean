import Mathlib.Tactic

/- The factorization of a product under disjoint moment evaluations.
Each slot is parametrized by the same type X (one may use surjections).
U i j is the restricted function space for factor j in slot i.
For a factor missing this slot it can be the space of constants. -/
namespace DisjointMoments
open Finset
variable {K I X J : Type*} [Field K] [DecidableEq I]
variable (B : I → Finset X) (w : I → X → K)

def collapse (i : I) (f : (I → X) → K) (x : I → X) : K :=
  ∑ a ∈ B i, w i a * f (Function.update x i a)

def project (s : List I) (f : (I → X) → K) : (I → X) → K :=
  s.foldl (fun g i => collapse B w i g) f

def sections (U : I → Submodule K (X → K)) (f : (I → X) → K) : Prop :=
  ∀ (i : I) (x : I → X), (fun a => f (Function.update x i a)) ∈ U i

theorem preserve (U : I → Submodule K (X → K))
    (const : ∀ i c, (fun _ : X => c) ∈ U i)
    (f : (I → X) → K) (hf : sections U f) (j : I) :
    sections U (collapse B w j f) := by
  intro i x
  by_cases h : j = i
  · subst j
    simp only [collapse, Function.update_idem]
    exact const i _
  · have he : (fun a => collapse B w j f (Function.update x i a)) =
        ∑ b ∈ B j, w j b • (fun a => f (Function.update (Function.update x j b) i a)) := by
      funext a
      simp only [collapse, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun b _ => by rw [Function.update_comm (Ne.symm h)]
    rw [he]
    exact Submodule.sum_mem _ fun b _ => (U i).smul_mem _ (hf i _)

theorem factorize (A : Finset J) (U : I → J → Submodule K (X → K))
    (const : ∀ i j c, (fun _ : X => c) ∈ U i j)
    (localLaw : ∀ (i : I) (g : J → X → K), (∀ j, g j ∈ U i j) →
      (∑ a ∈ B i, w i a * ∏ j ∈ A, g j a) =
        ∏ j ∈ A, ∑ a ∈ B i, w i a * g j a)
    (s : List I) (f : J → (I → X) → K)
    (hf : ∀ j, sections (fun i => U i j) (f j)) (x : I → X) :
    project B w s (fun t => ∏ j ∈ A, f j t) x =
      ∏ j ∈ A, project B w s (f j) x := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    have step : collapse B w i (fun t => ∏ j ∈ A, f j t) =
        (fun t => ∏ j ∈ A, collapse B w i (f j) t) := by
      funext t
      exact localLaw i (fun j a => f j (Function.update t i a)) (fun j => hf j i t)
    change project B w s (collapse B w i (fun t => ∏ j ∈ A, f j t)) x =
      ∏ j ∈ A, project B w s (collapse B w i (f j)) x
    rw [step]
    exact ih (fun j => collapse B w i (f j))
      (fun j => preserve B w _ (fun t => const t j) (f j) (hf j) i)

/-- Exactness on single factors and on the product yields the local law. -/
theorem interpolate (A : Finset J) (b : Finset X) (u : X → K)
    (g : J → X → K) (r : J → K)
    (one : ∀ j ∈ A, (∑ a ∈ b, u a * g j a) = r j)
    (many : (∑ a ∈ b, u a * ∏ j ∈ A, g j a) = ∏ j ∈ A, r j) :
    (∑ a ∈ b, u a * ∏ j ∈ A, g j a) =
      ∏ j ∈ A, ∑ a ∈ b, u a * g j a := by
  rw [many]
  exact prod_congr rfl fun j hj => (one j hj).symm

theorem boolean (z : K) (h : z * z = z) : z = 0 ∨ z = 1 := by
  have : z * (z - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  simpa only [sub_eq_zero] using (mul_eq_zero.mp this)

theorem hit (a b : K) (h : (1-a)*(1-b) = 0) : a = 1 ∨ b = 1 := by
  rcases mul_eq_zero.mp h with ha | hb
  · exact Or.inl (sub_eq_zero.mp ha).symm
  · exact Or.inr (sub_eq_zero.mp hb).symm

theorem part_bound (m s : ℕ) (hm : 4 ≤ m)
    (low : m/4 ≤ s) (high : s ≤ (m+3)/4) :
    3 ≤ m-s ∧ m-s < m ∧ 4*(m-s-3) ≤ 3*(m-3) := by omega

theorem omit_class (a b c : Fin 4) : ∃ d : Fin 4, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

theorem dense (m k d b : ℕ)
    (hm : m = 2*((k-1)*d+1)) (avoid : m ≤ b+(k-1)*d) :
    m < 2*b := by omega

theorem errStep (k : ℕ) (a b e : ℝ) (he : 0 ≤ e) (hb : b ≤ e+15*a)
    (h : a ≤ 3*e*(16:ℝ)^k) :
    b ≤ 3*e*(16:ℝ)^(k+1) := by
  have hg := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n:=k)) he
  rw [pow_succ]
  linarith

#print axioms preserve
#print axioms factorize
#print axioms interpolate
#print axioms boolean
#print axioms hit
#print axioms part_bound
#print axioms omit_class
#print axioms dense
#print axioms errStep
end DisjointMoments
