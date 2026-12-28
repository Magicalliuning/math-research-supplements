import Mathlib

/-!
Finite families of orthogonal operators with identically vanishing sum.
For the three-dimensional block we conjugate a single rotation by four
diagonal sign matrices and add the identity.
-/

namespace OMA.S_finance_convex_body_complete_mixability

/-- A family on ordinary coordinate tuples. The Euclidean interpretation is
only needed when transporting a probability law. -/
def BalancedOrthogonal (d n : ℕ) : Prop :=
  ∃ f : Fin n → (Fin d → ℝ) → (Fin d → ℝ),
    (∀ i x y, f i (x + y) = f i x + f i y) ∧
    (∀ i (r : ℝ) x, f i (r • x) = r • f i x) ∧
    (∀ i x, ∑ j, (f i x j)^2 = ∑ j, (x j)^2) ∧
    ∀ x j, ∑ i, f i x j = 0

namespace BalancedOrthogonal

set_option maxHeartbeats 1200000

theorem two (d : ℕ) : BalancedOrthogonal d 2 := by
  refine ⟨![id, fun x => -x], ?_, ?_, ?_, ?_⟩
  · intro i x y
    fin_cases i
    · rfl
    · change -(x+y) = -x + -y
      abel
  · intro i r x
    fin_cases i <;> simp
  · intro i x
    fin_cases i <;> simp
  · intro x j
    simp [Fin.sum_univ_two]

theorem addCopies {d m n : ℕ} (h : BalancedOrthogonal d m) (g : BalancedOrthogonal d n) :
    BalancedOrthogonal d (m+n) := by
  obtain ⟨f, fa, fs, fnorm, fsum⟩ := h
  obtain ⟨k, ka, ks, knorm, ksum⟩ := g
  refine ⟨Fin.append f k, ?_, ?_, ?_, ?_⟩
  · intro i x y
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, fa]
    · simp only [Fin.append_right, ka]
  · intro i r x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, fs]
    · simp only [Fin.append_right, ks]
  · intro i x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, fnorm]
    · simp only [Fin.append_right, knorm]
  · intro x j
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, fsum, ksum, add_zero]

theorem block {d e n : ℕ} (h : BalancedOrthogonal d n) (g : BalancedOrthogonal e n) :
    BalancedOrthogonal (d+e) n := by
  obtain ⟨f, fa, fs, fnorm, fsum⟩ := h
  obtain ⟨k, ka, ks, knorm, ksum⟩ := g
  let p : (Fin (d+e) → ℝ) → (Fin d → ℝ) := fun x j => x (j.castAdd e)
  let q : (Fin (d+e) → ℝ) → (Fin e → ℝ) := fun x j => x (j.natAdd d)
  let A : Fin n → (Fin (d+e) → ℝ) → (Fin (d+e) → ℝ) :=
    fun i x => Fin.append (f i (p x)) (k i (q x))
  have pa (x y) : p (x + y) = p x + p y := rfl
  have qa (x y) : q (x + y) = q x + q y := rfl
  have ps (r : ℝ) (x) : p (r • x) = r • p x := rfl
  have qs (r : ℝ) (x) : q (r • x) = r • q x := rfl
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i x y
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [A, Pi.add_apply, Fin.append_left, pa, fa]
    · simp only [A, Pi.add_apply, Fin.append_right, qa, ka]
  · intro i r x
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [A, Pi.smul_apply, Fin.append_left, ps, fs]
    · simp only [A, Pi.smul_apply, Fin.append_right, qs, ks]
  · intro i x
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [A, Fin.append_left, Fin.append_right, fnorm, knorm]
    rfl
  · intro x j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [A, Fin.append_left, fsum]
    · simp only [A, Fin.append_right, ksum]

private noncomputable def planar (s : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(-x 0 - s*x 1)/2, (s*x 0 - x 1)/2]

theorem planeThree : BalancedOrthogonal 2 3 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨![id, planar s, planar (-s)], ?_, ?_, ?_, ?_⟩
  · intro i x y
    funext j
    fin_cases i <;> fin_cases j <;> simp [planar] <;> ring
  · intro i r x
    funext j
    fin_cases i <;> fin_cases j <;> simp [planar] <;> ring
  · intro i x
    fin_cases i
    · rfl
    · simp [Fin.sum_univ_two, planar]
      linear_combination ((x 0)^2 + (x 1)^2)/4 * hs
    · simp [Fin.sum_univ_two, planar]
      linear_combination ((x 0)^2 + (x 1)^2)/4 * hs
  · intro x j
    fin_cases j <;> simp [Fin.sum_univ_succ, planar] <;> ring

private noncomputable def spatial (s a b : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(-2*x 0 + a*(5-s)*x 1 + b*(5+s)*x 2)/8,
    (a*(5+s)*x 0 - 2*x 1 + a*b*(5-s)*x 2)/8,
    (b*(5-s)*x 0 + a*b*(5+s)*x 1 - 2*x 2)/8]

theorem spaceFive : BalancedOrthogonal 3 5 := by
  let s := Real.sqrt 5
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨![id, spatial s 1 1, spatial s 1 (-1), spatial s (-1) 1,
             spatial s (-1) (-1)], ?_, ?_, ?_, ?_⟩
  · intro i x y
    funext j
    fin_cases i <;> fin_cases j <;> simp [spatial] <;> ring
  · intro i r x
    funext j
    fin_cases i <;> fin_cases j <;> simp [spatial] <;> ring
  · intro i x
    fin_cases i
    · rfl
    · simp [Fin.sum_univ_succ, spatial]
      linear_combination (((x 0)^2 + (x 1)^2 + (x 2)^2 - 1*x 0*x 1 -
        1*x 0*x 2 - 1*1*x 1*x 2)/32) * hs
    · simp [Fin.sum_univ_succ, spatial]
      linear_combination (((x 0)^2 + (x 1)^2 + (x 2)^2 - 1*x 0*x 1 -
        (-1)*x 0*x 2 - 1*(-1)*x 1*x 2)/32) * hs
    · simp [Fin.sum_univ_succ, spatial]
      linear_combination (((x 0)^2 + (x 1)^2 + (x 2)^2 - (-1)*x 0*x 1 -
        1*x 0*x 2 - (-1)*1*x 1*x 2)/32) * hs
    · simp [Fin.sum_univ_succ, spatial]
      linear_combination (((x 0)^2 + (x 1)^2 + (x 2)^2 - (-1)*x 0*x 1 -
        (-1)*x 0*x 2 - (-1)*(-1)*x 1*x 2)/32) * hs
  · intro x j
    fin_cases j <;> simp [Fin.sum_univ_succ, spatial] <;> ring

theorem five {d : ℕ} (hd : 2 ≤ d) : BalancedOrthogonal d 5 := by
  have p : BalancedOrthogonal 2 5 := planeThree.addCopies (two 2)
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h2 : d = 2
    · subst d
      exact p
    by_cases h3 : d = 3
    · subst d
      exact spaceFive
    have h := ih (d-2) (by omega) (by omega)
    simpa only [Nat.sub_add_cancel hd] using h.block p

theorem four_or_more {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    BalancedOrthogonal d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n = 4
    · subst n
      exact (two d).addCopies (two d)
    by_cases h5 : n = 5
    · subst n
      exact five hd
    have h := ih (n-2) (by omega) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n)] using h.addCopies (two d)

theorem threshold {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n) : BalancedOrthogonal d n := by
  by_cases h3 : n = 3
  · have h2 : d = 2 := by omega
    subst n d
    exact planeThree
  exact four_or_more hd (by omega)

#print axioms threshold

end BalancedOrthogonal
end OMA.S_finance_convex_body_complete_mixability
