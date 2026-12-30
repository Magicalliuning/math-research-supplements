import OMAStatements.S_mo_487180

open OMA.S_mo_487180

namespace FloorSumResearch

private theorem binary_normal_form (a : List ℕ) (ha : ∀ n ∈ a, n = 1 ∨ n = 2) :
    ∃ u v : ℕ, ∀ x : ℝ, floorSum a x = (u : ℤ) * ⌊x⌋ + (v : ℤ) * ⌊2*x⌋ := by
  induction a with
  | nil => exact ⟨0, 0, by simp [floorSum]⟩
  | cons n a ih =>
    obtain ⟨u, v, h⟩ := ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    have hcons (x : ℝ) : floorSum (n :: a) x = ⌊(n : ℝ) * x⌋ + floorSum a x := rfl
    rcases ha n (by simp) with hn | hn
    · refine ⟨u+1, v, fun x => ?_⟩
      rw [hcons, h, hn]
      push_cast
      rw [one_mul]
      ring
    · refine ⟨u, v+1, fun x => ?_⟩
      rw [hcons, h, hn]
      push_cast
      ring

private theorem binary_digits {N u v w z : ℕ} (hv : v < N) (hz : z < N)
    (h : u*N + v*(2*N+1) = w*N + z*(2*N+1)) : u = w ∧ v = z := by
  have he : N*(u+2*v)+v = N*(w+2*z)+z := by nlinarith only [h]
  have hr := congrArg (fun x : ℕ => x % N) he
  have hvz : v = z := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hz] using hr
  subst z
  have hc : N*(u+2*v) = N*(w+2*v) := Nat.add_right_cancel he
  have hsum := mul_left_cancel₀ (by omega : N ≠ 0) hc
  exact ⟨by omega, rfl⟩

/-- For any finite family represented by lists of ones and twos, evaluation at one
positive half-integer distinguishes every pair of distinct functions. -/
theorem binary_family_separated_at_half_integer (S : Finset (ℝ → ℤ))
    (hS : ∀ f ∈ S, ∃ a : List ℕ, (∀ n ∈ a, n = 1 ∨ n = 2) ∧ f = floorSum a) :
    ∃ N : ℕ, 0 < (N : ℝ) + 1/2 ∧
      Set.InjOn (fun f : ℝ → ℤ => f ((N : ℝ) + 1/2)) (S : Set (ℝ → ℤ)) := by
  classical
  have hforms (f : ℝ → ℤ) :
      ∃ u v : ℕ, f ∈ S → ∀ x : ℝ, f x = (u : ℤ) * ⌊x⌋ + (v : ℤ) * ⌊2*x⌋ := by
    by_cases hf : f ∈ S
    · rcases hS f hf with ⟨a, ha, rfl⟩
      obtain ⟨u, v, h⟩ := binary_normal_form a ha
      exact ⟨u, v, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hf h).elim⟩
  choose ones twos rep using hforms
  let N := S.sup twos + 1
  have bound (f : ℝ → ℤ) (hf : f ∈ S) : twos f < N :=
    Nat.lt_succ_of_le (Finset.le_sup hf)
  let t : ℝ := (N : ℝ) + 1/2
  have h₁ : ⌊t⌋ = (N : ℤ) := by
    apply Int.floor_eq_iff.mpr
    dsimp [t]
    push_cast
    constructor <;> linarith
  have h₂ : ⌊2*t⌋ = 2*(N : ℤ)+1 := by
    apply Int.floor_eq_iff.mpr
    dsimp [t]
    push_cast
    constructor <;> linarith
  refine ⟨N, by positivity, ?_⟩
  intro f hf g hg h
  change f t = g t at h
  rw [rep f hf, rep g hg, h₁, h₂] at h
  have he : ones f*N + twos f*(2*N+1) = ones g*N + twos g*(2*N+1) := by exact_mod_cast h
  obtain ⟨hu, hv⟩ := binary_digits (bound f hf) (bound g hg) he
  funext x
  rw [rep f hf, rep g hg, hu, hv]

#print axioms binary_family_separated_at_half_integer

end FloorSumResearch
