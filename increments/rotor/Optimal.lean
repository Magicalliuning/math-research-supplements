import Scalar

/-!
Complementary slackness, one-sided readout and sign constraints on A402155.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

variable {n : ℕ} {u : Pt → ℤ}

lemma common (n : ℕ) (hu : Compact u) : ∃ R : ℤ, Fits R n ∧ InBox R u := by
  obtain ⟨S,hS⟩ := hu
  obtain ⟨T,hT⟩ := large n
  exact ⟨max S T,hT _ (le_max_right _ _),in_larger hS (le_max_left _ _)⟩

theorem weak (n : ℕ) (hu : Compact u) : objective n u ≤ E n - n := by
  obtain ⟨R,b,h⟩ := common n hu
  rw [cost_split b h]
  have a := sum_nonneg (s := edges R) (fun e _ => loss_nonneg n u e)
  omega

lemma vanishing_iff (n : ℕ) (u : Pt → ℤ) (e : Edge) :
    loss n u e = 0 ↔ flow n e = grad u e ∨ flow n e = grad u e + 1 := by
  rw [loss,pow_two,← mul_sub_one,mul_eq_zero]
  omega

theorem tight (hu : Compact u) :
    objective n u = E n - n ↔ Calibrates (flow n) u := by
  obtain ⟨R,b,h⟩ := common n hu
  have z := cost_split b h
  constructor
  · intro he e
    by_cases he' : e ∈ edges R
    · have a : loss n u e ≤ ∑ f ∈ edges R, loss n u f :=
        single_le_sum (f := loss n u) (fun _ _ => loss_nonneg _ _ _) he'
      exact (vanishing_iff _ _ _).mp (le_antisymm (by omega) (loss_nonneg _ _ _))
    · have a : flow n e = 0 := outside (fits_support b) he'
      exact Or.inl (a.trans (grad_outside h he').symm)
  · intro hc
    have a : ∑ e ∈ edges R, loss n u e = 0 :=
      sum_eq_zero (fun e _ => (vanishing_iff _ _ _).mpr (hc e))
    omega

/-- Full compact primal-dual equality. No predetermined box occurs here. -/
theorem strong (n : ℕ) :
    IsGreatest {p : ℤ | ∃ u : Pt → ℤ, Compact u ∧ objective n u = p} (E n - n) := by
  constructor
  · obtain ⟨R,h⟩ := large n
    obtain ⟨u,hu,cal⟩ := calibration (h R le_rfl)
    exact ⟨u,⟨R,hu⟩,(tight ⟨R,hu⟩).mpr cal⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact weak n hv

theorem best_iff : best n u ↔ Compact u ∧ Calibrates (flow n) u := by
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨v,hv,hv'⟩ := (strong n).1
    exact ⟨hu,(tight hu).mp (le_antisymm (weak n hu) (hv' ▸ h v hv))⟩
  · rintro ⟨hu,cal⟩
    refine ⟨hu,fun v hv => ?_⟩
    rw [(tight hu).mpr cal]
    exact weak n hv

theorem exists_best (n : ℕ) : ∃ u, best n u := by
  obtain ⟨u,hu,eq⟩ := (strong n).1
  exact ⟨u,best_iff.mpr ⟨hu,(tight hu).mp eq⟩⟩

theorem attained (h : best n u) : objective n u = E n - n :=
  (tight h.1).mpr (best_iff.mp h).2

theorem read_all (h : best n u) (m : ℤ) :
    (c n m:ℤ) = u (m,1) ∨ (c n m:ℤ) = u (m,1) + 1 := by
  obtain ⟨R,hR⟩ := h.1
  have z := hR (m,0) (by simp [verts])
  simpa [floor_flow,grad,z] using (best_iff.mp h).2 (true,m-1,0)

theorem pair_error (h : best n u) :
    0 ≤ 2*((c n 0:ℤ)+c n 1)-n - (2*(u (0,1)+u (1,1))-n) ∧
    2*((c n 0:ℤ)+c n 1)-n - (2*(u (0,1)+u (1,1))-n) ≤ 4 := by
  have a := read_all h 0
  have b := read_all h 1
  omega

theorem slope_bracket {v : Pt → ℤ} (a : best n u) (b : best (n+1) v) :
    u (0,1) ≤ (c n 0:ℤ) - posMark (OMA.S_oeis_a402155.a (n+1)) ∧
    (c n 0:ℤ) - posMark (OMA.S_oeis_a402155.a (n+1)) ≤ v (0,1) := by
  have x := weak (n+1) a.1
  have y := weak n b.1
  have i := attained a
  have j := attained b
  unfold objective at x y i j
  push_cast at x j
  constructor <;> linarith only [x,y,i,j,increment n]

/-- The exact first differences of the optimum are nondecreasing. -/
theorem monotone_price : Monotone (fun n : ℕ => (c n 0:ℤ)-posMark (a (n+1))) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨_,u⟩ := exists_best n
  obtain ⟨_,v⟩ := exists_best (n+1)
  obtain ⟨_,w⟩ := exists_best (n+1+1)
  exact (slope_bracket u v).2.trans (slope_bracket v w).1

/-- A negative landing cannot be followed by a positive one without an
intervening zero. The assertion includes all lengths of the interval. -/
theorem separated {i j : ℕ} (h : i < j) (a₁ : a (i+1) < 0) (a₂ : 0 < a (j+1)) :
    ∃ k : ℕ, i+1 < k ∧ k < j+1 ∧ a k = 0 := by
  have m := monotone_price h.le
  simp only [posMark,if_neg (not_lt.mpr a₁.le),if_pos a₂] at m
  by_contra bad
  have eq : ∀ l, i+1 ≤ l → l ≤ j → c l 0 = c i 0 := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base =>
      intro _
      rw [RotorCycles.hits_step,if_neg a₁.ne,Nat.add_zero]
    | succ k hk ih =>
      intro le
      have ne : a (k+1) ≠ 0 := fun e => bad ⟨k+1,by omega,by omega,e⟩
      rw [RotorCycles.hits_step,if_neg ne,Nat.add_zero,ih (by omega)]
  have := eq j h le_rfl
  omega

/-- An equivalent two-site test using only scalar maximizers. -/
theorem score_iff_scalar :
    (∃ B : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ B) ↔
    (∃ B : ℤ, ∀ (n : ℕ) (u : Pt → ℤ), best n u → |2*(u (0,1)+u (1,1))-n| ≤ B) := by
  constructor
  · rintro ⟨B,b⟩
    refine ⟨B+4,fun n u h => ?_⟩
    have x := pair_error h
    have y := abs_le.mp (b n)
    rw [abs_le]
    omega
  · rintro ⟨B,b⟩
    refine ⟨B+4,fun n => ?_⟩
    obtain ⟨u,h⟩ := exists_best n
    have x := pair_error h
    have y := abs_le.mp (b n u h)
    rw [abs_le]
    omega

end RotorDual
end
#print axioms RotorDual.strong
#print axioms RotorDual.best_iff
#print axioms RotorDual.exists_best
#print axioms RotorDual.read_all
#print axioms RotorDual.slope_bracket
#print axioms RotorDual.separated
#print axioms RotorDual.score_iff_scalar
