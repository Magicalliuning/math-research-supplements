import physical.ConvexFlags
import normal.Bridge

/-!
# End-to-End Unification: Unrestricted Two-Copy Quantum Cloning Game ↔ All-Degree Normal Forms

Instantiates `Clone2.Normal.all_degree_with_duality` and `Clone2.Normal.finite_mixture_obstruction`
directly on the literal physical spectral-pair set `Clone2.Physical.PhysPairs s`, and connects
every equivalent condition to the unrestricted quantum cloning game value `Clone2.Physical.omega2`
(together with the unconditional lower bound `(4 + s) / 16 ≤ omega2`).
-/

noncomputable section
namespace Clone2.Physical

open Polynomial Set Clone2.Duality Clone2.Normal

theorem cycleLawPt_eq_zCycPt (s : ℝ) :
    (cycleLawPt, s - 1) = Clone2.Normal.zCycPt s := rfl

/-- Single unconditional Lean 4.33.1 theorem connecting the unrestricted two-copy quantum cloning
    game (`dA, dB > 0` arbitrary finite private dimensions) directly to all-degree canonical root
    parameters, Vieta-box parameters, occupied-point majorants, matching quadrature, and the
    `⌊n/2⌋ + 1` Helly-Sion reduction, plus `omega2 = (4 + s) / 16` whenever any condition holds. -/
theorem omega2_unrestricted_unification {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) (n : ℕ) :
    let k := n + 2
    let global := ∃ p : ℝ[X], p.natDegree ≤ k ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2
    (4 + s) / 16 ≤ omega2 ∧
    (global → omega2 = (4 + s) / 16) ∧
    (global ↔ ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
        ∀ z ∈ PhysPairs s, lin (fun x : Pt => canonEval s n c x.val) z.1 ≤ z.2) ∧
    (global ↔ ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2),
        ∀ z ∈ PhysPairs s, lin (fun x : Pt => polyEval s n a x.val) z.1 ≤ z.2) ∧
    (global ↔ ∀ z ∈ PhysPairs s, ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (∀ x ∈ z.1.support, 1 / (s - x.val) ≤ p.eval x.val) ∧
        lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (global ↔ ∀ z ∈ PhysPairs s, ∀ ν : Clone2.Duality.Law Pt, positive ν →
        (∀ j : Fin (k + 1),
          lin (fun x : Pt => x.val ^ j.val) ν = lin (fun x : Pt => x.val ^ j.val) z.1) →
        lin (Clone2.Duality.Phase.inverse s) ν ≤ z.2) ∧
    (global ↔ ∀ (V : Finset (PhysPairs s)), V.card ≤ n / 2 + 1 →
        ∃ p : ℝ[X], p.natDegree ≤ k ∧
          (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
          pass s (p.comp (C s - X)) ∧
          ∀ z ∈ V, lin (fun x : Pt => p.eval x.val) z.val.1 ≤ z.val.2) := by
  have hlb : (4 + s) / 16 ≤ omega2 := cycle_lower_bound hs hc
  have hdual := all_degree_with_duality hs hc n (physPairs_convex s) (PhysPairs_positive s)
    (cycle_law_mem s) (phase_flag_mem s)
  have hcert : (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) →
      omega2 = (4 + s) / 16 := by
    rintro ⟨p, _, hdom, hp⟩
    refine le_antisymm ?_ hlb
    rw [omega2_le_iff_physPairs hs]
    intro z hz
    have h1 : lin (Clone2.Duality.Phase.inverse s) z.1 ≤ lin (fun x : Pt => p.eval x.val) z.1 := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hdom x.val x.property) (PhysPairs_positive s z hz x)
    exact h1.trans (hp z hz)
  exact ⟨hlb, hcert, hdual.1, hdual.2.1, hdual.2.2.1, hdual.2.2.2.1, hdual.2.2.2.2⟩

/-- Explicit finite-mixture obstruction for the physical two-copy cloning game:
    if no common degree-`(n+2)` polynomial majorant certifies `ω₂ ≤ (4+s)/16`, then some
    convex mixture of at most `⌊n/2⌋ + 2` physical instances in `PhysPairs s` admits no
    degree-`(n+2)` interval majorant on `[-2, 2]`. -/
theorem omega2_finite_mixture_obstruction {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) (n : ℕ)
    (hno : ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) :
    ∃ (k : ℕ) (_hk : k ≤ n / 2 + 2) (z : Fin k → Datum Pt) (w : Fin k → ℝ),
      (∀ i, z i ∈ PhysPairs s) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        lin (fun x : Pt => p.eval x.val) (∑ i, w i • z i).1 ≤ (∑ i, w i • z i).2 := by
  have hvalidL : ∀ y ∈ liftSet (PhysPairs s), validLaw y.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact validLaw_liftLaw (PhysPairs_positive s z hz)
  have hnoL : ¬ ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ liftSet (PhysPairs s), evalLaw y.1 (fun x => p.eval x) ≤ y.2 := by
    rintro ⟨p, hd, hdom, hp⟩
    exact hno ⟨p, hd, hdom, fun z hz => by
      have := hp (liftLaw z.1, z.2) ⟨z, hz, rfl⟩
      rwa [evalLaw_liftLaw] at this⟩
  obtain ⟨k, hk, y, w, hy_mem, hw_nn, hw_sum, hbad⟩ :=
    finite_mixture_obstruction hs hc n (liftSet_convex (physPairs_convex s)) hvalidL
      ⟨zCycPt s, cycle_law_mem s, lift_zCycPt s⟩ hnoL
  have hpick : ∀ i : Fin k, ∃ z : Datum Pt, z ∈ PhysPairs s ∧ (liftLaw z.1, z.2) = y i :=
    fun i => hy_mem i
  choose z hz_mem hz_eq using hpick
  refine ⟨k, hk, z, w, hz_mem, hw_nn, hw_sum, ?_⟩
  rintro ⟨p, hd, hdom, hp⟩
  apply hbad
  refine ⟨p, hd, hdom, ?_⟩
  have hlift_sum : (∑ i : Fin k, w i • y i) =
      (liftLaw (∑ i : Fin k, w i • z i).1, (∑ i : Fin k, w i • z i).2) := by
    let L : Datum Pt →ₗ[ℝ] (Clone2.Normal.Law × ℝ) :=
      { toFun := fun d => (liftLaw d.1, d.2)
        map_add' := fun d₁ d₂ => by ext <;> simp [liftLaw, Finsupp.mapDomain_add]
        map_smul' := fun c d => by ext <;> simp [liftLaw, Finsupp.mapDomain_smul] }
    have heq : ∑ i : Fin k, w i • y i = ∑ i : Fin k, L (w i • z i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz_eq i, map_smul]; rfl
    rw [heq, ← map_sum]; rfl
  rw [hlift_sum, evalLaw_liftLaw]
  exact hp

end Clone2.Physical
