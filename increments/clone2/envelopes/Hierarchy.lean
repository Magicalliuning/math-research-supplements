import envelopes.Response
import physical.Unify

/-! Converging tests with an explicit one-sided allowance for each degree. -/
noncomputable section
namespace Clone2.Envelopes
open Polynomial Set Clone2.Physical Clone2.Duality
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {k : ℕ}

def Match (k : ℕ) (μ ν : Law Pt) :=
  ∀ j : Fin (k+1), lin (fun x : Pt => x.val^j.val) μ = lin (fun x : Pt => x.val^j.val) ν

def trial (s : ℝ) (k : ℕ) (μ : Law Pt) :=
  lin (fun x : Pt => control s k x.val) μ

theorem trial_match (hs : 2 < s) (hk : 0 < k) {μ ν : Law Pt} (he : Match k μ ν) :
    trial s k μ = trial s k ν := by
  obtain ⟨p,hd,hp⟩ := polynomial k s
  obtain ⟨φ,hφ⟩ := Clone2.Normal.linear_of_poly hk hd
  have hmap (η : Law Pt) : trial s k η = φ (lin (Clone2.Normal.lagVec k) η) := by
    simp only [trial,lin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,
      map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hφ,hp _ (x.property.2.trans_lt hs).ne]
  rw [hmap,hmap,(Clone2.Normal.matching_moments_iff_lag hk μ ν).mpr he]

theorem lin_cmp {μ : Law Pt} (hμ : positive μ)
    {a b : ℝ} {p q : Pt → ℝ} (h : ∀ x, a*p x ≤ b*q x) :
    a*lin p μ ≤ b*lin q μ := by
  simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [mul_left_comm a, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x) (hμ x)

theorem trial_bounds (hs : 2 < s) (k : ℕ) {μ : Law Pt} (hμ : positive μ) :
    (amp s k-1)*lin (inverse s) μ ≤ trial s k μ ∧
    trial s k μ ≤ (amp s k+1)*lin (inverse s) μ := by
  unfold trial
  constructor
  · rw [←one_mul (lin (fun x : Pt => control s k x.val) μ)]
    exact lin_cmp hμ (fun x => by rw [one_mul]; exact (sandwich hs k x.property).1)
  · rw [←one_mul (lin (fun x : Pt => control s k x.val) μ)]
    exact lin_cmp hμ (fun x => by rw [one_mul]; exact (sandwich hs k x.property).2)

theorem transfer (hs : 2 < s) (hk : 0 < k) {μ ν : Law Pt} (hμ : positive μ)
    (hν : positive ν) (he : Match k μ ν) :
    (amp s k-1)*lin (inverse s) ν ≤ (amp s k+1)*lin (inverse s) μ := by
  exact (trial_bounds hs k hν).1.trans ((trial_match hs hk he).symm.le.trans
    (trial_bounds hs k hμ).2)

/-- Test using a single explicit polynomial in every degree. -/
def Pass (s : ℝ) (k : ℕ) :=
  ∀ z ∈ PhysPairs s, trial s k z.1 ≤ (amp s k+1)*z.2

/-- No extra variables beyond a positive quadrature matching moments 0 through k. -/
def Allow (s : ℝ) (k : ℕ) :=
  ∀ z ∈ PhysPairs s, ∀ ν : Law Pt, positive ν → Match k z.1 ν →
    (amp s k-1)*lin (inverse s) ν ≤ (amp s k+1)*z.2

theorem necessary (hs : 2 < s) (k : ℕ) (h : omega2 ≤ (4+s)/16) : Pass s k := by
  intro z hz
  have ht := (trial_bounds hs k (PhysPairs_positive s z hz)).2
  exact ht.trans (mul_le_mul_of_nonneg_left ((omega2_le_iff_physPairs hs).mp h z hz)
    (by linarith [amp_one hs k]))

theorem allow_of_pass (hs : 2 < s) (hk : 0 < k) (h : Pass s k) : Allow s k := by
  intro z hz ν hν he
  exact (trial_bounds hs k hν).1.trans ((trial_match hs hk he).symm.le.trans (h z hz))

theorem all_orders (hs : 2 < s) (h : ∀ k, 0 < k → Allow s k) :
    omega2 ≤ (4+s)/16 := by
  rw [omega2_le_iff_physPairs hs]
  intro z hz
  let w := lin (inverse s) z.1
  change w ≤ z.2
  by_contra! hw
  have hp : 0 < (s/2-1)*(w-z.2) := mul_pos (by linarith) (sub_pos.mpr hw)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*z.2)/((s/2-1)*(w-z.2)))
  rw [div_lt_iff₀ hp] at hn
  have hstep := h (n+1) (by omega) z hz z.1 (PhysPairs_positive s z hz) (fun _ => rfl)
  change (amp s (n+1)-1)*w ≤ _ at hstep
  have hlin := mul_le_mul_of_nonneg_right (amp_linear hs (n+1)) (sub_nonneg.mpr hw.le)
  push_cast at hlin
  linarith only [hstep,hlin,hn,hp]

theorem exact_orders (hs : 2 < s) :
    (omega2 ≤ (4+s)/16 ↔ ∀ k, 0 < k → Pass s k) ∧
    (omega2 ≤ (4+s)/16 ↔ ∀ k, 0 < k → Allow s k) :=
  ⟨⟨fun h k _ => necessary hs k h,fun h => all_orders hs (fun k hk => allow_of_pass hs hk (h k hk))⟩,
    ⟨fun h k hk => allow_of_pass hs hk (necessary hs k h),all_orders hs⟩⟩

theorem benchmark (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0) :
    (omega2 = (4+s)/16 ↔ ∀ k, 0 < k → Pass s k) ∧
    (omega2 = (4+s)/16 ↔ ∀ k, 0 < k → Allow s k) := by
  rw [←(exact_orders hs).1,←(exact_orders hs).2]
  exact ⟨⟨Eq.le,fun h => le_antisymm h (cycle_lower_bound hs hc)⟩,
    ⟨Eq.le,fun h => le_antisymm h (cycle_lower_bound hs hc)⟩⟩

theorem refute (hs : 2 < s) (hk : 0 < k) :
    ¬Allow s k → (4+s)/16 < omega2 :=
  fun hn => lt_of_not_ge (fun hw => hn (allow_of_pass hs hk (necessary hs k hw)))

end Clone2.Envelopes
