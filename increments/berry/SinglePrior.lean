import Duel
import AllowanceTest

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1)

theorem from_previous (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (h : ((k:ℝ)+1)*p ≤ 1)
    (prev : 0 ≤ fresh k p s (p*t) ((1-p)*t))
    (none : ∀ m j l : ℕ, m+1+j = k+1 → ¬ Duel m j l p t) :
    0 ≤ fresh (k+1) p s (p*t) ((1-p)*t) := by
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  have hc : 0 < p*t := by positivity
  have hd : 0 < (1-p)*t := by positivity
  have z : fresh (k+1) p t (p*t) ((1-p)*t) = 0 := sub_eq_zero.mpr (equal_actions _ _ _)
  have hw := lattice_path (k+1) p s t hp hp1 hs hst (by rwa [Nat.cast_succ]) none k 1 1
    le_rfl le_rfl rfl
  dsimp only at hw
  rw [Nat.cast_one,sub_self,add_zero] at hw
  have lf := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t) (p*s) ((1-p)*s)
    hc hd (by positivity) (by positivity) le_rfl (by linarith)
  rw [swap_gap k (p*t) ((1-p)*t+1) _ _,swap_gap k (p*t) ((1-p)*t) _ _] at lf
  have hit : 0 ≤ fresh k p s (p*t) ((1-p)*t+1) := prev.trans (neg_le_neg_iff.mp lf)
  have self := monotone_gap k (p*t) ((1-p)*t+1) (p*t) ((1-p)*t) (p*t) ((1-p)*t)
    hc hd hc hd le_rfl (by linarith)
  rw [equal_actions k (p*t) ((1-p)*t),sub_self] at self
  exact z.ge.trans (compare_negative k p s t _ _ hp hp1 hs hst hc hd h hw
    (max_le (le_trans (neg_nonpos.mpr hit) (le_max_right _ _)) (le_max_right _ _))
    (sub_nonpos.mp self))

theorem must_duel {k : ℕ} {a b c d : ℝ} (bad : BadStep k a b c d)
    (low : ((k:ℝ)+1)*(c/(c+d)) ≤ 1) :
    (4*(c+d+2) < (c+1)*(3*((k:ℝ)+1)-16)) ∧
    ∃ m j l : ℕ, m+1+j=k+1 ∧ Duel m j l (c/(c+d)) (c+d) := by
  obtain ⟨ha,hb,hc,hd,hs,he,_,prev,drop⟩ := bad
  have neg := (flip k a b c d ha hb hc hd he prev).mpr drop
  have hp : 0 < c/(c+d) := by positivity
  have hp1 : c/(c+d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  constructor
  · by_contra! hbnd
    apply (sub_neg.mp neg).not_ge
    apply linear_boundary (k+1) a b c d ha hb hc hd hs.le he.ge
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at low
      rw [Nat.cast_succ]
      linarith
    rwa [Nat.cast_succ]
  by_contra! no
  have eq₁ : c/(c+d)*(a+b)=a := by rw [← he,div_mul_cancel₀ _ (by positivity)]
  have eq₂ : c/(c+d)*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have key := from_previous k (c/(c+d)) (a+b) (c+d) hp hp1 (add_pos ha hb) hs.le low
  unfold fresh at key
  rw [eq₁,eq₂,show (1-c/(c+d))*(a+b)=b by linarith,
    show (1-c/(c+d))*(c+d)=d by linarith] at key
  exact neg.not_ge (key prev no)

/-- Two real parameters. Both arms are obtained from the same prior.
A failed sufficient test is not by itself a counterexample to Berry. -/
def IntegerTest : Prop :=
  ∀ (m j l : ℕ) (p t : ℝ), 0 < p → p < 1 → 0 < t →
    ((m:ℝ)+1+j)*p ≤ 1 → 4*(t+2) < (p*t+1)*(3*((m:ℝ)+1+j)-16) →
    ¬ Duel m j l p t

theorem one_prior (test : IntegerTest) : H1 := by
  intro k a b c d ha hb hc hd he hs _ _ low _
  by_contra! bad
  obtain ⟨r,hr,first⟩ := first_flip (k+1) a b c d ha hb hc hd hs he (sub_neg.mpr bad)
  have hr' : (r:ℝ)+1 ≤ k+1 := by exact_mod_cast (show r+1 ≤ k+1 by omega)
  have hp : 0 < c/(c+d) := by positivity
  have hl := (mul_le_mul_of_nonneg_right hr' hp.le).trans low
  obtain ⟨bound,m,j,l,hj,w⟩ := must_duel first hl
  have eq : (m:ℝ)+1+j = r+1 := by exact_mod_cast hj
  exact test m j l _ _ hp ((div_lt_one (by positivity)).mpr (by linarith))
    (add_pos hc hd) (by rwa [eq])
    (by rwa [eq,div_mul_cancel₀ _ (show c+d ≠ 0 by positivity)]) w

end BerryShift
#print axioms BerryShift.must_duel
#print axioms BerryShift.one_prior
