import Lattice
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The matched-history argument and posterior notation are from
-- TommyMaHaoKun's Posterior comparisons for Berry's two-armed bandit conjecture.
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit

/-- Only the distance to the first strictly higher count matters. -/
def Separated (N : ℕ) (u δ : ℝ) : Prop :=
  ∀ i d : ℕ, 1 ≤ i → 2*i < N → d ≤ i → (i:ℝ)*u < d → (i:ℝ)*u+δ ≤ d

lemma square_mono {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 < z) :
    x^2 * (z+y) ≤ y^2 * (z+x) := by
  have he : y^2*(z+x)-x^2*(z+y) = (y-x)*(z*(x+y)+x*y) := by ring
  have hn : 0 ≤ y := hx.trans hy
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr hy) (by positivity)

lemma budget {N t u δ i j h : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hi : 1 ≤ i)
    (hij : i < j) (hh : 0 ≤ h) (hn : h+i+j ≤ N)
    (cap : u*(N-2)^2 ≤ 4*δ*(t+N-1)) :
    u*(j-i)*h ≤ δ*(t+j+h) := by
  have hmono := square_mono (x := j+h-1) (y := N-2) (z := t+1)
    (by linarith) (by linarith) (by linarith)
  have sq : 4*(j-i)*h ≤ (j+h-1)^2 := by
    linarith only [sq_nonneg (j-h-1),mul_nonneg (sub_nonneg.mpr hi) hh]
  apply le_of_mul_le_mul_right _ (show 0 < 4*(t+N-1) by linarith)
  linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ t+j+h by linarith),
    mul_le_mul_of_nonneg_left hmono hu.le,
    mul_le_mul_of_nonneg_left sq (show 0 ≤ u*(t+N-1) from mul_nonneg hu.le (by linarith))]

lemma cross_bound {p s t δ i j h d e : ℝ} (hp : 0 < 1-p)
    (hs : 0 < s) (hst : s ≤ t) (hi : 1 ≤ i) (hij : i < j)
    (hh : 0 ≤ h) (hd : i*(1-p)+δ ≤ d) (he : e ≤ j*(1-p))
    (cap : (1-p)*(j-i)*h ≤ δ*(t+j+h)) :
    ((1-p)*s+e)*(t+i+h) ≤ ((1-p)*t+d)*(s+j+h) := by
  have ht := hs.trans_le hst
  have hd' : 0 ≤ δ := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < t+j+h by linarith)
    exact le_trans (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hij.le)) hh) cap
  have kg : ((1-p)*t+e)*(t+i+h) ≤ ((1-p)*t+d)*(t+j+h) := by
    linarith only [cap,mul_le_mul_of_nonneg_right hd (show 0 ≤ t+j+h by linarith),
      mul_le_mul_of_nonneg_right he (show 0 ≤ t+i+h by linarith)]
  have z : ((1-p)*s+e)*(t+j+h) ≤ ((1-p)*t+e)*(s+j+h) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hst)
      (sub_nonneg.mpr (show e ≤ (j+h)*(1-p) by nlinarith))]
  apply le_of_mul_le_mul_right _ (show 0 < t+j+h by linarith)
  linarith only [mul_le_mul_of_nonneg_right kg (show 0 ≤ s+j+h by linarith),
    mul_le_mul_of_nonneg_right z (show 0 ≤ t+i+h by linarith)]

lemma fixed_order (n : ℕ) {p : ℝ} {A B : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hb : valid B) (hma : mean A ≤ p) (hmb : p ≤ mean B)
    (base : 0 ≤ gap n (prior p (mass B)) (prior p (mass A))) :
    gap n A B ≤ 0 := by
  have h₁ := weak_at_mass n ha hb (prior_ok hp hp' ha.mass_pos) (prior_mass ..).symm
    (by rwa [prior_mean p ha.mass_pos])
  have h₂ := weak_at_mass n (prior_ok hp hp' hb.mass_pos) (prior_ok hp hp' ha.mass_pos)
    hb (prior_mass ..) (by rwa [prior_mean p hb.mass_pos])
  rw [gap_neg n (prior p (mass A)) B] at h₂
  linarith

theorem separated_prior (N : ℕ) (p δ s t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hδ : 0 < δ)
    (sep : Separated N (1-p) δ)
    (bound : (1-p)*((N:ℝ)-2)^2 ≤ 4*δ*(t+N-1)) :
    0 ≤ gap N (prior p s) (prior p t) := by
  have hu := sub_pos.mpr hp'
  suffices aux : ∀ n ≤ N, ∀ x y : ℝ, 0 < x → x ≤ y → t ≤ y →
      0 ≤ gap n (prior p x) (prior p y) from aux N le_rfl s t hs hst le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x y hx hxy hty
    have hy := hx.trans_le hxy
    have safe : ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
        (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) → gap h (post p y i d) (post p x j e) ≤ 0 := by
      intro h i j d e hc hh hd he hi hj
      have ha := post_ok hp hp' hy hd
      have hb := post_ok hp hp' hx he
      rcases le_or_gt (x+(j:ℝ)) (y+i) with ord | inv
      · apply fixed_order h hp hp' ha hb
        · unfold mean
          rw [post_mass, div_le_iff₀ (by positivity)]
          dsimp only [post]
          linarith
        · unfold mean
          rw [post_mass, le_div_iff₀ (by positivity)]
          dsimp only [post]
          linarith
        · rw [post_mass,post_mass]
          exact ih h hh (by omega) _ _ (by positivity) ord (by linarith)
      have hij : (i:ℝ) < j := by linarith
      have hjn : i < j := by exact_mod_cast hij
      have hdi : 0 < (d:ℝ) := (mul_nonneg (Nat.cast_nonneg _) hu.le).trans_lt hi
      have hdn : 0 < d := by exact_mod_cast hdi
      have hii : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have e' := sep i d (by omega) (by omega) hd hi
      have cap := budget hy hu hii hij (Nat.cast_nonneg (α:=ℝ) h)
        (show (h:ℝ)+i+j ≤ N by exact_mod_cast (hc.trans hn))
        (le_trans bound (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      have key := cross_bound hu hx hxy hii hij (Nat.cast_nonneg (α:=ℝ) h) e' hj cap
      have self := gap_self h (post p x j e)
      refine le_trans (aligned h ha hb hb ?_ ?_) self.le
      · simpa only [post_mass] using inv.le
      rw [post_mass,post_mass]
      exact key
    have cmp := histories_fixed hp hp' hx hxy safe n 0 0 0 0 (by omega) le_rfl le_rfl
      (by simp) (by simp)
    have z (r : ℝ) : post p r 0 0 = prior p r := by simp [post,prior]
    rw [z,z,gap_neg n (prior p x) (prior p y)] at cmp
    linarith

end BerryLattice
#print axioms BerryLattice.separated_prior
