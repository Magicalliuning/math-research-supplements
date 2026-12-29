import Lifting
import GateThreshold
noncomputable section
namespace Clone2.Quartic

def unpriced (s x : ℝ) := (s^2-3)*(mA x-16)+s*(mB x-16)+mA x*mC x-48

set_option maxHeartbeats 1000000 in
theorem reserveLeft (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 7/10) :
    unpriced (5197/1000) x ≤ 6 := by
  let a : ℝ := x-(-1)
  let b : ℝ := 7/10-x
  have ha : 0 ≤ a := sub_nonneg.mpr hl
  have hb : 0 ≤ b := sub_nonneg.mpr hu
  have h : 6-unpriced (5197/1000) x =
      (400469708000/118587876497) * a^0 * b^9 +
      (3320546920200/118587876497) * a^1 * b^8 +
      (11877117933600/118587876497) * a^2 * b^7 +
      (23945550075600/118587876497) * a^3 * b^6 +
      (29504577353400/118587876497) * a^4 * b^5 +
      (22315236363000/118587876497) * a^5 * b^4 +
      (9738217813200/118587876497) * a^6 * b^3 +
      (2046829989600/118587876497) * a^7 * b^2 +
      (110688132600/118587876497) * a^8 * b^1 +
      (2907592400/118587876497) * a^9 * b^0 := by
    unfold unpriced mA mB mC a b
    ring
  rw [← sub_nonneg,h]
  positivity

set_option maxHeartbeats 1000000 in
theorem reserveRight (x : ℝ) (hl : 7/10 ≤ x) (hu : x ≤ 1) :
    unpriced (5197/1000) x ≤ 6 := by
  let a : ℝ := x-(7/10)
  let b : ℝ := 1-x
  have ha : 0 ≤ a := sub_nonneg.mpr hl
  have hb : 0 ≤ b := sub_nonneg.mpr hu
  have h : 6-unpriced (5197/1000) x =
      (2907592400/19683) * a^0 * b^9 +
      (1250341400/2187) * a^1 * b^8 +
      (2752978400/2187) * a^2 * b^7 +
      (37373956400/6561) * a^3 * b^6 +
      (46359955000/2187) * a^4 * b^5 +
      (94471492600/2187) * a^5 * b^4 +
      (329920425200/6561) * a^6 * b^3 +
      (74254594400/2187) * a^7 * b^2 +
      (27247161800/2187) * a^8 * b^1 +
      (38000000000/19683) * a^9 * b^0 := by
    unfold unpriced mA mB mC a b
    ring
  rw [← sub_nonneg,h]
  positivity

def reserve (m : Data) := m.base+3*m.cost (1/4)

theorem cycle_reserve {s : ℝ} (hc : s^3-2*s^2-17*s+2 = 0) : reserve (cycle s) = 0 := by
  have h := tight s hc 0
  rw [reserve,tight s hc]
  simpa [Data.cost] using h

theorem swap_reserve {x s : ℝ} (hs : 5197/1000 ≤ s) (hs' : s ≤ 5198/1000)
    (hc : s^3-2*s^2-17*s+2 = 0) (hl : -1 ≤ x) (hu : x ≤ 1) :
    reserve (swap s x) ≤ -7/10 := by
  have h : unpriced (5197/1000) x ≤ 6 := by
    rcases le_total x (7/10) with h|h
    · exact reserveLeft x hl h
    · exact reserveRight x h hu
  have he : (swap s x).base = unpriced s x := by
    simp only [swap,moments,unpriced]
    linarith only [touch s hc]
  obtain ⟨h1,h2,_⟩ := box x hl hu
  have le : unpriced s x ≤ 6+48/1000 := by
    have ha := mul_nonneg (by nlinarith : 0 ≤ s^2-(5197/1000)^2) h1
    have hb := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs)
    unfold unpriced at h ⊢
    linarith only [h,ha,hb,hs']
  unfold reserve
  linarith only [all_swaps hs hs' hc hl hu,he,le]

theorem gate_reserve {s : ℝ} (hs : 5 ≤ s) (hc : Clone2.Witness.cubic s = 0) :
    reserve (Clone2.Witness.obs s) ≤ -1/25 := by
  obtain ⟨_,hd,_,hc'⟩ := Clone2.Witness.estimates hs hc
  have hb : (Clone2.Witness.obs s).base ≤ 1/20 := by
    obtain ⟨h1,h2⟩ := Clone2.Witness.pin hs hc
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 519704249/10^8) h1 2
    have hp : (1-s)*den s = -16*s*(s+1) := by linarith only [touch s hc]
    simp only [Clone2.Witness.obs,moments,hp]
    norm_num [Clone2.Witness.num0,Clone2.Witness.den0,Clone2.Witness.num1,
      Clone2.Witness.den1,Clone2.Witness.num2,Clone2.Witness.den2]
    linarith only [h1,h2,h3]
  unfold reserve
  linarith only [hb,hc']

theorem mix_reserve {m n : Data} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : reserve m ≤ 0) (hn : reserve n ≤ 0) : reserve (mix t m n) ≤ 0 := by
  have he : reserve (mix t m n) = t*reserve m+(1-t)*reserve n := by
    unfold reserve
    rw [mix_cost]
    simp only [mix]
    ring
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hm)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hn)

theorem six_and_above {I : Type} [Fintype I] {s r : ℝ} (endpoint : ℝ) (x w : I → ℝ)
    (hs : 5197/1000 ≤ s) (hl : ∀ i,-2 ≤ x i) (hu : ∀ i,x i ≤ 2) (hw : ∀ i,0 ≤ w i)
    (hr : 0 ≤ r) (hr' : r ≤ 1/(s-2)) (n : ℕ) :
    4 * upperCost s endpoint x w r (n+1) ≤ reserve (spectral s endpoint x w) := by
  induction n with
  | zero => exact lifted endpoint x w hs hl hu hw hr hr' (1/4)
  | succ n ih =>
    have h : upperCost s endpoint x w r (n+1+1) ≤ upperCost s endpoint x w r (n+1) := by
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (step_mono (by linarith : 2 < s) (hl i) (hu i) (n+1)) (hw i))
    linarith

end Clone2.Quartic
