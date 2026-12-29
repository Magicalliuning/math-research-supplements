import GateWitness
import QuarticThreshold
noncomputable section
namespace Clone2.Witness
open Clone2.Quartic

def obs (s : ℝ) := moments s 1 ((num0 : ℝ)/den0) ((num1 : ℝ)/den1)
  ((num2 : ℝ)/den2) ((num3 : ℝ)/den3) ((num4 : ℝ)/den4)

def cubic (x : ℝ) := x^3-2*x^2-17*x+2

theorem mono (x y : ℝ) (hx : 5 ≤ x) (hxy : x ≤ y) : cubic x ≤ cubic y := by
  unfold cubic
  have h : 0 ≤ y^2+y*x+x^2-2*(x+y)-17 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

theorem pin {s : ℝ} (hs : 5 ≤ s) (he : cubic s = 0) :
    519704249/10^8 ≤ s ∧ s ≤ 519704250/10^8 := by
  constructor
  · by_contra! h
    have hm := mono s _ hs h.le
    rw [he] at hm
    norm_num [cubic] at hm
  · by_contra! h
    have hm := mono (519704250/10^8) _ (by norm_num) h.le
    rw [he] at hm
    norm_num [cubic] at hm

set_option maxHeartbeats 1000000 in
theorem estimates {s : ℝ} (hs : 5 ≤ s) (he : cubic s = 0) :
    (obs s).cost (29803/100000) > 1/10^7 ∧
    (obs s).d < 57/100 ∧ (obs s).e > 33/10 ∧ (obs s).cost (1/4) < -3/100 := by
  have ht := touch s he
  have hp : (1-s)*den s = -16*s*(s+1) := by linarith
  obtain ⟨h1,h2⟩ := pin hs he
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 519704249/10^8) h1 2
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ s) h2 2
  norm_num [obs,Data.cost,moments,hp,num0,num1,num2,num3,num4,den0,den1,den2,den3,den4]
  all_goals repeat' first | constructor | linarith only [h1,h2,h3,h4]

theorem exclude {s r : ℝ} (hs : 5 ≤ s) (he : cubic s = 0) (hr : 29803/100000 ≤ r) :
    1/10^7 < (obs s).cost r := by
  obtain ⟨h,h₁,h₂,_⟩ := estimates hs he
  have hpos : 0 ≤ (r+29803/100000)*(obs s).e - 2*(obs s).d := by
    nlinarith only [h₁,h₂,hr]
  unfold Data.cost at *
  linarith only [h, mul_nonneg (sub_nonneg.mpr hr) hpos]

theorem survives {s : ℝ} (hs : 5 ≤ s) (he : cubic s = 0) : (obs s).cost (1/4) < -3/100 :=
  (estimates hs he).2.2.2

end Clone2.Witness
