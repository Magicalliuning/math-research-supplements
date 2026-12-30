import Mathlib

namespace E86Threshold

theorem square_union (a b x y : Bool) (h : (a && b && x && y) = false) :
    (a && b).toNat ≤ (!x).toNat + (!y).toNat := by
  revert a b x y
  decide

theorem anchor_closed (a c both t : ℝ)
    (ha : 1/2-t ≤ a) (hc : 1/2-t ≤ c) (hp : both ≤ 2*t) :
    1-a-c+both ≤ 4*t := by linarith

theorem anchor_mismatch (s r a : Bool) :
    (s && (!a)).toNat ≤ (s && r).toNat + ((!r) && (!a)).toNat := by
  revert s r a
  decide

theorem early_event (s a y x u : Bool) (h : (a && y && u && x) = false) :
    (y && s && x).toNat ≤ (s && (!a)).toNat + (!u).toNat := by
  revert s a y x u
  decide

theorem late_event (s b y z v : Bool) (h : (y && b && z && v) = false) :
    (y && (!s) && z).toNat ≤ ((!s) && (!b)).toNat + (!v).toNat := by
  revert s b y z v
  decide

theorem combined (s y x z : Bool) :
    y.toNat + (s && x).toNat + ((!s) && z).toNat ≤
      1 + (y && s && x).toNat + (y && (!s) && z).toNat := by
  revert s y x z
  decide

theorem probe_pay (t a b c u v e f : ℝ)
    (ha : a ≤ 2*t) (hb : b ≤ 4*t) (hc : c ≤ 4*t)
    (hu : u ≤ t) (hv : v ≤ t)
    (he : e ≤ a+b+u) (hf : f ≤ c+v) : e+f ≤ 12*t := by linarith

theorem word_pair (t x y h l u v : ℝ)
    (hx : (1+l)/2-t ≤ x) (hy : (1+h)/2-t ≤ y)
    (hxy : y+u+(x-v) ≤ 1+12*t) : (h+l)/2 ≤ v-u+14*t := by linarith

theorem block_gap (B γ t score err z : ℝ) (hb : B*γ/2 > 6)
    (h : B*(14*t+γ/2) < score)
    (h' : score ≤ B*z+err+B*(14*t)) (he : err ≤ 1) :
    B*(γ/3) < B*z := by linarith

theorem direct_low (l d : ℝ) (hl : l ≤ 1/4) (hd : 0 ≤ d) :
    2*l*d ≤ (1-2*l)*d := by nlinarith

theorem direct_high (l d : ℝ) :
    min l d - 2*l*d ≤ (1-2*l)*d := by linarith [min_le_right l d]

theorem average_upper (p d l w : ℝ)
    (hw : w ≤ 7*l^2) (hm : l*(2*p-1)-w ≤ (1-2*l)*d) :
    2*(p-1/2)*l ≤ 7*l^2+(1-2*l)*d := by linarith

theorem optimise (δ d : ℝ) (h : δ ≤ 1/2)
    (hi : 2*δ*(δ/7) ≤ 7*(δ/7)^2+(1-2*(δ/7))*d) :
    δ^2/(7-2*δ) ≤ d := by
  rw [div_le_iff₀ (by linarith : 0 < 7-2*δ)]
  linarith

theorem weaker (δ d : ℝ) (h : 0 ≤ δ)
    (hi : 2*δ*(δ/7) ≤ 7*(δ/7)^2+(1+2*(δ/7))*d) :
    δ^2/(7+2*δ) ≤ d := by
  rw [div_le_iff₀ (by linarith : 0 < 7+2*δ)]
  linarith

end E86Threshold
#print axioms E86Threshold.square_union
#print axioms E86Threshold.anchor_closed
#print axioms E86Threshold.anchor_mismatch
#print axioms E86Threshold.early_event
#print axioms E86Threshold.late_event
#print axioms E86Threshold.combined
#print axioms E86Threshold.probe_pay
#print axioms E86Threshold.word_pair
#print axioms E86Threshold.block_gap
#print axioms E86Threshold.direct_low
#print axioms E86Threshold.direct_high
#print axioms E86Threshold.average_upper
#print axioms E86Threshold.optimise
#print axioms E86Threshold.weaker
