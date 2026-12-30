import DetectProof
namespace ForestWords.Four

lemma predict_inj {c v : Fin 12 → ℤ}
    (hc : 0 < c 0) (hv : 0 < v 0) (e : predict c = predict v) : c = v := by
  have sq : c 0 ^ 2 = v 0 ^ 2 := congrFun e 0
  have h0 : c 0 = v 0 := by nlinarith
  have h4 : -(c 0)*c 4 = -(v 0)*v 4 := congrFun e 1
  rw [← h0] at h4
  have p4 := mul_left_cancel₀ (neg_ne_zero.mpr hc.ne') h4
  have a : c 0*(c 1+c 2-c 4) = v 0*(v 1+v 2-v 4) := congrFun e 2
  have b : c 0*(c 3+c 4+c 0-c 2) = v 0*(v 3+v 4+v 0-v 2) := congrFun e 3
  have d : c 0*(c 3+c 4+c 0-c 1) = v 0*(v 3+v 4+v 0-v 1) := congrFun e 4
  rw [← h0] at a b d
  have a' := mul_left_cancel₀ hc.ne' a
  have b' := mul_left_cancel₀ hc.ne' b
  have d' := mul_left_cancel₀ hc.ne' d
  have h1 : c 1 = v 1 := by omega
  have h2 : c 2 = v 2 := by omega
  have h3 : c 3 = v 3 := by omega
  have h5 : -c 5 = -v 5 := congrFun e 5
  have h6 : -c 6 = -v 6 := congrFun e 6
  have h7 : -c 7 = -v 7 := congrFun e 7
  have h8 : c 1*c 2-c 8 = v 1*v 2-v 8 := congrFun e 8
  have h9 : c 9-c 5-c 6 = v 9-v 5-v 6 := congrFun e 9
  have h10 : c 10-c 5-c 7 = v 10-v 5-v 7 := congrFun e 10
  have h11 : -c 11-c 3*c 5 = -v 11-v 3*v 5 := congrFun e 11
  rw [h1,h2] at h8
  rw [h3,neg_inj.mp h5] at h11
  funext i
  fin_cases i
  · change c 0 = v 0
    omega
  · change c 1 = v 1
    omega
  · change c 2 = v 2
    omega
  · change c 3 = v 3
    omega
  · change c 4 = v 4
    omega
  · change c 5 = v 5
    omega
  · change c 6 = v 6
    omega
  · change c 7 = v 7
    omega
  · change c 8 = v 8
    omega
  · change c 9 = v 9
    omega
  · change c 10 = v 10
    omega
  · change c 11 = v 11
    omega

lemma recoverCompact {x y : Vec} (hx : 0 < x 13) (hy : 0 < y 13)
    (h : probes x = probes y) : compact x = compact y := by
  have h0 : x 13 ^ 2 = y 13 ^ 2 := by
    have h' : scaled x 0 = scaled y 0 := by simp [scaled,h]
    rw [probeFacts,probeFacts] at h'
    exact h'
  have eq : x 13 = y 13 := by nlinarith
  refine predict_inj hx hy ?_
  rw [← probeFacts,← probeFacts]
  funext i
  simp only [scaled,h,eq]

end ForestWords.Four
