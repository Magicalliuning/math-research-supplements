import envelopes.Hierarchy

/-! One finite degree suffices to exclude any prescribed gap. -/
noncomputable section
namespace Clone2.Envelopes
open Set Clone2.Physical Clone2.Duality
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {k : ℕ}

/-- A change of threshold changes only the second coordinate of a physical pair. -/
theorem rebase (s δ : ℝ) {z : Datum Pt} (hz : z ∈ PhysPairs (s+δ)) :
    (z.1,z.2-δ) ∈ PhysPairs s := by
  obtain ⟨a,b,ha,hb,U,V,hU,hV,v,hv,hm,he⟩ := hz
  exact ⟨a,b,ha,hb,U,V,hU,hV,v,hv,hm,by dsimp; rw [he]; ring⟩

def shift (s : ℝ) (k : ℕ) := 2*(s+2)/(amp s k-1)

theorem shift_pos (hs : 2 < s) (k : ℕ) : 0 < shift s k :=
  div_pos (by linarith) (sub_pos.mpr (amp_one hs k))

theorem point_shift (hs : 2 < s) (k : ℕ) (x : Pt) :
    (amp s k+1)*inverse (s+shift s k) x ≤ (amp s k-1)*inverse s x := by
  have hl := sub_pos.mpr (x.property.2.trans_lt hs)
  have ht : 0 < s + shift s k - x.val := by linarith [shift_pos hs k]
  have he : (amp s k-1)*shift s k = 2*(s+2) :=
    mul_div_cancel₀ _ (sub_pos.mpr (amp_one hs k)).ne'
  unfold inverse
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ ht hl]
  linarith only [he,x.property.1]

theorem finite_bound (hs : 2 < s) (h : Allow s k) :
    omega2 ≤ (4+s)/16 + shift s k / 16 := by
  have hp := shift_pos hs k
  rw [show (4+s)/16 + shift s k/16 = (4+(s+shift s k))/16 by ring,
    omega2_le_iff_physPairs (show 2 < s+shift s k by linarith)]
  intro z hz
  have hμ := PhysPairs_positive (s+shift s k) z hz
  have hh := h _ (rebase s (shift s k) hz) z.1 hμ (fun _ => rfl)
  change (amp s k-1)*lin (inverse s) z.1 ≤ (amp s k+1)*(z.2-shift s k) at hh
  have hc := (lin_cmp hμ (point_shift hs k)).trans hh
  exact ((mul_le_mul_iff_right₀ (by linarith [amp_one hs k] : 0 < amp s k+1)).mp hc).trans
    (sub_le_self _ hp.le)

theorem detects_gap (hs : 2 < s) (hk : 0 < k)
    (hg : (4+s)/16 + shift s k/16 < omega2) :
    ∃ z ∈ PhysPairs s, (amp s k+1)*z.2 < trial s k z.1 := by
  by_contra! h
  exact hg.not_ge (finite_bound hs (allow_of_pass hs hk h))

end Clone2.Envelopes
