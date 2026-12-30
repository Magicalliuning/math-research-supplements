import BoxWindows
import BoxTest
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

def Rule (k : ℕ) := ∀ {R : Op}, Effect k R → PPT (target k R) → Sep (target k R)

/-- All nonprojective effects are admitted. The stationarity calculation
    is for R. The two peak projections in the proof need not coincide. -/
theorem rule {k : ℕ} {bs : List Band} (hk : Valid k) (hc : Complete k bs)
    (hn : ∀ B ∈ bs, 0 ≤ B.lo) (hw : Windows k bs) : Rule k := by
  intro R hr hp
  by_contra h
  obtain ⟨Z,hz,hneg⟩ := dual_separation hp.1.isHermitian
    (by rw [target_tr hr]; exact scaleD_pos hk) h
  rw [target,Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,Complex.sub_re,tr_real_scale,
    hz.2,Complex.one_re,mul_one] at hneg
  obtain ⟨W,hm,he⟩ := attain hz hr.pos.isHermitian
  have hu := (sub_neg.mp hneg).trans_le he
  obtain ⟨Q,hq,hc0,hq0⟩ := select_peak hk hr hm.1.1.1
  obtain ⟨U,e,s,hs⟩ := sorted_exists (normal_pt hm.1).1.1
  obtain ⟨A,B,E,a,ha,hb,hE,ht,hu',hx⟩ :=
    rotate_pair hm.1 hq hc0 hr hp hs hu (hu.trans_le hq0)
  have hl := non_pure ha hb ht hu'
  exact impossible hk hc hn ha hb hE ht hu' hl (by rw [hx]; exact hw hm hr hs hu hl)

theorem sound_box4 (h : Complete 5 sectors4) : Rule 5 :=
  rule (Or.inr (Or.inr rfl)) h (by decide +kernel) windows4
theorem sound_box5 (h : Complete 4 sectors5) : Rule 4 :=
  rule (Or.inr (Or.inl rfl)) h (by decide +kernel) windows5
theorem sound_box6 (h : Complete 3 sectors6) : Rule 3 :=
  rule (Or.inl rfl) h (by decide +kernel) windows6

end
end Wave.Interval
#print axioms Wave.Interval.rule
#print axioms Wave.Interval.sound_box4
#print axioms Wave.Interval.sound_box5
#print axioms Wave.Interval.sound_box6

