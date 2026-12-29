import BallGeometry
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem Extremal.remainder {A W : Op} {R : ℝ} (h : Extremal A W R)
    {s : ℝ} (hs : 0≤s) (ht : s≤R) : Sep (A-s • (1-W)) := by
  have h1 := div_nonneg hs h.good.le
  have h2 := sub_nonneg.mpr ((div_le_one h.good).mpr ht)
  have e := Sep.add (Sep.scale h2 h.state) (Sep.scale h1 h.rest)
  rwa [sub_smul,one_smul,smul_sub,smul_smul,div_mul_cancel₀ _ h.good.ne',
      sub_add_sub_cancel] at e

theorem Extremal.inside {A W : Op} {R : ℝ} (h : Extremal A W R)
    {b s : ℝ} (hb : mode b) (hs : 0≤s) (ht : s≤R) :
    Tangent Sep A (centre A W b s) b s := by
  have ha := (sep_ppt h.state).1.isHermitian
  have hw := axis_herm h.normal.1.1 b
  have e : centre A W b s-A = s • axis b W := by rw [centre,add_sub_cancel_left]
  refine ⟨hs,ha.add (herm_scale hw _),?_,?_,?_⟩
  · rw [e]; exact axis_slice hb h.normal.2 _
  · rw [e]; exact axis_sq hb h.normal.2 h.full _
  intro E he hu hn
  have hh := he.sub (herm_scale (herm_scale isHermitian_one b) s)
  have hc := Sep.add (h.remainder hs ht) (scaled_ball hs hh (offset hb hu hn))
  have hx : centre A W b s+E = A-s • (1-W)+(s • (1:Op)+(E-s • b • (1:Op))) := by
    simp only [centre,axis,smul_sub]
    abel
  rwa [hx]

theorem Tangent.mono {K L : Op → Prop} {A C : Op} {b s : ℝ} (h : Tangent K A C b s)
    (hkl : ∀ {X : Op}, K X → L X) : Tangent L A C b s :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun E he hs hp => hkl (h.2.2.2.2 E he hs hp)⟩

theorem Tangent.test {A C : Op} {b s : ℝ} (h : Tangent PPT A C b s)
    (hb : mode b) {W : Op} (hw : W.IsHermitian) (ht : W.trace=1) (hp : purity W=1) :
    PPT (C-s • axis b W) := by
  have hz : C-s • axis b W=C+(-s) • axis b W := by rw [neg_smul,sub_eq_add_neg]
  rw [hz]
  refine h.2.2.2.2 _ (herm_scale (axis_herm hw _) _) (axis_slice hb ht _) ?_
  rw [axis_sq hb ht hp,neg_sq]

/-- The exposed normal fixes the centre even if no centre was specified. -/
theorem Extremal.forced {A W C : Op} {R b s : ℝ} (h : Extremal A W R)
    (hd : ∀ X : Op, PPT X → 0≤(W*X).trace.re)
    (hb : mode b) (hc : Tangent PPT A C b s) : C=centre A W b s := by
  have hn := hd _ (hc.test hb h.normal.1.1 h.normal.2 h.full)
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,tr_real_scale,
    axis,Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,Complex.sub_re,tr_real_scale,
    h.normal.2,Complex.one_re] at hn
  change 0 ≤ (W*C).trace.re-s*(purity W-b*1) at hn
  rw [h.full] at hn
  have ht := hc.2.2.1
  change b*(C-A).trace.re=0 at ht
  rw [centre,add_comm A,← sub_eq_iff_eq_add,← sub_eq_zero]
  apply zero_energy ((hc.2.1.sub (sep_ppt h.state).1.isHermitian).sub
    (herm_scale (axis_herm h.normal.1.1 b) s))
  rw [energy_sub,hc.2.2.2.1,axis_sq hb h.normal.2 h.full,Matrix.mul_smul,tr_real_scale,
    axis,Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,Complex.sub_re,tr_real_scale,ht,
    trace_mul_comm,Matrix.mul_sub,trace_sub,Complex.sub_re,h.touch]
  linarith only [mul_le_mul_of_nonneg_left hn hc.1]

theorem Extremal.limit {A W C : Op} {R b s : ℝ} (h : Extremal A W R)
    (hd : ∀ X : Op, PPT X → 0≤(W*X).trace.re) (hb : mode b)
    (hc : Tangent PPT A C b s) : s ≤ R := by
  obtain ⟨B,hB,ht,hp,hw,he⟩ := h.stop
  have hg := positive_pair hB (hc.test hb hB.isHermitian ht hp).1
  rw [h.forced hd hb hc,centre,axis,axis,smul_sub,smul_sub] at hg
  have e : A+(s • W-s • b • (1:Op))-(s • B-s • b • (1:Op))=A+s • W-s • B := by abel
  rw [e,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_add,
    Complex.sub_re,Complex.add_re,tr_real_scale,tr_real_scale,he] at hg
  unfold purity at hp
  rw [hp] at hg
  apply le_of_mul_le_mul_right _ hw
  linarith only [hg]

theorem balls {A W C : Op} {R b s : ℝ} (h : Extremal A W R)
    (hd : ∀ X : Op, PPT X → 0≤(W*X).trace.re) (hb : mode b) :
    (Tangent PPT A C b s ↔ 0≤s ∧ s≤R ∧ C=centre A W b s) ∧
    (Tangent Sep A C b s ↔ 0≤s ∧ s≤R ∧ C=centre A W b s) := by
  have a : Tangent PPT A C b s → 0≤s ∧ s≤R ∧ C=centre A W b s :=
    fun hc => ⟨hc.1,h.limit hd hb hc,h.forced hd hb hc⟩
  have u : 0≤s ∧ s≤R ∧ C=centre A W b s → Tangent Sep A C b s := by
    rintro ⟨hs,ht,rfl⟩
    exact h.inside hb hs ht
  exact ⟨⟨a,fun H => (u H).mono sep_ppt⟩,⟨fun H => a (H.mono sep_ppt),u⟩⟩

end
end Wave.Contact
#print axioms Wave.Contact.Extremal.inside
#print axioms Wave.Contact.Extremal.forced
#print axioms Wave.Contact.Extremal.limit
#print axioms Wave.Contact.balls

