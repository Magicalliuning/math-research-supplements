import KernelLine
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Edge Wave.Witness
noncomputable section

def SingularAt (P : Op) (r : ℝ) := ∃ v : Vec,
  star v ⬝ᵥ v=1 ∧ rowPT (1+r • P) *ᵥ v=0
def EndsAt (C : Op → Prop) (P : Op) (r : ℝ) := ∀ t : ℝ, r<t → ¬ C (1+t • P)

theorem eval_fixed {W : Op} (h : Normal W) (P : Op) (t : ℝ) :
    (W*(1+t • P)).trace.re = 1+t*(W*P).trace.re := by
  rw [Matrix.mul_add,Matrix.mul_smul,mul_one,trace_add,Complex.add_re,h.2,Complex.one_re,tr_real_scale]

theorem singular_ends {P : Op} {r : ℝ} (hr : 0 < r) (h : SingularAt P r) : EndsAt PPT P r := by
  obtain ⟨v,hv,h0⟩ := h
  have ha := pure_support hv h0
  have e := ha.2
  rw [eval_fixed ha.1] at e
  intro t ht hp
  have u := (Complex.nonneg_iff.mp (hp.2.dotProduct_mulVec_nonneg v)).1
  rw [← trace_form,trace_mul_comm,← pt_bilinear,eval_fixed ha.1] at u
  linarith only [mul_nonneg hr.le u,congrArg (fun z : ℝ => t*z) e,ht]

theorem dual_min (P : Op) : ∃ U : Op, Normal U ∧
    ∀ W : Op, Normal W → (U*P).trace.re ≤ (W*P).trace.re := by
  have nc : Set.Nonempty {W : Op | Normal W} := by
    refine ⟨(1/9:ℝ) • (1:Op),bp_pos (PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/9)),?_⟩
    rw [trace_smul,trace_one,Fintype.card_prod,Fintype.card_fin,Complex.real_smul]
    norm_num
  have h : Continuous fun W : Op => (W*P).trace.re :=
    Complex.continuous_re.comp (ctrace.comp (continuous_id.mul continuous_const))
  obtain ⟨U,hu,hm⟩ := compact_normal.exists_isMinOn nc h.continuousOn
  exact ⟨U,hu,fun W hw => hm (a:=W) hw⟩

theorem increase {r a : ℝ} (h : 0 < 1+r*a) : ∃ t : ℝ, r<t ∧ 0 ≤ 1+t*a := by
  by_cases ha : 0 ≤ a
  · exact ⟨r+1,by linarith,by linarith⟩
  have hn : 0 < -a := by linarith
  refine ⟨1/(-a), (lt_div_iff₀ hn).mpr (by linarith only [h]), ?_⟩
  linarith only [div_mul_cancel₀ (1:ℝ) hn.ne']

theorem ends_contact {p : ℕ} {P : Op} {r : ℝ} (hp : IsProjection p P)
    (hr : 0 < r) (hs : Sep (1+r • P)) (h : EndsAt Sep P r) :
    ∃ W : Op, Supporting P r W := by
  obtain ⟨U,hu,hmin⟩ := dual_min P
  refine ⟨U,hu,?_⟩
  rcases (bp_sep hu.1 hs).eq_or_lt with he|he
  · exact he.symm
  rw [eval_fixed hu] at he
  obtain ⟨t,ht,hg⟩ := increase he
  have ht' := hr.trans ht
  have hh : (1+t • P).PosSemidef := PosSemidef.one.add ((project_pos hp.1 hp.2.1).smul ht'.le)
  have hv : 0 < (1+t • P).trace.re := by
    rw [trace_add,Complex.add_re,trace_one,tr_real_scale,trace_rank hp.1 hp.2.1,hp.2.2]
    simp only [Idx,I3,Fintype.card_prod,Fintype.card_fin,Complex.natCast_re]
    positivity
  obtain ⟨W,hw,hn⟩ := dual_separation hh.isHermitian hv (h t ht)
  rw [eval_fixed hw] at hn
  linarith only [hn,hg,mul_le_mul_of_nonneg_left (hmin W hw) ht'.le]

/-- At the common absolute threshold, precisely the individual projections with
    a partial-transpose kernel fail to admit any separable extension. This does
    not assert that the PPT and separable thresholds agree above that point. -/
def BoundaryLaw (p : ℕ) (r : ℝ) :=
  ∀ P : Op, IsProjection p P →
    (EndsAt Sep P r ↔ SingularAt P r) ∧ (EndsAt PPT P r ↔ SingularAt P r)

theorem boundary_from_face {p : ℕ} {r : ℝ} (hr : 0 < r) (hs : AllSep p r)
    (hf : FaceLaw p r) : BoundaryLaw p r := by
  intro P hp
  have a : EndsAt Sep P r → SingularAt P r := by
    intro h
    obtain ⟨W,hw⟩ := ends_contact hp hr (hs _ hp.1 hp.2.1 hp.2.2) h
    obtain ⟨v,hv,_,he⟩ := (hf _ hp W hw).1
    exact ⟨v,hv,he⟩
  have b : EndsAt PPT P r → EndsAt Sep P r := fun h _ ht s => h _ ht (sep_ppt s)
  exact ⟨⟨a,fun h => b (singular_ends hr h)⟩,⟨fun h => a (b h),singular_ends hr⟩⟩

end
end Wave
#print axioms Wave.singular_ends
#print axioms Wave.ends_contact
#print axioms Wave.boundary_from_face
