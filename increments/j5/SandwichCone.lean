import MatrixCut

/-! Conic duality for the separable order interval. This is the cone
form of the projective robustness test. We allow a non-normalized
positive operator between the two endpoints. -/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace Qutrit.Joint

theorem sep_psd {A : Op} (h : Sep A) : A.PosSemidef := by
  induction h with
  | zero => exact PosSemidef.zero
  | product a b => exact posSemidef_vecMulVec_self_star _
  | add _ _ ha hb => exact ha.add hb
  | scale hr _ ha => exact ha.smul hr

theorem cone_iff {A : Op} :
    Sep A ↔ A.PosSemidef ∧ ∀ F : TestFn, PositiveOnProducts F → F 1 = 1 → 0 ≤ F A := by
  refine ⟨fun h => ⟨sep_psd h,fun _ hf _ => h.evaluate hf⟩,?_⟩
  rintro ⟨ha,h⟩
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp ha.trace_nonneg
  rcases hr.eq_or_lt with he|hp
  · have hz := ha.trace_eq_zero_iff.mp (Complex.ext he.symm hi.symm)
    rw [hz]
    exact .zero
  change 0 < tr A at hp
  have ht : tr ((tr A)⁻¹ • A) = 1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  have hs : Sep ((tr A)⁻¹ • A) := by
    apply (sep_iff_dual ht).mpr
    intro F hf h1
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hp).le (h F hf h1)
  simpa only [smul_smul,mul_inv_cancel₀ hp.ne',one_smul] using Sep.scale hp.le hs

theorem sep_closed : IsClosed {A : Op | Sep A} := by
  simp only [cone_iff,ofPred_and,ofPred_forall]
  refine U117.closed_psd.inter ?_
  apply isClosed_iInter
  intro F
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const F.continuous_of_finiteDimensional

abbrev Part := Op × Op × Op
abbrev Both := Op × Op

def admissible : Set Part :=
  {A | Sep A} ×ˢ ({B | B.PosSemidef} ×ˢ {C | C.PosSemidef})

def bounds : Part →ₗ[ℝ] Both where
  toFun p := (p.1+p.2.1,p.1-p.2.2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' t p := by simp [smul_add,smul_sub]

theorem bounds_ker : ∀ p ∈ admissible, bounds p = 0 → p = 0 := by
  rintro ⟨A,B,C⟩ ⟨ha,hb,hc⟩ he
  have h1 : A + B = 0 := congrArg Prod.fst he
  have h2 : A - C = 0 := congrArg Prod.snd he
  have hB : B.PosSemidef := hb
  have hz : A = 0 := le_antisymm
    ((le_add_of_nonneg_right hB.nonneg).trans_eq h1) (sep_psd ha).nonneg
  rw [hz,zero_add] at h1
  rw [hz,zero_sub,neg_eq_zero] at h2
  simp [hz,h1,h2]

def Between (R : Op) (s : ℝ) : Prop :=
  ∃ A : Op, Sep A ∧ (R-A).PosSemidef ∧ (A-(1-s) • R).PosSemidef

theorem between_image (R : Op) (s : ℝ) :
    Between R s ↔ (R,(1-s) • R) ∈ bounds '' admissible := by
  constructor
  · rintro ⟨A,ha,hb,hc⟩
    exact ⟨(A,R-A,A-(1-s) • R),⟨ha,hb,hc⟩,by simp [bounds]⟩
  · rintro ⟨⟨A,B,C⟩,⟨ha,hb,hc⟩,he⟩
    have h1 : A+B = R := congrArg Prod.fst he
    have h2 : A-C = (1-s) • R := congrArg Prod.snd he
    refine ⟨A,ha,?_,?_⟩
    · rw [← h1,add_sub_cancel_left]; exact hb
    · rw [← h2,sub_sub_cancel]; exact hc

theorem between_dual (R : Op) (s : ℝ) :
    Between R s ↔ ∀ f : Both →ₗ[ℝ] ℝ, (∀ p ∈ admissible, 0 ≤ f (bounds p)) →
      0 ≤ f (R,(1-s) • R) := by
  rw [between_image]
  apply U117.cone_alternative bounds _ _ _ _ bounds_ker
  · exact sep_closed.prod (U117.closed_psd.prod U117.closed_psd)
  · have h : Convex ℝ {A : Op | Sep A} :=
      fun _ ha _ hb _ _ h1 h2 _ => Sep.add (.scale h1 ha) (.scale h2 hb)
    exact h.prod (U117.convex_psd.prod U117.convex_psd)
  · exact ⟨Sep.zero,PosSemidef.zero,PosSemidef.zero⟩
  · rintro ⟨A,B,C⟩ ⟨ha,(hb : B.PosSemidef),(hc : C.PosSemidef)⟩ t ht
    exact ⟨Sep.scale ht ha,hb.smul ht,hc.smul ht⟩

#print axioms sep_closed
#print axioms between_dual
end Qutrit.Joint
