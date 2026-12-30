import hankel.Forms

/-! Determinants for the actual inverse inequality, including singular laws. -/
noncomputable section
namespace Clone2.Hankel
open Matrix Set Clone2.Physical Clone2.Duality
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {m : ℕ}

def lower (s : ℝ) (m : ℕ) (z : Datum Pt) : Sq m :=
  build s m (z.2-lin (inverse s) z.1) (inverse s) z.1

theorem lower_nonneg (hs : 2 < s) {z : Datum Pt} (hμ : positive z.1)
    (h : lin (inverse s) z.1 ≤ z.2) (m : ℕ) : 0 ≤ (lower s m z).det := by
  apply accretive
  intro v
  rw [lower,quadratic]
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
    (Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (hμ x) ?_) (sq_nonneg _)))
  exact div_nonneg zero_le_one (sub_nonneg.mpr (x.property.2.trans hs.le))

def sample (s : ℝ) (f : Fin m → Pt) : Coef m :=
  Fin.cons 0 (fun j => s-(f j).val)

theorem sample_injective (hs : 2 < s) {f : Fin m → Pt} (hf : Function.Injective f) :
    Function.Injective (sample s f) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · intro h
    simp only [sample,Fin.cons_zero,Fin.cons_succ] at h
    exact False.elim ((sub_pos.mpr ((f _).property.2.trans_lt hs)).ne h)
  · intro h
    simp only [sample,Fin.cons_zero,Fin.cons_succ] at h
    exact False.elim ((sub_pos.mpr ((f _).property.2.trans_lt hs)).ne' h)
  · intro h
    simp only [sample,Fin.cons_succ] at h
    exact congrArg Fin.succ (hf (Subtype.ext (by linarith)))

theorem zero_eval (v : Coef m) : powVec m 0 ⬝ᵥ v = v 0 := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp [powVec]

theorem interpolate (hs : 2 < s) {f : Fin m → Pt} (hf : Function.Injective f) :
    ∃ u : Coef m, u 0 = 1 ∧ ∀ i, powVec m (s-(f i).val) ⬝ᵥ u = 0 := by
  let V := vandermonde (sample s f)
  have hp : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (sample_injective hs hf)
  have hu : IsUnit V := V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)
  obtain ⟨u,he⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) (Pi.single 0 1)
  refine ⟨u,?_,?_⟩
  · have h := congrFun he 0
    change powVec m 0 ⬝ᵥ u = (Pi.single 0 1 : Coef m) 0 at h
    simpa [zero_eval] using h
  · intro i
    have h := congrFun he i.succ
    change powVec m (s-(f i).val) ⬝ᵥ u = (Pi.single 0 1 : Coef m) i.succ at h
    simpa [Pi.single_apply] using h

theorem lower_neg (hs : 2 < s) {z : Datum Pt} (hμ : positive z.1)
    (h : z.2 < lin (inverse s) z.1) : (lower s z.1.support.card z).det < 0 := by
  classical
  let m := z.1.support.card
  let e : Fin m ≃ z.1.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe z.1.support)).symm
  let f : Fin m → Pt := fun i => (e i).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨u,hu,hv⟩ := interpolate hs hi
  have hQ : u ⬝ᵥ (lower s m z *ᵥ u) < 0 := by
    rw [lower,quadratic,hu,one_pow,mul_one]
    have hz (x : Pt) (hx : x ∈ z.1.support) : powVec m (s-x.val) ⬝ᵥ u = 0 := by
      obtain ⟨i,he⟩ := e.surjective ⟨x,hx⟩
      simpa [f,he] using hv i
    rw [Finset.sum_eq_zero (fun x hx => by rw [hz x hx];ring),add_zero]
    exact sub_neg.mpr h
  apply det_neg (symmetric s _ _ _) _ hu hQ
  intro v hv0 hvn
  have hn : ∃ i, powVec m (s-(f i).val) ⬝ᵥ v ≠ 0 := by
    by_contra! he
    apply (det_vandermonde_ne_zero_iff.mpr (sample_injective hs hi))
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hvn,funext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (zero_eval v).trans hv0
    | succ j => exact he j
  obtain ⟨i,hvi⟩ := hn
  have hp (x : Pt) : 0 < inverse s x :=
    div_pos zero_lt_one (sub_pos.mpr (x.property.2.trans_lt hs))
  have hmem : f i ∈ z.1.support := (e i).property
  have hpos := lt_of_le_of_ne (hμ (f i)) (Finsupp.mem_support_iff.mp hmem).symm
  rw [quadratic,hv0,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact Finset.sum_pos' (fun x _ => mul_nonneg (mul_nonneg (hμ x) (hp x).le) (sq_nonneg _))
    ⟨f i,hmem,mul_pos (mul_pos hpos (hp _)) (sq_pos_of_ne_zero hvi)⟩

theorem actual (hs : 2 < s) :
    (omega2 ≤ (4+s)/16 ↔ ∀ z ∈ PhysPairs s, ∀ m, 0 ≤ (lower s m z).det) ∧
    (omega2 ≤ (4+s)/16 ↔ ∀ z ∈ PhysPairs s, 0 ≤ (lower s z.1.support.card z).det) := by
  have f (h : omega2 ≤ (4+s)/16) (z : Datum Pt) (hz : z ∈ PhysPairs s) :=
    lower_nonneg hs (PhysPairs_positive s z hz) ((omega2_le_iff_physPairs hs).mp h z hz)
  have g (h : ∀ z ∈ PhysPairs s, 0 ≤ (lower s z.1.support.card z).det) :
      omega2 ≤ (4+s)/16 := by
    rw [omega2_le_iff_physPairs hs]
    intro z hz
    by_contra! hbad
    exact (lower_neg hs (PhysPairs_positive s z hz) hbad).not_ge (h z hz)
  exact ⟨⟨f,fun h => g (fun z hz => h z hz _)⟩,⟨fun h z hz => f h z hz _,g⟩⟩

end Clone2.Hankel
