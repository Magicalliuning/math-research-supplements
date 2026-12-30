import SandwichCone

/-! Dual variables are a pair P,N of positive operators such that
P−N is block-positive. The two order constraints on the lifted witness
are exactly positivity of sP and sN. -/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace Qutrit.Joint
open Wick

def firstPart (f : Both →ₗ[ℝ] ℝ) : TestFn where
  toFun A := f (A,0)
  map_add' A B := by rw [show (A+B,0) = ((A,0) : Both) + (B,0) by simp,map_add]
  map_smul' t A := by
    rw [show (t • A,0) = t • ((A,0) : Both) by simp,map_smul]; rfl

def secondPart (f : Both →ₗ[ℝ] ℝ) : TestFn where
  toFun A := -f (0,A)
  map_add' A B := by rw [show (0,A+B) = ((0,A) : Both) + (0,B) by simp,map_add,neg_add]
  map_smul' t A := by
    rw [show (0,t • A) = t • ((0,A) : Both) by simp,map_smul,smul_neg]; rfl

theorem both_eval (f : Both →ₗ[ℝ] ℝ) (A B : Op) :
    f (A,B) = firstPart f A - secondPart f B := by
  rw [show (A,B) = ((A,0) : Both)+(0,B) by simp,map_add]
  simp [firstPart,secondPart]

theorem dual_parts {f : Both →ₗ[ℝ] ℝ} (hf : ∀ p ∈ admissible, 0 ≤ f (bounds p)) :
    ∃ P N : Op, P.PosSemidef ∧ N.PosSemidef ∧ BlockPositive (P-N) ∧
      ∀ A B : Op, A.IsHermitian → B.IsHermitian →
        f (A,B) = tr (P*A) - tr (N*B) := by
  have h1 : U117.PosForm (firstPart f) := by
    intro A ha
    have he := hf (0,A,0) ⟨Sep.zero,ha,PosSemidef.zero⟩
    simpa [firstPart,bounds] using he
  have h2 : U117.PosForm (secondPart f) := by
    intro A ha
    have he := hf (0,0,A) ⟨Sep.zero,PosSemidef.zero,ha⟩
    simpa [both_eval f,bounds] using he
  obtain ⟨P,hp,hPe⟩ := U117.operator_dual _ h1
  obtain ⟨N,hn,hNe⟩ := U117.operator_dual _ h2
  have he (A B : Op) (ha : A.IsHermitian) (hb : B.IsHermitian) :
      f (A,B) = tr (P*A) - tr (N*B) := by
    rw [both_eval,hPe _ ha,hNe _ hb]
    rfl
  refine ⟨P,N,hp,hn,⟨hp.1.sub hn.1,?_⟩,he⟩
  intro a b
  let v := productVec a b
  have hh := hf (outer v,0,0) ⟨Sep.product a b,PosSemidef.zero,PosSemidef.zero⟩
  have ht : 0 ≤ tr ((P-N) * outer v) := by
    rw [Matrix.sub_mul,map_sub,← he _ _ (outer_hermitian _) (outer_hermitian _)]
    simpa [bounds] using hh
  change 0 ≤ ((P-N)*outer v).trace.re at ht
  rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at ht
  exact ht

theorem lift_psd {P N : Op} (hp : P.PosSemidef) (hn : N.PosSemidef)
    (hb : BlockPositive (P-N)) {s : ℝ} (hs : 0 ≤ s) :
    Lift s (P-N) (P-(1-s) • N) := by
  refine ⟨hb,hp.1.sub (hn.1.smul (by rfl)),?_,?_⟩
  · rw [show P-(1-s) • N-(P-N) = s • N by module]
    exact hn.smul hs
  · rw [show P-(1-s) • N-(1-s) • (P-N) = s • P by module]
    exact hp.smul hs

theorem between_of_lift {R : Op} (hr : R.IsHermitian) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ W Y, Lift s W Y → 0 ≤ pairing Y R) : Between R s := by
  apply (between_dual ..).mpr
  intro f hf
  obtain ⟨P,N,hp,hn,hb,he⟩ := dual_parts hf
  have hh := h _ _ (lift_psd hp hn hb hs)
  rw [he _ _ hr (hr.smul (by rfl)),Matrix.mul_smul]
  change 0 ≤ tr ((P-(1-s) • N)*R) at hh
  rwa [Matrix.sub_mul,Matrix.smul_mul,map_sub] at hh

theorem Universal.between {s : ℝ} (h : Universal s) (hs : 0 ≤ s) (ht : s ≤ 1)
    {x : Spec} (hx : Feasible x) {V : Frame} (hv : Unitary V) : Between (orbit V x) s :=
  between_of_lift (orbit_herm ..) hs fun _ _ hl => h.support_lift ht hl _ hx _ hv

#print axioms dual_parts
#print axioms Universal.between
end Qutrit.Joint
