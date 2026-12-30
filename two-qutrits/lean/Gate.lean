import CapInput
import Extrapolate
import Standardize
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def Excludes (k : ℕ) (B : Band) (D : List CapRow) : Prop :=
  ∀ W Q : Op, Common k W Q → BP W → W*Q=Q*W → (stepP k:ℝ)*purity W ≤ B.purityMax →
    ∀ row ∈ D, 0 ≤ corrected k B (rowPT W) row → False

def InnerExcludes (k : ℕ) : Prop :=
  ∀ X Q : Op, ∀ a, EdgeTest k X Q a → ShapeOK a → inner k a → False

def Gate (k : ℕ) (t : ℝ) (B : Band) : Prop :=
  ∀ W Q : Op, ∀ a L, ShapeOK a → Angular k W Q a L → 1+t⁻¹ < (W*Q).trace.re →
    window k B (purity W) L → False

theorem gate {k : ℕ} {t : ℝ} {B : Band} {D : List CapRow}
    (ht : PureUpper k t) (hl : 0 ≤ B.lo) (h : capCover k B D)
    (hc : Excludes k B D) (hf : InnerExcludes k) : Gate k t B := by
  intro W Q a L hs hp hq hw
  rcases cap_alternative h hs with ⟨he,hi⟩|⟨r,hr,hm⟩
  · have h0 : threshold k ≤ L := by
      rw [threshold,div_le_iff₀ (step_pos k),mul_comm,← he]
      exact hw.1
    obtain ⟨X,hx⟩ := extrapolate hs hp ht hq h0
    exact hf X Q a hx hs hi
  · exact hc W Q hp.toCommon hp.block hp.commute hw.2.2 r hr (correct_nonneg hs hp hw hl hm)

theorem max_to_edge {k : ℕ} {t : ℝ} (hk : k=4 ∨ k=5) (ha : price k ≤ 1+t⁻¹)
    (h : ¬ Upper k (1+t⁻¹)) :
    ∃ W Q U e s, MaxPair k W Q ∧ W*Q=Q*W ∧ Sorted (rowPT W) U e s ∧
      1+t⁻¹ < (W*Q).trace.re ∧ price k < (W*Q).trace.re := by
  unfold Upper at h
  push Not at h
  obtain ⟨X,Y,hx,hy,hh,hr,ht⟩ := h
  have hY : Proj k Y := proj_iff.mpr ⟨hy,hh,hr⟩
  obtain ⟨W,P,hm,he⟩ := max_pair hx hY
  obtain ⟨_,_,_,Q,_,hq,hc,_,hs⟩ := sort_pair hk hm
  obtain ⟨U,e,s,h0⟩ := sorted_exists (normal_pt hq.1).1.1
  have h1 := ht.trans_le (he.trans hs)
  exact ⟨W,Q,U,e,s,hq,hc,h0,h1,ha.trans_lt h1⟩


end
end Wave.Edge

#print axioms Wave.Edge.max_to_edge
#print axioms Wave.Edge.gate
