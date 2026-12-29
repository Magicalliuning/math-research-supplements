import BallWitness
import ExactRank
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem sep_pull (U V : Mat) {A : Op} (ha : Sep A) :
    Sep ((U ⊗ₖ V)ᴴ*A*(U ⊗ₖ V)) := by
  induction ha with
  | product a b =>
    rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    exact Sep.product (a.conjTranspose_mul_mul_same U) (b.conjTranspose_mul_mul_same V)
  | add _ _ a b =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact Sep.add a b
  | scale hs _ ha =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Sep.scale hs ha

theorem Extremal.pull {A W : Op} {R : ℝ} (h : Extremal A W R)
    {U V : Mat} (hu : ortho U) (hv : ortho V) :
    Extremal ((U ⊗ₖ V)ᴴ*A*(U ⊗ₖ V)) ((U ⊗ₖ V)ᴴ*W*(U ⊗ₖ V)) R := by
  have hl := kron_ortho hu hv
  refine ⟨h.good,sep_pull U V h.state,normal_action h.normal hu hv,?_,?_,?_,?_⟩
  · rw [purity,movepair hl,ortho_trace hl]; exact h.full
  · rw [movepair hl,ortho_trace hl]; exact h.touch
  · have hs := sep_pull U V h.rest
    rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,mul_one,hl.1] at hs
  obtain ⟨B,hb,ht,hp,hw,he⟩ := h.stop
  refine ⟨_,hb.conjTranspose_mul_mul_same (U ⊗ₖ V),(ortho_trace hl _).trans ht,?_,?_,?_⟩
  · rw [purity,movepair hl,ortho_trace hl]; exact hp
  · rw [movepair hl,ortho_trace hl]; exact hw
  · rw [movepair hl,movepair hl,ortho_trace hl,ortho_trace hl]; exact he

theorem Extremal.scale {A W : Op} {R : ℝ} (h : Extremal A W R)
    {s : ℝ} (hs : 0<s) : Extremal (s • A) W (s*R) := by
  refine ⟨mul_pos hs h.good,Sep.scale hs.le h.state,h.normal,h.full,?_,?_,?_⟩
  · rw [Matrix.mul_smul,tr_real_scale,h.touch,mul_zero]
  · simpa only [smul_sub,smul_smul] using Sep.scale hs.le h.rest
  obtain ⟨B,hb,ht,hp,hw,he⟩ := h.stop
  refine ⟨B,hb,ht,hp,hw,?_⟩
  rw [Matrix.mul_smul,tr_real_scale,he,mul_assoc]

theorem at_cut {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hc : CanonicalCut p P) : ∃ W : Op, Extremal (1+r • P) W (rad p r) := by
  obtain ⟨U,V,hU,hV,hb⟩ := hc
  have hu := ortho_of_cols hU
  have hv := ortho_of_cols hV
  have hU' : ortho Uᴴ := ortho_of_cols (by rw [conjTranspose_conjTranspose,hu.2])
  have hV' : ortho Vᴴ := ortho_of_cols (by rw [conjTranspose_conjTranspose,hv.2])
  have hl := kron_ortho hu hv
  have ht := (canonical h).pull hU' hV'
  rw [← conjTranspose_kronecker,conjTranspose_conjTranspose,← hb,
    ← move_ray r P hl,← Matrix.mul_assoc,← Matrix.mul_assoc,hl.2,one_mul,Matrix.mul_assoc,
    hl.2,mul_one] at ht
  exact ⟨_,ht⟩

theorem at_unit_kernel {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {v : Vec} (hu : star v ⬝ᵥ v=1) (hv : rowPT (1+r • P) *ᵥ v=0) :
    Extremal (1+r • P) (rowPT (ket v)) (rad p r) := by
  obtain ⟨W,hw⟩ := at_cut h (to_cut h hp ⟨v,hu,hv⟩)
  have hz := pure_support hu hv
  rw [hw.unique hz.1 hz.2]
  exact hw

theorem at_density {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {v : Vec} (hu : star v ⬝ᵥ v=1) (hv : rowPT (1+r • P) *ᵥ v=0) :
    Extremal (rayState p r P) (rowPT (ket v)) (rad p r/(9+(p:ℝ)*r)) := by
  have hr := at_positive h
  rw [div_eq_inv_mul]
  exact (at_unit_kernel h hp hu hv).scale (by positivity)

end
end Wave.Contact
#print axioms Wave.Contact.Extremal.pull
#print axioms Wave.Contact.at_cut
#print axioms Wave.Contact.at_unit_kernel
#print axioms Wave.Contact.at_density

