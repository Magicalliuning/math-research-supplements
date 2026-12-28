import BallSharp
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave
open Witness Edge
noncomputable section


open Contact

theorem critical_stability {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {v : Vec} (hu : star v ⬝ᵥ v=1)
    (hv : rowPT (1+r • P) *ᵥ v=0) {Z : Op} (hz : Normal Z) :
    rad p r * purity (Z-rowPT (ket v)) ≤ 2*(Z*(1+r • P)).trace.re :=
  (at_unit_kernel h hp hu hv).stability hz

theorem fixed_support {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hc : CanonicalCut p P) {W Z : Op} (hw : Supporting P r W) (hz : Supporting P r Z) : W=Z := by
  obtain ⟨_,he⟩ := at_cut h hc
  exact (he.unique hw.1 hw.2).trans (he.unique hz.1 hz.2).symm

theorem dual_of_ket (v : Vec) (X : Op) (hx : PPT X) :
    0 ≤ (rowPT (ket v)*X).trace.re := by
  rw [pt_bilinear]
  exact positive_pair (ket_pos v) hx.2

/-- At any singular cut, the inner tangent balls of the separable and PPT cones
    are identical. Both their centres and their maximal radius are explicit. -/
theorem cone_balls {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {v : Vec} (hu : star v ⬝ᵥ v=1)
    (hv : rowPT (1+r • P) *ᵥ v=0) (C : Op) (s : ℝ) :
    (Tangent PPT (1+r • P) C 0 s ↔
      0≤s ∧ s≤rad p r ∧ C=(1+r • P)+s • rowPT (ket v)) ∧
    (Tangent Sep (1+r • P) C 0 s ↔
      0≤s ∧ s≤rad p r ∧ C=(1+r • P)+s • rowPT (ket v)) := by
  simpa only [centre,axis,zero_smul,sub_zero] using
    (balls (C:=C) (s:=s) (at_unit_kernel h hp hu hv) (dual_of_ket v) (b:=0) (Or.inl rfl))

/-- For density matrices the slice has trace one, centre displacement
    s(W−I/9), and squared radius 8s²/9. -/
theorem state_balls {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) {v : Vec} (hu : star v ⬝ᵥ v=1)
    (hv : rowPT (1+r • P) *ᵥ v=0) (C : Op) (s : ℝ) :
    (Tangent PPT (rayState p r P) C (1/9) s ↔
      0≤s ∧ s≤rad p r/(9+(p:ℝ)*r) ∧ C=centre (rayState p r P) (rowPT (ket v)) (1/9) s) ∧
    (Tangent Sep (rayState p r P) C (1/9) s ↔
      0≤s ∧ s≤rad p r/(9+(p:ℝ)*r) ∧ C=centre (rayState p r P) (rowPT (ket v)) (1/9) s) :=
  balls (at_density h hp hu hv) (dual_of_ket v) (Or.inr rfl)

/-- Direct equality case for the entire PPT-critical orbit. There is no
    assumption of absolute separability and no SOS decision is used. -/
theorem direct_support {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    {v : Vec} (hu : star v ⬝ᵥ v=1) (hv : rowPT (1+r • P) *ᵥ v=0) (W : Op) :
    Supporting P r W ↔ W = rowPT (ket v) := by
  have hs := pure_support hu hv
  exact ⟨fun hw => fixed_support h (to_cut h hp ⟨v,hu,hv⟩) hw hs, fun e => e.symm ▸ hs⟩

theorem critical_face {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    (hc : EndsAt PPT P r) :
    (rowPT (1+r • P)).rank = 8 ∧
    Short.Pieces (Short.count p) (rayState p r P) ∧
    Sep (rayState p r P) ∧
    EndsAt Sep P r ∧ (∃! W, Supporting P r W) := by
  have C := (fixed_ppt_direct h hp).mp hc
  have K := cut_singular h C
  have H := Short.at_kernel h hp K
  obtain ⟨v,hu,hv⟩ := K
  refine ⟨(rank_at_cut h hp).1 C,H.1,H.2,fun t ht s => hc t ht (sep_ppt s),?_⟩
  exact ⟨_,pure_support hu hv,fun W hw => (direct_support h hp hu hv W).mp hw⟩

end
end Wave
#print Wave.critical_face
#print axioms Wave.fixed_support
#print axioms Wave.direct_support
#print axioms Wave.critical_face
#print axioms Wave.critical_stability
#print axioms Wave.cone_balls
#print axioms Wave.state_balls

