import BoxDensity
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem diagonal_range_iff {l u : ℝ} {s : Idx → ℝ} :
    InRange l u (diagonal fun i => (s i:ℂ)) ↔ ∀ i, s i ∈ Set.Icc l u := by
  have a : (diagonal fun i => (s i:ℂ)) - l • (1:Op) =
      diagonal (fun i => ((s i-l:ℝ):ℂ)) := by
    ext i j
    by_cases e : i=j
    · subst j; simp [Complex.real_smul]
    · simp [e]
  have b : u • (1:Op) - (diagonal fun i => (s i:ℂ)) =
      diagonal (fun i => ((u-s i:ℝ):ℂ)) := by
    ext i j
    by_cases e : i=j
    · subst j; simp [Complex.real_smul]
    · simp [e]
  rw [InRange,a,b,posSemidef_diagonal_iff,posSemidef_diagonal_iff]
  constructor
  · exact fun h i => ⟨sub_nonneg.mp ((Complex.nonneg_iff.mp (h.1 i)).1),
                      sub_nonneg.mp ((Complex.nonneg_iff.mp (h.2 i)).1)⟩
  exact fun h => ⟨fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i).1,rfl⟩,
                  fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i).2,rfl⟩⟩

theorem range_model {U : Op} (hu : ortho U) {l u : ℝ} {s : Idx → ℝ} :
    InRange l u (model U s) ↔ ∀ i, s i ∈ Set.Icc l u := by
  refine ⟨fun h => diagonal_range_iff.mp ?_,fun h => (diagonal_range_iff.mpr h).push hu.1⟩
  have a := h.push (U:=Uᴴ) (by rw [conjTranspose_conjTranspose,hu.2])
  rwa [conjTranspose_conjTranspose,diag_model hu] at a

theorem range_eigenvalues {X : Op} (hx : X.IsHermitian) {l u : ℝ} :
    InRange l u X ↔ ∀ i, hx.eigenvalues i ∈ Set.Icc l u := by
  obtain ⟨hu,he⟩ := standard hx
  exact (show InRange l u X ↔ InRange l u (model hx.eigenvectorUnitary hx.eigenvalues)
    from iff_of_eq (congrArg (InRange l u) he)).trans (range_model hu)

theorem InRange.weaken {a b c d : ℝ} {X : Op} (h : InRange a b X) (hl : c ≤ a) (hu : b ≤ d) :
    InRange c d X := by
  have hid : (1:Op).PosSemidef := PosSemidef.one
  have lo := h.1.add (hid.smul (sub_nonneg.mpr hl))
  have hi := h.2.add (hid.smul (sub_nonneg.mpr hu))
  rw [show X-a • (1:Op)+(a-c) • (1:Op)=X-c • (1:Op) by module] at lo
  rw [show b • (1:Op)-X+(d-b) • (1:Op)=d • (1:Op)-X by module] at hi
  exact ⟨lo,hi⟩

theorem InRange.sum {a b c d : ℝ} {X Y : Op} (hx : InRange a b X) (hy : InRange c d Y) :
    InRange (a+c) (b+d) (X+Y) := by
  have l := hx.1.add hy.1
  have u := hx.2.add hy.2
  rw [show X-a • (1:Op)+(Y-c • (1:Op))=X+Y-(a+c) • (1:Op) by module] at l
  rw [show b • (1:Op)-X+(d • (1:Op)-Y)=(b+d) • (1:Op)-(X+Y) by module] at u
  exact ⟨l,u⟩

theorem energy_bound {Y : Op} (h : Y.IsHermitian) {b : ℝ} (hb : 0≤b)
    (ht : purity Y≤b^2) : InRange (-b) b Y := by
  obtain ⟨U,e,s,hs⟩ := sorted_exists h
  rw [hs.out,range_model hs.un]
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [(sorted_totals hs).2.1] at ht
  have a := (Finset.single_le_sum (f:=fun f => (s (e f))^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans ht
  exact abs_le.mp ((sq_le_sq₀ (abs_nonneg (s (e j))) hb).mp (by rwa [sq_abs]))

end
end Wave.Interval
#print axioms Wave.Interval.diagonal_range_iff
#print axioms Wave.Interval.range_eigenvalues
#print axioms Wave.Interval.energy_bound

