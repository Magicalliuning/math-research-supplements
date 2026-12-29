import SchmidtBound

/-! Hildebrand, quant-ph/0502170, Corollary 4, n=3. See also the prior
Lean sufficiency result QutritHildebrandSufficiency in trureturing.
Here the frame is rectangular in its index types and the transpose acts
on Alice. Both directions include arbitrary complex vectors and zero roots. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit
open Schmidt Wick

def APPT (x : Spec) : Prop := ∀ U : Frame, Unitary U → (revA (orbit U x)).PosSemidef

theorem hermitian_PPT (M : Op) (h : M.IsHermitian) :
    (revA M).PosSemidef ↔ ∀ v : Ket, 0 ≤ pairing (revA M) (outer v) := by
  have he (A : Op) (v : Ket) : pairing A (outer v) = U117.energy A v := by
    change (A*outer v).trace.re = _
    rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl
  simp only [he]
  exact ⟨fun hp => U117.energy_nonneg hp,fun hp => U117.psd_of_energy (rev_herm h) hp⟩

theorem pencil_56 (x : Spec) (s : Tri → ℝ) :
    2 * (∑ i, x i * eigValues s i) = s ⬝ᵥ (H x 5 6 *ᵥ s) := by
  norm_num [H,mulVec,dotProduct,eigValues,Fin.sum_univ_succ]
  ring!

theorem pencil_65 (x : Spec) (s : Tri → ℝ) :
    2 * (∑ i, x i * (eigValues s ∘ midSwap) i) = s ⬝ᵥ (H x 6 5 *ᵥ s) := by
  have he : eigValues s ∘ midSwap =
      ![-s 0*s 1,-s 0*s 2,-s 1*s 2,s 2^2,s 1*s 2,s 1^2,s 0*s 2,s 0*s 1,s 0^2] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  norm_num [H,mulVec,dotProduct,Fin.sum_univ_succ]
  ring!

theorem reordered_orbit (V : Frame) (w : Spec) (σ : Equiv.Perm (Fin 9)) :
    orbit (V.submatrix id σ) (w ∘ σ) = orbit V w := by
  rw [expansion,expansion]
  exact Equiv.sum_comp σ fun i => w i • outer (V.col i)

theorem necessary_tests {x : Spec} (h : APPT x) :
    (H x 5 6).PosSemidef ∧ (H x 6 5).PosSemidef := by
  let a := fun i : Tri => (Pi.single i 1 : LocalVec)
  have ha : iso a := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [ip,a,dotProduct,Pi.single_apply]
    · simp [ip,a,dotProduct,Pi.single_apply,hij,Ne.symm hij]
  have key (s : Tri → ℝ) (σ : Equiv.Perm (Fin 9)) :
      0 ≤ ∑ i, x i * (eigValues s ∘ σ) i := by
    let v : Ket := ∑ i, s i • productVec (a i) (a i)
    let V := eigFrame a a
    let U := V.submatrix id σ
    have hu : Unitary U := (eig_iso ha ha).reorder σ
    have hv := (hermitian_PPT _ (orbit_herm U x)).mp (h U hu) v
    have hv' : revA (outer v) = orbit U (eigValues s ∘ σ) :=
      (pt_spectral (a:=a) (b:=a) (s:=s) rfl).trans (reordered_orbit V _ σ).symm
    rw [pt_adjoint,hv',pairing_switch,spectral_equal hu] at hv
    exact hv
  constructor
  · apply (psd_iff (H_symm ..)).mpr
    intro s
    rw [← pencil_56]
    exact mul_nonneg (by norm_num) (key s (Equiv.refl _))
  · apply (psd_iff (H_symm ..)).mpr
    intro s
    rw [← pencil_65]
    exact mul_nonneg (by norm_num) (key s midSwap)

theorem projector_nonneg {x : Spec} (hx : Feasible x) {U : Frame} (hu : Unitary U)
    {v : Ket} (hv : star v ⬝ᵥ v = 1) :
    0 ≤ pairing (revA (orbit U x)) (outer v) := by
  obtain ⟨a,b,s,ha,hb,hs,hn,_,he⟩ := decomposition v hv
  let σ := Tuple.sort (eigValues s)
  have h1 := (eig_iso ha hb).reorder σ
  rw [pt_adjoint,pt_spectral he,pairing_switch,← reordered_orbit (eigFrame a b) _ σ]
  apply le_trans _ (spectral_lower h1 hu hx.1 (Tuple.monotone_sort _))
  have hp : 0 ≤ s ⬝ᵥ (H x 5 6 *ᵥ s) := (psd_iff hx.2.2.1.1).mp hx.2.2.1 s
  have hq : 0 ≤ s ⬝ᵥ (H x 6 5 *ᵥ s) := (psd_iff hx.2.2.2.1).mp hx.2.2.2 s
  rcases sorted_coeff hs hn with h|h
  · rw [h]; linarith only [pencil_56 x s,hp]
  · rw [h]; linarith only [pencil_65 x s,hq]

theorem sufficient_tests {x : Spec} (hx : Feasible x) : APPT x := by
  intro U hu
  apply (hermitian_PPT _ (orbit_herm U x)).mpr
  intro v
  by_cases hz : v = 0
  · simp [hz,outer]
  have hp : 0 < U117.sqLen v :=
    pow_pos (norm_pos_iff.mpr (fun e => hz (congrArg
      (fun t : EuclideanSpace ℂ Ix => t.ofLp) e))) _
  obtain ⟨h1,h2⟩ := Zeta2.unit_normalize hp (U117.sqLen_dot v)
  have he := projector_nonneg hx hu h1
  have hscale (r : ℝ) (w : Ket) : outer (r • w) = r^2 • outer w := U117.mark_scale r w
  conv_rhs => rw [← h2,hscale,map_smul]
  exact mul_nonneg (sq_nonneg _) he

theorem hildebrand_iff {x : Spec} (ho : Antitone x) (hn : ∀ i, 0 ≤ x i) :
    APPT x ↔ Feasible x :=
  ⟨fun h => ⟨ho,hn,necessary_tests h⟩,sufficient_tests⟩

theorem Sep.ppt {A : Op} (h : Sep A) : (revA A).PosSemidef := by
  induction h with
  | zero => exact PosSemidef.zero
  | product a b =>
    change (revA (U117.dy (productVec a b) (productVec a b))).PosSemidef
    rw [flip_dy]
    exact posSemidef_vecMulVec_self_star _
  | add _ _ hx hy => exact hx.add hy
  | scale hr _ hx => exact hx.smul hr

theorem orbit_equivalence :
    Problem ↔ ∀ x : Spec, Antitone x → (∀ i, 0 ≤ x i) → total x = 1 → (APPT x ↔ ASep x) := by
  constructor
  · intro h x ho hn ht
    exact ⟨fun hp => h x ((hildebrand_iff ho hn).mp hp) ht,fun hs U hu => (hs U hu).ppt⟩
  · intro h x hx ht
    exact (h x hx.1 hx.2.1 ht).mp (sufficient_tests hx)

#print axioms hildebrand_iff
#print axioms orbit_equivalence
end Qutrit
