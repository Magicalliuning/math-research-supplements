import Contact

/-! First-order tests without a semidefinite duality oracle.
Strict positivity on the kernel implies feasibility for small positive steps.
The proof is uniform over the whole unit sphere. -/
noncomputable section
open Set Matrix Filter Topology
namespace Qutrit

def quad (A : Test) (z : V) : ℝ := z ⬝ᵥ (A *ᵥ z)

theorem quad_step (A B : Test) (z : V) (t : ℝ) :
    quad (A + t • B) z = quad A z + t * quad B z := by
  simp only [quad, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem continuous_quad (A : Test) : Continuous (quad A) := by
  unfold quad dotProduct mulVec
  simp only [dotProduct]
  fun_prop

def Inward (A B : Test) : Prop :=
  ∀ z : V, z ≠ 0 → A *ᵥ z = 0 → 0 < quad B z

theorem psd_right {A B : Test} (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hk : Inward A B) : ∀ᶠ t : ℝ in 𝓝[>] 0, (A + t • B).PosSemidef := by
  let K := Metric.sphere (0 : V) 1 ∩ {z | quad B z ≤ 0}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_le (continuous_quad B) continuous_const)
  let f : ℝ × V → ℝ := fun p => quad A p.2 + p.1 * quad B p.2
  have hf : Continuous f := (continuous_quad A |>.comp continuous_snd).add
    (continuous_fst.mul ((continuous_quad B).comp continuous_snd))
  have hpos : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨t,z⟩ ⟨(rfl : t = 0), hn, hbz⟩
    have hz : z ≠ 0 := by intro he; simp [he] at hn
    have hh : A *ᵥ z ≠ 0 := fun he => (hk z hz he).not_ge hbz
    have he := lt_of_le_of_ne (ha.dotProduct_mulVec_nonneg z)
      (Ne.symm (mt (ha.dotProduct_mulVec_zero_iff z).mp hh))
    simpa [f,quad] using he
  obtain ⟨u,v,hu,_,hu0,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_Ioi.preimage hf) hpos
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (singleton_subset_iff.mp hu0))]
    with t ht0 htu
  apply (psd_iff (ha.isHermitian.add (hb.smul (by rfl)))).mpr
  intro z
  by_cases hz : z = 0
  · simp [hz]
  let r := ‖z‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hnon : 0 < quad (A + t • B) (r • z) := by
    rw [quad_step]
    rcases le_or_gt (quad B (r • z)) 0 with h|h
    · have hmem : r • z ∈ K :=
        ⟨by simp [r, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)],h⟩
      exact huv (mk_mem_prod htu (hv hmem))
    · exact add_pos_of_nonneg_of_pos ((psd_iff ha.1).mp ha _) (mul_pos ht0 h)
  rw [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hnon
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right hnon hr.le) hr.le).le

def Allowed (x d : Spec) : Prop := ∀ i, gap x i = 0 → 0 ≤ gap d i

theorem inward_price {x w : Spec} (hx : Feasible x) (h9 : 0 < x 8)
    (hw : Supports w) (hz : price x w = 0) (d : Spec) (hd : Allowed x d)
    (ha : Inward (H x 5 6) (H d 5 6)) (hb : Inward (H x 6 5) (H d 6 5)) :
    0 ≤ price d w := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have scalar (a b : ℝ) (hp : 0 < a) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ a + t * b := by
    have hc : Continuous (fun t : ℝ => a + t*b) := by fun_prop
    exact ((hc.continuousAt.eventually (eventually_gt_nhds
      (show 0 < a + (0 : ℝ) * b by simpa using hp))).mono fun _ h => h.le).filter_mono
      nhdsWithin_le_nhds
  have hg : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ gap (move x d t) i := by
    apply eventually_all.mpr
    intro i
    simp_rw [gap_move]
    rcases (gap_nn hx i).eq_or_lt with he|he
    · exact ht.mono fun t h => add_nonneg (gap_nn hx i) (mul_nonneg h.le (hd i he.symm))
    · exact scalar _ _ he
  obtain ⟨t,ht0,ho,hp,h1,h2⟩ := (ht.and (hg.and ((scalar _ (d 8) h9).and
    ((psd_right hx.2.2.1 (H_symm d 5 6) ha).and (psd_right hx.2.2.2 (H_symm d 6 5) hb))))).exists
  have hsort : Antitone (move x d t) :=
    Fin.antitone_iff_succ_le.mpr fun i => sub_nonneg.mp (ho i)
  have hf : Feasible (move x d t) :=
    ⟨hsort,fun i => le_trans (show 0 ≤ move x d t 8 from hp) (hsort (Fin.le_last i)),
     by rwa [H_move],by rwa [H_move]⟩
  have h := hw _ hf
  rw [price_move, hz, zero_add] at h
  exact nonneg_of_mul_nonneg_right h ht0

#print axioms inward_price
end Qutrit
