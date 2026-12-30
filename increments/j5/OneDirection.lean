import RayMinimum

/-! A rank-one minimax principle. A compact convex set of Hermitian
forms that are never negative on both vectors of an orthonormal pair
contains a PSD form
if every unit vector passes at least one member. -/
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.Ray
open U117
variable {I : Type} [Fintype I]

def OneBad (M : SqM I) : Prop :=
  ∀ u ∈ unitSet I, ∀ v ∈ unitSet I, star u ⬝ᵥ v = 0 →
    energy M u < 0 → energy M v < 0 → False

theorem mixed_energy (A B : SqM I) (t : ℝ) (z : I → ℂ) :
    energy ((1-t) • A + t • B) z = (1-t)*energy A z + t*energy B z := by
  rw [energy_add,energy_scale,energy_scale]

theorem floor_step {A B : SqM I} {r : ℝ} (hf : Floor A r)
    (hb : ∀ z ∈ unitSet I, energy A z = r → 0 ≤ energy B z) (hr : r < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Floor ((1-t) • A + t • B) (r-t*r/2) := by
  let K := unitSet I ∩ {z | energy B z ≤ r/2}
  have hk : IsCompact K := compact_unit.inter_right (isClosed_le (energy_cont B) continuous_const)
  let f := fun p : ℝ × (I → ℂ) =>
    (1-p.1)*energy A p.2 + p.1*energy B p.2 - (r-p.1*r/2)
  have hc : Continuous f := by
    have hcA := (energy_cont A).comp (continuous_snd (X:=ℝ))
    have hcB := (energy_cont B).comp (continuous_snd (X:=ℝ))
    unfold f
    fun_prop
  have hpos : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨t,z⟩ ⟨(rfl : t = 0),hz,hz'⟩
    change energy B z ≤ r/2 at hz'
    have he : r < energy A z := (hf z hz).lt_of_ne fun he =>
      (by linarith [hb z hz he.symm])
    simpa [f,sub_pos] using he
  obtain ⟨U,V,hu,_,hU,hV,huv⟩ := generalized_tube_lemma isCompact_singleton hk
    (isOpen_Ioi.preimage hc) hpos
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl,ht,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (singleton_subset_iff.mp hU))]
    with t ht0 ht1 htu
  intro z hz
  rw [mixed_energy]
  rcases le_total (energy B z) (r/2) with h|h
  · exact (sub_pos.mp (show 0 < f (t,z) from huv (mk_mem_prod htu (hV ⟨hz,h⟩)))).le
  linarith only [mul_le_mul_of_nonneg_left (hf z hz) (sub_nonneg.mpr ht1.le),
    mul_le_mul_of_nonneg_left h ht0.le]

variable [DecidableEq I]

theorem floor_psd {A : SqM I} {r : ℝ} (ha : A.IsHermitian) (hf : Floor A r) :
    (A-r • (1 : SqM I)).PosSemidef := by
  apply psd_of_energy (ha.sub (isHermitian_one.smul (by rfl)))
  intro z
  by_cases hz : z = 0
  · simp [hz,energy]
  obtain ⟨u,hu,c,_,rfl⟩ := normalize_ne hz
  rw [energy_scaled,energy_sub,energy_scale]
  apply mul_nonneg (sq_nonneg _)
  have he : energy (1 : SqM I) u = 1 := by
    rw [energy,one_mulVec,sqLen_dot,Complex.ofReal_re]; exact hu
  rw [he,mul_one]
  exact sub_nonneg.mpr (hf u hu)

theorem unique_worst {A : SqM I} {r : ℝ} (ha : A.IsHermitian) (hf : Floor A r)
    (hr : r < 0) (ho : OneBad A) {u v : I → ℂ}
    (hu : u ∈ unitSet I) (hv : v ∈ unitSet I)
    (h1 : energy A u = r) (h2 : energy A v = r) :
    ∃ c : ℂ, v = c • u := by
  let T := A-r • (1 : SqM I)
  have hp : T.PosSemidef := floor_psd ha hf
  have hz (x : I → ℂ) (hx : x ∈ unitSet I) (he : energy A x = r) :
      T *ᵥ x = 0 := by
    apply zero_energy hp
    have h : energy (1 : SqM I) x = 1 := by
      rw [energy,one_mulVec,sqLen_dot,Complex.ofReal_re]; exact hx
    unfold T; rw [energy_sub,energy_scale,h,he,mul_one,sub_self]
  let k := star u ⬝ᵥ v
  refine ⟨k,?_⟩
  by_contra hne
  obtain ⟨z,hz1,c,hc,he⟩ := normalize_ne (sub_ne_zero.mpr hne)
  have htz : T *ᵥ z = 0 := by
    have he0 : T *ᵥ (c • z) = 0 := by
      rw [← he,mulVec_sub,mulVec_smul,hz u hu h1,hz v hv h2,smul_zero,sub_zero]
    rw [mulVec_smul] at he0
    exact (smul_eq_zero.mp he0).resolve_left hc
  have horth : star u ⬝ᵥ z = 0 := by
    have hh : star u ⬝ᵥ u = 1 := by
      rw [sqLen_dot,show sqLen u = 1 from hu,Complex.ofReal_one]
    have he0 : star u ⬝ᵥ (c • z) = 0 := by
      rw [← he,dotProduct_sub,dotProduct_smul,hh,smul_eq_mul,mul_one]; exact sub_self _
    rw [dotProduct_smul] at he0
    exact (mul_eq_zero.mp he0).resolve_left hc
  have hev : energy T z = 0 := by simp [energy,htz]
  have he1 : energy (1 : SqM I) z = 1 := by
    rw [energy,one_mulVec,sqLen_dot,Complex.ofReal_re]; exact hz1
  unfold T at hev
  rw [energy_sub,energy_scale,he1,mul_one] at hev
  exact ho u hu z hz1 horth (h1.trans_lt hr) ((sub_eq_zero.mp hev).trans_lt hr)

theorem selection {K : Set (SqM I)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (hh : ∀ A ∈ K, A.IsHermitian) (ho : ∀ A ∈ K, OneBad A)
    (h : ∀ u ∈ unitSet I, ∃ B ∈ K, 0 ≤ energy B u) :
    ∃ A ∈ K, A.PosSemidef := by
  by_cases he : (unitSet I).Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨A,ha,r,hf,hmax⟩ := maximum hk hne v hv
    refine ⟨A,ha,?_⟩
    suffices hp : 0 ≤ r by
      have hs := floor_psd (hh _ ha) hf
      simpa only [sub_add_cancel] using hs.add (PosSemidef.one.smul hp)
    by_contra! hr
    obtain ⟨u,hu,hmin⟩ := compact_unit.exists_isMinOn ⟨v,hv⟩ (energy_cont A).continuousOn
    have h1 : energy A u = r := le_antisymm (hmax _ ha _ (fun _ hz => hmin hz)) (hf _ hu)
    obtain ⟨B,hb,hbu⟩ := h u hu
    have hgood (z : I → ℂ) (hz : z ∈ unitSet I) (he : energy A z = r) : 0 ≤ energy B z := by
      obtain ⟨c,rfl⟩ := unique_worst (hh _ ha) hf hr (ho _ ha) hu hz h1 he
      rw [energy_scaled]
      exact mul_nonneg (sq_nonneg _) hbu
    have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht0,ht1,he⟩ := (hl.and (ht.and (floor_step hf hgood hr))).exists
    have hmem := hc ha hb (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel (1:ℝ) t)
    have hle := hmax _ hmem _ he
    linarith only [hle,mul_neg_of_pos_of_neg ht0 hr]
  obtain ⟨A,ha⟩ := hne
  refine ⟨A,ha,psd_of_energy (hh _ ha) (fun z => ?_)⟩
  by_cases hz : z = 0
  · simp [energy,hz]
  obtain ⟨v,hv,_⟩ := normalize_ne hz
  exact (he ⟨v,hv⟩).elim

#check selection
#print axioms unique_worst
#print axioms selection
end Qutrit.Ray
