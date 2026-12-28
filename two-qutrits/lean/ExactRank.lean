import DirectKernel
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave
open Witness Edge
noncomputable section

theorem rank_at_cut {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P) :
    (CanonicalCut p P → (rowPT (1+r • P)).rank=8) ∧
    (¬ CanonicalCut p P → (rowPT (1+r • P)).rank=9) := by
  let M := rowPT (1+r • P)
  have eq := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at eq
  change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 9 at eq
  constructor
  · intro hc
    obtain ⟨v,hv,he⟩ := cut_singular h hc
    have hn : v≠0 := by
      intro hz
      simp [hz] at hv
    have hker : LinearMap.ker M.mulVecLin = Submodule.span ℂ {v} := by
      apply le_antisymm
      · intro w hw
        obtain ⟨a,ha⟩ := kernel_line_direct h P hp v hv he w ((LinearMap.mem_ker.mp hw) : M *ᵥ w=0)
        exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr he)
    rw [hker,finrank_span_singleton hn] at eq
    change M.rank=8
    omega
  · intro hc
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      refine le_bot_iff.mp ?_
      intro w hw
      have hz : M *ᵥ w=0 := LinearMap.mem_ker.mp hw
      rcases (mass_nonneg w).eq_or_lt with he|he
      · rw [mass_zero he.symm]
        exact zero_mem _
      have hu := (unit_normalize he (dot_mass w)).1
      refine False.elim (hc (to_cut h hp ⟨_,hu,?_⟩))
      change M *ᵥ (√(mass w))⁻¹ • w=0
      rw [Matrix.mulVec_smul,hz,smul_zero]
    rw [hker] at eq
    simpa using eq

theorem ray_model {P U : Op} {s : Idx → ℝ} (hu : ortho U)
    (he : rowPT P=model U s) (t : ℝ) :
    rowPT (1+t • P)=model U (fun i => 1+t*s i) := by
  have b : rowPT (1+t • P)=1+t • rowPT P := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [rowPT,Matrix.one_apply,eq_comm (a:=a) (b:=i)]
  have hd : diagonal (fun i => ((1+t*s i:ℝ):ℂ)) =
      1+t • diagonal (fun i => (s i:ℂ)) := by
    ext i j
    by_cases e : i=j
    · subst j
      simp [Complex.real_smul]
    · simp [e]
  rw [b,he,model,model,hd,Matrix.mul_add,mul_one,Matrix.add_mul,hu.2,Matrix.mul_smul,Matrix.smul_mul]

/-- The partial transpose test on an individual projection reduces exactly to its
    least eigenvalue. This statement holds for arbitrary rank. -/
theorem ppt_by_least {p : ℕ} {P U : Op} {s : Idx → ℝ} {e : Nine ≃ Idx}
    (hp : IsProjection p P) (hs : Sorted (rowPT P) U e s) {t : ℝ} (ht : 0 ≤ t) :
    PPT (1+t • P) ↔ 0 ≤ 1+t*s (e (Fin.last 8)) := by
  have hm := ray_model hs.un hs.out t
  constructor
  · intro H
    have h := (Complex.nonneg_iff.mp
      (H.2.dotProduct_mulVec_nonneg (colV U (e (Fin.last 8))))).1
    rwa [hm,model_col hs.un,Complex.ofReal_re] at h
  · intro ha
    refine ⟨PosSemidef.one.add ((project_pos hp.1 hp.2.1).smul ht),?_⟩
    rw [hm,model]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply posSemidef_diagonal_iff.mpr
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact Complex.nonneg_iff.mpr ⟨ha.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hs.sorted (Fin.le_last j)) ht) _),rfl⟩

theorem fixed_ppt_direct {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) : EndsAt PPT P r ↔ CanonicalCut p P := by
  have hr := at_positive h
  refine ⟨fun H => ?_,fun hc => singular_ends hr (cut_singular h hc)⟩
  have hppt : AllPPT p r := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ppt4 hr.le le_rfl
    · exact ppt5 hr.le le_rfl
    · exact ppt6 hr.le le_rfl
  obtain ⟨U,e,s,hs⟩ := sorted_exists (pt_hermitian hp.1)
  have hx := (ppt_by_least hp hs hr.le).mp (hppt P hp.1 hp.2.1 hp.2.2)
  rcases hx.eq_or_lt with hz|hz
  · refine to_cut h hp ⟨_,unit_col hs.un (e (Fin.last 8)),?_⟩
    rw [ray_model hs.un hs.out,model_eigen hs.un,← hz,Complex.ofReal_zero,zero_smul]
  · obtain ⟨t,ht,ha⟩ := increase hz
    exact False.elim (H _ ht ((ppt_by_least hp hs (hr.trans ht).le).mpr ha))

end
end Wave
#print axioms Wave.kernel_line_direct
#print axioms Wave.rank_at_cut
#print axioms Wave.ppt_by_least
#print axioms Wave.fixed_ppt_direct
