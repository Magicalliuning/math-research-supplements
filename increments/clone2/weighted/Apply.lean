import weighted.Tree

/-! Reusing the nonnegative block reduction from sos.FastBridge
    with a separate price for each type of accepted vector. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical Clone2.SOS.Fast
open scoped ComplexOrder BigOperators InnerProductSpace

theorem omega2_le_charged
    (d : ℕ) (scale : ℕ) (hscale : 0 < scale)
    (tagVT : ValTree TagN) (certs : ℕ → CertTree) (buckets : ℕ → KeyTree)
    (hbuckets : (fun i => (certs i).toKeyTree) = buckets)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (ht0 : tagVT.get d 0 = (0, 0, [], []))
    (ht1 : tagVT.get d 1 = (1, 1, [], []))
    (objT : IntTree) (hobj : evalFastObjS d buckets scale = some objT)
    (blocks : List (FastBlock × IntTree))
    (hblks : ∀ p ∈ blocks, p.1.valid = true ∧
      evalFastBlockS d buckets p.1.rows = some p.2)
    (finalT : IntTree)
    (hmerge : blocks.foldl (fun acc p => acc.merge p.2) objT = finalT)
    (upper : ℝ) (hupper_nn : 0 ≤ upper)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hub : ((max (ledger u v d tagVT finalT).1 (ledger u v d tagVT finalT).2 : ℤ) : ℝ) ≤
      upper * (8 * (scale : ℝ) ^ 2 * (WordBound.scale u v : ℝ))) :
    Clone2.Physical.omega2 ≤ upper := by
  subst hbuckets
  have hs_eq : (4 + (16 * upper - 4)) / 16 = upper := by ring
  rw [← hs_eq, omega2_le_iff_gameBound, gameBound_iff_pure]
  intro dA dB _ _ U V hU hV ψ hψ
  rw [hs_eq]
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  let p : ℝ := (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
  have hp_nn : 0 ≤ p := by
    change 0 ≤ (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
    rw [payoff_eq_sum_norm_sq hU hV]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hobj_wf, hobj_ev⟩ := evalFastObjS_sound hU hV ψ d tagVT certs hcerts scale objT hobj
  have hfold : ∀ (bs : List (FastBlock × IntTree)) (acc : IntTree),
      acc.wf d → (∀ q ∈ bs, q.1.valid = true ∧ evalFastBlockS d (fun i => (certs i).toKeyTree) q.1.rows = some q.2) →
      (bs.foldl (fun a q => a.merge q.2) acc).wf d ∧
      acc.eval M d 0 1 ≤ (bs.foldl (fun a q => a.merge q.2) acc).eval M d 0 1 := by
    intro bs; induction bs with
    | nil => intro acc hwf _; exact ⟨hwf, le_refl _⟩
    | cons q qs ih =>
      intro acc hwf hbs
      have hq := hbs q (List.mem_cons_self ..)
      have hqs : ∀ z ∈ qs, z.1.valid = true ∧ evalFastBlockS d (fun i => (certs i).toKeyTree) z.1.rows = some z.2 :=
        fun z hz => hbs z (List.mem_cons_of_mem _ hz)
      obtain ⟨hq_wf, hq_nn⟩ := evalFastBlockS_nonneg hU hV ψ d tagVT certs hcerts q.1 hq.1 q.2 hq.2
      have hm_wf := IntTree.wf_merge d acc q.2 hwf hq_wf
      obtain ⟨hf_wf, hf_le⟩ := ih (acc.merge q.2) hm_wf hqs
      refine ⟨hf_wf, ?_⟩
      simp only [List.foldl_cons]
      have hstep : acc.eval M d 0 1 ≤ (acc.merge q.2).eval M d 0 1 := by
        rw [IntTree.eval_merge M d 0 1 acc q.2 hwf hq_wf]; linarith
      exact hstep.trans hf_le
  obtain ⟨hfinal_wf, hge⟩ := hfold blocks objT hobj_wf hblks
  rw [hmerge] at hfinal_wf hge
  have hlb : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ finalT.eval M d 0 1 := by
    have hcs := symMom_cauchy_schwarz hU hV ψ hψ
    have h1 : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ objT.eval M d 0 1 := by
      rw [hobj_ev]; nlinarith [sq_nonneg (scale : ℝ)]
    exact h1.trans hge
  have hM0 : M 0 = symMom U V ψ 0 0 [] [] := by simp [M, ht0, evalTagN]
  have hM1 : M 1 = symMom U V ψ 1 1 [] [] := by simp [M, ht1, evalTagN]
  have hM0_nn : 0 ≤ M 0 := by rw [hM0]; exact symMom_00_nonneg U V ψ
  have hM1_nn : 0 ≤ M 1 := by rw [hM1]; exact symMom_11_nonneg U V ψ
  let L := ledger u v d tagVT finalT
  let D := WordBound.scale u v
  have hD : 0 < (D:ℝ) := by unfold D; rw [scale_cast]; positivity
  have hfee (k : ℕ) : (D:ℝ)*|M k| ≤
      value (M 0) (M 1) (tagPrices u v (tagVT.get d k)) := by
    rw [hM0,hM1]
    exact tag_caps hU hV ψ u v _
  have ht : (D:ℝ) * finalT.eval M d 0 1 ≤ value (M 0) (M 1) L :=
    total_bound (fee:=fun k => tagPrices u v (tagVT.get d k)) hD.le hfee d 0 1 finalT
  have hcap := (mul_le_mul_of_nonneg_left hlb hD.le).trans
    (ht.trans (value_le hM0_nn hM1_nn L))
  rw [hM0,hM1,symMom_00_add_11 hU hV ψ] at hcap
  change (D:ℝ) * (16 * (scale:ℝ)^2 * p^2) ≤
    ((max L.1 L.2 : ℤ) : ℝ) * (2*p) at hcap
  change p ≤ upper
  rcases hp_nn.eq_or_lt with hp|hp
  · exact hp.symm.le.trans hupper_nn
  have hlin := hcap.trans (mul_le_mul_of_nonneg_right hub (show 0 ≤ 2*p by positivity))
  change (D:ℝ)*(16*(scale:ℝ)^2*p^2) ≤ upper*(8*(scale:ℝ)^2*(D:ℝ))*(2*p) at hlin
  apply (mul_le_mul_iff_right₀ (show 0 < (D:ℝ)*16*(scale:ℝ)^2*p by positivity)).mp
  linarith only [hlin]

end Clone2.SOS.WordBound
