# Round 3 Clean-Room 16-Module Replay Report (2026-12-29)

- Host: `k3s-compute` (VM-203), isolated empty output directory `/nas/CodexData/agy-math/topic-23/out_replay16`
- Flags: `lean -j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false` (default 200,000 heartbeats)
- Forbidden constructs scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `maxHeartbeats`): **0 hits across all 16 files**
- Audited main theorems: **177 / 177 strictly `[propext, Classical.choice, Quot.sound]`**

```text
=== CLEAN REPLAY 16 START 2026-12-29T13:29:09Z ===
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
MOD ContactSupport rc=0 dt=16s olean=1.6M
MOD TailT2 rc=0 dt=19s olean=11M
MOD TailQuadrature rc=0 dt=20s olean=5.5M
MOD StressField rc=0 dt=18s olean=6.8M
MOD LayerCert rc=0 dt=20s olean=11M
MOD BackwardTransfer rc=0 dt=47s olean=9.0M
MOD StressFieldExt rc=0 dt=23s olean=3.5M
MOD PolyhedronBridge rc=0 dt=13s olean=3.3M
MOD FullPolyhedronQuad rc=0 dt=12s olean=4.3M
MOD MixedAreaBridge rc=0 dt=14s olean=4.1M
MOD OriginalDefBridge rc=0 dt=9s olean=1.5M
MOD FullPolyhedronQuadExt rc=0 dt=10s olean=2.6M
MOD PolyhedronT2Bridge rc=0 dt=20s olean=13M
MOD MasterV13Theorem rc=0 dt=24s olean=5.3M
MOD UpperBound14 rc=0 dt=37s olean=17M
MOD LowerBound7 rc=0 dt=28s olean=5.2M
=== ALL 16 MODULES PASSED in 330s (2026-12-29T13:34:39Z) ===
--- SHA256 ---
76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce  ContactSupport.lean
957bad81770634e6783efb2f40085897bc26f0a5b57d37fc72174c540d0142d4  TailT2.lean
30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c  TailQuadrature.lean
0d4870eec45d57b9429c825381cab413481748da5fb0190d1e372072576b09c7  StressField.lean
241673d140b8001662eefb4d6f233026680a06fa7e66a927e347d0542039cb8c  LayerCert.lean
76c30b48705006b66583a83c204720fdb45fd218fd9bdf436d9ebe083d2aa104  BackwardTransfer.lean
867194aacd32ca3226fa53fe6ca4d0df88009253426f5ff487ebc81ab390e72e  StressFieldExt.lean
e3ccd3299982902ed9982d26c5a1e01d3e553b576fffaa4e504b733a4af4c550  PolyhedronBridge.lean
66eabafdf5c6e9d3c4a7ca2ec8027e9ac8d6c6f38ec281631adb5b9c2e78f68a  FullPolyhedronQuad.lean
e465b65f3a25ee5258a8b330d1f4138e81f59b9202a6e183954fb4105e8e9d20  MixedAreaBridge.lean
1f431c81ef1c50ecd2d2a70131b31377a7949ece54ccdb1b39d318a25606ad25  OriginalDefBridge.lean
7fdd7a1a755e3b93c4f18092600d749c78d159d12418d2ae70e979da16ca4a1c  FullPolyhedronQuadExt.lean
eaaea3e4bf27318f6162e15889165309ec7b8c704ed55375e79984a499f1b568  PolyhedronT2Bridge.lean
4302a9b9ad3a5140a87fb0ed153de7f34f37f752297af4ad2061059cd2e6d74e  MasterV13Theorem.lean
680b348d24449d6e207201de00132fd12b64393cd496edaa07b604452acf03e6  UpperBound14.lean
be73249f72c1a604b15041738fe043f4b63aefcf39264f940b9ddf00627a9612  LowerBound7.lean
--- AXIOM AUDIT ---
>> ContactSupport
'Lean13.ContactSupport.fracA_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contactJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contact_axial_interp_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contact_axial_interp_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.integral_lam0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.integral_lamI_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.integral_contact_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.integral_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.mixed_area_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.discrete_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contact_support_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contact_translation_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.ContactSupport.contact_support_cert_P' depends on axioms: [propext, Classical.choice, Quot.sound]
>> TailT2
'Lean13.TailT2.topThreeT_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.topThreeT_moment_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.topThreeT_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.tailCoeff_branch4_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.t2_projection_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.tailCoeff_mono_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.tailCoeff_mono_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.tailCoeff_mono_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.quad3H_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.quad3H_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.quad3HDeriv_monoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.threeVertex_node_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailT2.threeVertex_quadRule_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
>> TailQuadrature
/nas/CodexData/agy-math/topic-23/lean13/TailQuadrature.lean:962:25: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/nas/CodexData/agy-math/topic-23/lean13/TailQuadrature.lean:1024:30: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/nas/CodexData/agy-math/topic-23/lean13/TailQuadrature.lean:1197:37: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/nas/CodexData/agy-math/topic-23/lean13/TailQuadrature.lean:1248:39: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'Lean13.TailQuad.quadRule_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.quadRule_one_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.quadRule_second_level_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.quadRule_exact_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.quadRule_exact_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.stdSlice_area_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.stdSlice_area_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.stdSlice_area_equal_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.stdSlice_area_formula_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.triangulation_quadRule_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.TailQuad.triangulation_quadRule_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
>> StressField
'Lean13.StressField.stress_pair_sum_eq_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.stress_moment_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.stress_cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.stress_cert_centroid_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.same_piece_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.quadForm_nonneg_of_cone_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.quadForm_nonneg_of_cone_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.tensorField_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.tensorDeriv_symm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.disjoint_barycentric_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.disjoint_multiset_cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.edge_jump_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.triangulated_stress_vol_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressField.triangulated_stress_centroid_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
>> LayerCert
'Lean13.LayerCert.cancel_pos_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.cancel_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.short_extent_surplus_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.short_extent_mono_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.short_extent_layer_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.bern4_integral_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.atom_bern2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.join_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.equal_level_tau_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.equal_level_layer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.cap_width_factor_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.linear_cert_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.junction_S2_dominates_h6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.junction_S2_dominates_h7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.LayerCert.junction_S1_dominates_h5' depends on axioms: [propext, Classical.choice, Quot.sound]
>> BackwardTransfer
'Lean13.Support.canStep_iff_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.backward_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.first_step_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.walk_cos_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path4_last1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path4_last2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path4_last3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path5_last1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path5_last2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path5_last3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path6_last1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path6_last2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path7_last1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path7_last2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.path7_last3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.twoArm_6_5_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.twoArm_7_4_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.chebU_cassini' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.cheb_quad_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.cheb_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.cheb_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.cos_ge_lin_cos_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Support.walk_arc_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
>> StressFieldExt
'Lean13.StressFieldExt.sum_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.linear_map_triPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.disjoint_vertex_piece_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.disjoint_vertex_piece_cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.diff_barycentric_homog_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.diff_barycentric_homog_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.cone_cover_of_sorted_upper_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.StressFieldExt.same_piece_tensor_nonneg_of_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
>> PolyhedronBridge
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:145:19: warning: Variable name `hM` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hM
Note: This linter can be disabled with `set_option linter.unusedVariables false`
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:327:32: warning: Variable name `hc` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hc
Note: This linter can be disabled with `set_option linter.unusedVariables false`
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:490:77: warning: This simp argument is unused:
  Prod.fst_sub
Hint: Omit it from the simp argument list.
  [apply] simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy1 ⊢
Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:495:19: warning: This simp argument is unused:
  Prod.fst_add
Hint: Omit it from the simp argument list.
  [apply] simp only [Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hy2 ⊢
Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:495:47: warning: This simp argument is unused:
  Prod.smul_fst
Hint: Omit it from the simp argument list.
  [apply] simp only [Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hy2 ⊢
Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/nas/CodexData/agy-math/topic-23/lean13/PolyhedronBridge.lean:495:77: warning: This simp argument is unused:
  Prod.snd_sub
Hint: Omit it from the simp argument list.
  [apply] simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy2 ⊢
Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'Lean13.Bridge.volume_real_eq_integral_sliceArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.integral_fst_eq_integral_x_sliceArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.centroid_fst_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.convex_slice_contains_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.convex_slice_contains_contact_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.convex_slice_contains_interp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.sliceArea_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.sliceArea_eq_lam0_sq_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.polygon_normal_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.polygon_support_area_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.trapezoid_area_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.tet_slice_eq_affine_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.tet_sliceArea_eq_jac_mul_stdSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.tet_tail_moment_eq_quadRule_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.tet_tail_moment_eq_quadRule_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Bridge.tet4_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
>> FullPolyhedronQuad
'Lean13.FullQuad.volume_real_affine_homothet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.convexHull_finset_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.sliceAt_convexHull_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.sliceAt_convexHull_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.cap_convexHull_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.convexHull_tail_quadRule_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.convexHull_tail_volume_moment_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.convexHull_tail_quadRule_one_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.tet_tail_volume_moment_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuad.tet_tail_volume_moment_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
>> MixedAreaBridge
'Lean13.MixedArea.volume_real_stdTri2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.volume_real_tri2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.shoelaceArea_eq_volume_real_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.tridiagEdgeLen_eq_tangent_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.det2_vertices_eq_support_mul_edgeLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.tridiag_mixed_area_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.polygon_area_diff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.partition_avg_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.rescaled_slice_area_ge_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.end_to_end_contact_support_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.MixedArea.end_to_end_contact_cert_P' depends on axioms: [propext, Classical.choice, Quot.sound]
>> OriginalDefBridge
'Lean13.OriginalDef.convexHull_finset_mem_iff_E3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.isLocalMaxOn_distSq_mem_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.isLocalMaxOn_distSq_iff_strict_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.exists_blocking_parent_of_not_localMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.IsMonoUnstable.root_mem_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.IsMonoUnstable.root_norm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.monoUnstable_blocking_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.monoUnstable_normalized_walks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.centroid_linear_integral_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.slice_moment_zero_of_centroid_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.OriginalDef.monoUnstable_R3_centroid_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
>> FullPolyhedronQuadExt
/nas/CodexData/agy-math/topic-23/lean13/FullPolyhedronQuadExt.lean:431:29: warning: Unused tactic linter: `change _ = _` does nothing
Note: This linter can be disabled with `set_option linter.unusedTactic false`
/nas/CodexData/agy-math/topic-23/lean13/FullPolyhedronQuadExt.lean:453:25: warning: Unused tactic linter: `change _ = _` does nothing
Note: This linter can be disabled with `set_option linter.unusedTactic false`
'Lean13.FullQuadExt.convexHull_tail_volume_moment_one_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuadExt.volume_real_linear_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuadExt.volume_real_minkowski_seg_horz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuadExt.convexHull_tail_quadRule_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.FullQuadExt.convexHull_tail_volume_moment_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
>> PolyhedronT2Bridge
Try this:
  [apply] ring_nf
  
  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
    
  Note that `ring` works primarily in *commutative* rings. If you have a noncommutative ring, abelian group or module, consider using `noncomm_ring`, `abel` or `module` instead.
Try this:
  [apply] ring_nf
  
  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
    
  Note that `ring` works primarily in *commutative* rings. If you have a noncommutative ring, abelian group or module, consider using `noncomm_ring`, `abel` or `module` instead.
'Lean13.T2Bridge.tet4_swap_01' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.tet4_swap_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.tet4_swap_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.stdSlice_area_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.stdSlice_area_full_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.stdSlice_area_three_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.tet_backside_T2_moment_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.tet_backside_T2_moment_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.T2Bridge.tet_tail_volume_moment_three_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
>> MasterV13Theorem
'Lean13.Master.exists_orthonormal_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_standard_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.sliceArea_homothet_pos_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.sliceArea_homothet_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_sliceArea_zero_pos_and_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_exists_depth_ge_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.walk_le_three_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_blocking_depth_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_card_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Master.monoUnstable_card_ge_six' depends on axioms: [propext, Classical.choice, Quot.sound]
>> UpperBound14
'Lean13.Upper14.volume_real_stdSimplex3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Upper14.tet_volume_and_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Upper14.K14_volume_and_centroid_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Upper14.isMonoUnstable_V14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Upper14.exists_monoUnstable_card_14' depends on axioms: [propext, Classical.choice, Quot.sound]
>> LowerBound7
'Lean13.Lower7.secIntercept_le_of_rat_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Lower7.monoUnstable_two_vertex_cut_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lean13.Lower7.monoUnstable_card_ge_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```
