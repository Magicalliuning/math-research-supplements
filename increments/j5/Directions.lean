import Faces
import Pencil

/-!
The section here fixes the largest coordinate, not the trace.
The direction space records all active scalar constraints and both full kernels.
-/
noncomputable section
open Set Filter Topology Matrix
namespace Qutrit

def gap (x : Spec) (i : Fin 8) : ℝ := x i.castSucc - x i.succ

theorem gap_nn {x : Spec} (hx : Feasible x) (i : Fin 8) : 0 ≤ gap x i :=
  sub_nonneg.mpr (Fin.antitone_iff_succ_le.mp hx.1 i)

theorem gap_move (x v : Spec) (i : Fin 8) (t : ℝ) :
    gap (move x v t) i = gap x i + t * gap v i := by
  simp [gap, move]; ring

theorem H_move (x v : Spec) (d e : Fin 9) (t : ℝ) :
    H (move x v t) d e = H x d e + t • H v d e := by
  rw [move, H_add, H_scale]

def directions (x : Spec) : Submodule ℝ Spec where
  carrier := {v | v 0 = 0 ∧ (x 8 = 0 → v 8 = 0) ∧
    (∀ i, gap x i = 0 → gap v i = 0) ∧
    (∀ u, H x 5 6 *ᵥ u = 0 → H v 5 6 *ᵥ u = 0) ∧
    (∀ u, H x 6 5 *ᵥ u = 0 → H v 6 5 *ᵥ u = 0)}
  zero_mem' := by simp [gap]
  add_mem' := by
    rintro a b ⟨a0, a8, ag, ap, aq⟩ ⟨b0, b8, bg, bp, bq⟩
    refine ⟨by simp [a0, b0], fun h => by simp [a8 h, b8 h], fun i hi => ?_,
      fun u hu => by simp [H_add, add_mulVec, ap u hu, bp u hu],
      fun u hu => by simp [H_add, add_mulVec, aq u hu, bq u hu]⟩
    have ha := ag i hi
    have hb := bg i hi
    simp only [gap, Pi.add_apply] at *
    linarith
  smul_mem' := by
    rintro r a ⟨a0, a8, ag, ap, aq⟩
    refine ⟨by simp [a0], fun h => by simp [a8 h], fun i hi => ?_,
      fun u hu => by simp [H_scale, smul_mulVec, ap u hu],
      fun u hu => by simp [H_scale, smul_mulVec, aq u hu]⟩
    have ha := sub_eq_zero.mp (ag i hi)
    simp [gap, ha]

theorem local_line {x v : Spec} (hx : Feasible x) (hv : v ∈ directions x) :
    ∀ᶠ t : ℝ in 𝓝 0, Feasible (move x v t) := by
  have local_scalar (a b : ℝ) (ha : 0 ≤ a) (hab : a = 0 → b = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a + t * b := by
    rcases ha.eq_or_lt with h|h
    · simp [hab h.symm, ← h]
    have hc : Continuous (fun t : ℝ => a + t * b) := by fun_prop
    exact (hc.continuousAt.eventually (eventually_gt_nhds
      (show 0 < a + (0 : ℝ) * b by simpa using h))).mono fun _ ht => ht.le
  have hg : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ gap (move x v t) i := by
    apply eventually_all.mpr
    intro i
    simp_rw [gap_move]
    exact local_scalar _ _ (gap_nn hx i) (hv.2.2.1 i)
  filter_upwards [hg, local_scalar _ _ (hx.2.1 8) hv.2.1,
    psd_local hx.2.2.1 (H_symm v 5 6) hv.2.2.2.1,
    psd_local hx.2.2.2 (H_symm v 6 5) hv.2.2.2.2] with t hgap ht ha hb
  have hsort : Antitone (move x v t) :=
    Fin.antitone_iff_succ_le.mpr fun i => sub_nonneg.mp (hgap i)
  exact ⟨hsort, fun i => le_trans (show 0 ≤ move x v t 8 from ht) (hsort (Fin.le_last i)),
    by rwa [H_move], by rwa [H_move]⟩

theorem line_closed (x v : Spec) : IsClosed {t : ℝ | Feasible (move x v t)} := by
  simp only [Feasible, Fin.antitone_iff_succ_le, H_move, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le ?_ ?_)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const ?_)
      (IsClosed.inter (psd_closed (H_symm ..) (H_symm ..)) (psd_closed (H_symm ..) (H_symm ..))))
  all_goals simp only [move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

theorem line_compact {x v : Spec} (hx : Feasible x)
    (hv : v ∈ directions x) (hne : v ≠ 0) :
    IsCompact {t : ℝ | Feasible (move x v t)} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < |v i| := abs_pos.mpr hi
  apply (isCompact_Icc (a := -(x 0 / |v i|)) (b := x 0 / |v i|)).of_isClosed_subset
    (line_closed x v)
  intro t ht
  change Feasible (move x v t) at ht
  have hi1 := ht.2.1 i
  have hi2 := ht.1 (show (0 : Fin 9) ≤ i from Fin.zero_le i)
  simp only [move, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.1, mul_zero, add_zero] at hi1 hi2
  rw [mem_Icc, ← abs_le, le_div_iff₀ hp, ← abs_mul, abs_le]
  constructor <;> linarith [hx.2.1 i, hx.1 (Fin.zero_le i)]

theorem directions_mono {x v : Spec} (hv : v ∈ directions x) (t : ℝ) :
    directions (move x v t) ≤ directions x := by
  intro w hw
  refine ⟨hw.1, fun h => hw.2.1 ?_, fun i h => hw.2.2.1 i ?_,
    fun u hu => hw.2.2.2.1 u ?_, fun u hu => hw.2.2.2.2 u ?_⟩
  · simp [move, h, hv.2.1 h]
  · simp [gap_move, h, hv.2.2.1 i h]
  · simp [H_move, add_mulVec, smul_mulVec, hu, hv.2.2.2.1 u hu]
  · simp [H_move, add_mulVec, smul_mulVec, hu, hv.2.2.2.2 u hu]

theorem endpoint {x v : Spec} (hx : Feasible x)
    (hv : v ∈ directions x) (hne : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ Feasible (move x v t) ∧ directions (move x v t) < directions x := by
  have h0 : Feasible (move x v 0) := by simpa [move] using hx
  obtain ⟨t, ht, hmax⟩ := (line_compact hx hv hne).exists_isMaxOn
    ⟨0, h0⟩ (continuous_id (X := ℝ)).continuousOn
  refine ⟨t, hmax h0, ht, directions_mono hv t, fun hle => ?_⟩
  have hnext := local_line ht (hle hv)
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs0, hs⟩ := (hpos.and (hnext.filter_mono nhdsWithin_le_nhds)).exists
  have hm : Feasible (move x v (t+s)) := by
    simpa [move, add_smul, add_assoc] using hs
  exact (not_le.mpr (lt_add_of_pos_right t (show 0 < s from hs0))) (hmax hm)

def Rigid (x : Spec) : Prop := ∀ v ∈ directions x, v = 0

/-- Every failure descends with the same eigenvectors and all previous ties.
No topological assumption on the cone of separable operators is needed. -/
theorem descend {U : Frame} {x : Spec} (hx : Feasible x) (hbad : ¬ Sep (orbit U x)) :
    ∃ y : Spec, Feasible y ∧ Rigid y ∧ (∀ i, gap x i = 0 → gap y i = 0) ∧
      ¬ Sep (orbit U y) := by
  suffices aux : ∀ n : ℕ, ∀ z : Spec, Feasible z → ¬ Sep (orbit U z) →
      Module.finrank ℝ (directions z) ≤ n →
      ∃ y : Spec, Feasible y ∧ Rigid y ∧ (∀ i, gap z i = 0 → gap y i = 0) ∧
        ¬ Sep (orbit U y) from aux _ x hx hbad le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hfail hn
    by_cases hr : Rigid z
    · exact ⟨z, hz, hr, fun _ h => h, hfail⟩
    unfold Rigid at hr
    push Not at hr
    obtain ⟨v, hv, hne⟩ := hr
    obtain ⟨b, hb, hp, hl⟩ := endpoint hz hv hne
    obtain ⟨a, ha, hm, hk⟩ := endpoint hz ((directions z).neg_mem hv) (neg_ne_zero.mpr hne)
    have step (w : Spec) (hw : w ∈ directions z) (t : ℝ) (hf : Feasible (move z w t))
        (hlt : directions (move z w t) < directions z)
        (hf' : ¬ Sep (orbit U (move z w t))) :
        ∃ y : Spec, Feasible y ∧ Rigid y ∧ (∀ i, gap z i = 0 → gap y i = 0) ∧
          ¬ Sep (orbit U y) := by
      obtain ⟨y, hy, hyr, hg, hyb⟩ := ih _
        (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hn) _ hf hf' le_rfl
      refine ⟨y, hy, hyr, fun i hi => hg i ?_, hyb⟩
      simp [gap_move, hi, hw.2.2.1 i hi]
    by_cases h : Sep (orbit U (move z v b))
    · refine step (-v) ((directions z).neg_mem hv) a hm hk fun he => hfail (combine ha hb ?_ h)
      simpa [move] using he
    · exact step v hv b hp hl h

theorem rigid_faces : Problem ↔ OnFace (fun x => Corner x ∧ Rigid x) := by
  refine ⟨fun h x hx _ => homogeneous.mp h x hx, fun h => corners.mpr ?_⟩
  intro x hx hc U hu
  by_contra hbad
  obtain ⟨y, hy, hr, hg, hb⟩ := descend hx hbad
  have g (i : Fin 8) : x i.castSucc = x i.succ → y i.castSucc = y i.succ :=
    fun e => sub_eq_zero.mp (hg i (sub_eq_zero.mpr e))
  have h1 : EdgeFace y := hc.1.imp (g 0) (Or.imp (g 6) (g 7))
  have h2 : MidFace y := hc.2.imp (g 1) (Or.imp (g 2) (Or.imp (g 3) (g 4)))
  exact hb (h y hy ⟨⟨h1, h2⟩, hr⟩ U hu)

#print axioms endpoint
#print axioms descend
#print axioms rigid_faces
end Qutrit
