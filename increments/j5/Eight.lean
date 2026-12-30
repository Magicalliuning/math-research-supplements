import Rank

/-!
Eight families of Li–Wang, Theorem 2. We keep a primal conclusion
(finite product decomposition in every frame) throughout. No assumption on
ranks or on the existence of a dual witness enters the reduction.
-/
noncomputable section
namespace Qutrit

def SixPoint (x : Spec) : Prop :=
  0 < x 8 ∧ ties x = 3 ∧ x 5 ≠ x 6 ∧ Active (H x 5 6) ∧ Active (H x 6 5) ∧ Rigid x

/-- Closed families allow adjacent blocks to merge. The last two families
are strict: the three displayed equalities exhaust all ties. -/
def Eight (x : Spec) : Prop :=
  x 7 = x 8 ∨ x 6 = x 7 ∨
  (x 0 = x 1 ∧ (
    (x 3 = x 4 ∧ x 4 = x 5) ∨ -- 213111
    (x 2 = x 3 ∧ x 4 = x 5) ∨ -- 222111
    (x 2 = x 3 ∧ x 3 = x 4) ∨ -- 231111
    (x 1 = x 2 ∧ x 2 = x 3) ∨ -- 411111
    (x 1 = x 2 ∧ x 4 = x 5 ∧ SixPoint x) ∨ -- 312111
    (x 1 = x 2 ∧ x 3 = x 4 ∧ SixPoint x))) -- 321111

def tie (x : Spec) (i j : Fin 9) : ℕ := if x i = x j then 1 else 0

theorem ties_eq (x : Spec) :
    ties x = tie x 0 1 + (tie x 1 2 + (tie x 2 3 + (tie x 3 4 +
      (tie x 4 5 + (tie x 5 6 + (tie x 6 7 + tie x 7 8)))))) := by
  unfold ties Ties
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    gap, sub_eq_zero]
  rfl

theorem dispatch {x : Spec} (hx : Feasible x) (he : EdgeFace x) (hr : Rigid x) :
    Eight x := by
  unfold Eight
  by_cases h8 : x 7 = x 8
  · exact Or.inl h8
  right
  by_cases h7 : x 6 = x 7
  · exact Or.inl h7
  right
  have h1 : x 0 = x 1 := he.resolve_right (not_or.mpr ⟨h7,h8⟩)
  refine ⟨h1, ?_⟩
  have hs : x 7 < x 0 := lt_of_lt_of_le
    ((hx.1 (show (6 : Fin 9) ≤ 7 by decide)).lt_of_ne (Ne.symm h7)) (hx.1 (by decide))
  have ht := ties_eq x
  simp only [tie, h1, h7, h8, if_true, if_false, add_zero] at ht
  have hp := bottom_pos hx hs
  have hb := rank_budget hx hs hr
  unfold SixPoint
  grind (splits := 20)

/-- A bad orientation on an arbitrary feasible spectrum gives a bad orientation
with the *same* unitary on an eight-test family with no residual direction. -/
theorem eight_bad {x : Spec} {U : Frame} (hx : Feasible x) (hbad : ¬ Sep (orbit U x)) :
    ∃ y, Feasible y ∧ Eight y ∧ Corner y ∧ Rigid y ∧ ¬ Sep (orbit U y) := by
  by_contra h
  apply hbad
  apply via_edge hx
  intro a ha he
  apply via_middle ha he
  intro b hb hc
  by_contra hh
  obtain ⟨y, hy, hr, hg, hn⟩ := descend hb hh
  have g (i : Fin 8) : b i.castSucc = b i.succ → y i.castSucc = y i.succ :=
    fun e => sub_eq_zero.mp (hg i (sub_eq_zero.mpr e))
  have hy1 : EdgeFace y := hc.1.imp (g 0) (Or.imp (g 6) (g 7))
  have hy2 : MidFace y := hc.2.imp (g 1) (Or.imp (g 2) (Or.imp (g 3) (g 4)))
  exact h ⟨y, hy, dispatch hy hy1 hr, ⟨hy1, hy2⟩, hr, hn⟩

theorem eight_exact : Problem ↔ OnFace (fun x => Eight x ∧ Corner x ∧ Rigid x) := by
  refine ⟨fun h x hx _ => homogeneous.mp h x hx, fun h => homogeneous.mpr ?_⟩
  intro x hx U hu
  by_contra hbad
  obtain ⟨y, hy, he, hc, hr, hn⟩ := eight_bad hx hbad
  exact hn (h y hy ⟨he,hc,hr⟩ U hu)

theorem eight : Problem ↔ OnFace Eight := by
  exact ⟨fun h x hx _ => homogeneous.mp h x hx,
    fun h => eight_exact.mpr fun x hx hh => h x hx hh.1⟩

/-- Return to a genuine density spectrum, even if the failing test was
originally unnormalized. This produces an existential, not a rational witness. -/
theorem normalize_bad {x : Spec} {U : Frame} (hx : Feasible x)
    (hbad : ¬ Sep (orbit U x)) :
    ∃ y, Feasible y ∧ (∑ i, y i) = 1 ∧ ¬ Sep (orbit U y) := by
  have hz : x ≠ 0 := by
    rintro rfl
    exact hbad (by simpa [orbit] using Sep.zero)
  have hp : 0 < ∑ i, x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ => hx.2.1 i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩
  refine ⟨_, hx.scale (inv_pos.mpr hp).le, ?_, fun hy => hbad ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hp.ne']
  · rw [orbit_scale] at hy
    simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using Sep.scale hp.le hy

theorem original_iff :
    (∀ x : Fin 9 → ℝ, Antitone x → (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      (H x 5 6).PosSemidef → (H x 6 5).PosSemidef →
      ∀ U : Frame, Unitary U → Sep (orbit U x)) ↔
    (∀ y : Spec, Feasible y → Eight y → Corner y → Rigid y →
      ∀ U : Frame, Unitary U → Sep (orbit U y)) := by
  constructor
  · intro h y hy he hc hr
    exact eight_exact.mp (fun x hx hs => h x hx.1 hx.2.1 hs hx.2.2.1 hx.2.2.2)
      y hy ⟨he,hc,hr⟩
  · intro h x ha hn hs hp hq
    exact eight_exact.mpr (fun y hy t => h y hy t.1 t.2.1 t.2.2)
      x ⟨ha,hn,hp,hq⟩ hs

#check original_iff
#print axioms original_iff
#print axioms eight
#print axioms eight_bad
#print axioms normalize_bad
end Qutrit
