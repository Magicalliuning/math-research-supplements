import ListDual

/-! Exact gap support is available in the converse. The separating
spectrum can have both pencils positive definite and a strictly
positive gap at every allowed position, retaining the strict price. -/
noncomputable section
open Matrix Set
open scoped BigOperators Real
namespace Qutrit.CommonList

def expense (g b : Fees) := ∑ i, g i * b i

def StrictAt (S : Mask) (x : Spec) : Prop :=
  Feasible x ∧ 0 < x 8 ∧ (H x 5 6).PosDef ∧ (H x 6 5).PosDef ∧
    ∀ i, 0 < gaps x i ↔ i ∈ S

theorem StrictAt.allowed {S : Mask} {x : Spec} (h : StrictAt S x) : usesGaps S x := by
  intro i hi
  refine le_antisymm (le_of_not_gt (mt (h.2.2.2.2 i).mp hi)) ?_
  exact sub_nonneg.mpr (h.1.1 (Fin.castSucc_le_succ i))

theorem positive_separation {S : Mask} {b : Fees} (h : b ∉ Envelope S) :
    ∃ r : ℝ, ∃ g : Fees, 0 < r ∧ (∀ i, 0 ≤ g i) ∧ (∀ i, 0 < g i ↔ i ∈ S) ∧
      (∀ p, both p = 1 → expense g (score p) < r) ∧ r < expense g b := by
  classical
  obtain ⟨r,g,hr,hg,hz,ht,hb⟩ := gap_separation h
  change r < expense g b at hb
  let e : Fees := fun i => if i ∈ S then 1 else 0
  have he (i) : 0 ≤ e i := by unfold e; split <;> simp
  have hf : Continuous (fun p => expense e (score p)) := by
    unfold expense
    have hs := score_continuous
    fun_prop
  obtain ⟨L,hL⟩ := (sphere_compact.image hf).bddAbove
  let d := |L| + 1
  let c := (1 + |d - expense e b|) / (expense g b - r)
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr hb)
  have heq : c * (expense g b - r) = 1 + |d - expense e b| :=
    div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  have hcost (x : Fees) : expense (c • g + e) x = c * expense g x + expense e x := by
    simp only [expense,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  refine ⟨c*r+d,c • g+e,add_pos (mul_pos hc hr) hd,
    fun i => add_nonneg (mul_nonneg hc.le (hg i)) (he i),?_,?_,?_⟩
  · intro i
    change 0 < c*g i + e i ↔ _
    by_cases hi : i ∈ S
    · simp only [e,if_pos hi]
      exact ⟨fun _ => hi,fun _ => add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hg i)) zero_lt_one⟩
    · simp [e,hi,hz i hi]
  · intro p hp
    rw [hcost]
    have h₁ : expense e (score p) ≤ L := hL ⟨p,hp,rfl⟩
    have h₂ : expense e (score p) < d :=
      h₁.trans_lt ((le_abs_self L).trans_lt (lt_add_one _))
    exact add_lt_add (mul_lt_mul_of_pos_left (ht p hp) hc) h₂
  · rw [hcost]
    linarith only [heq,le_abs_self (d - expense e b)]

theorem positive_pencil {r : ℝ} {g : Fees} (d e : Fin 9)
    (h : ∀ p, mass p = 1 → expense g (charge d e p) < r) :
    (H (fromGaps r g) d e).PosDef := by
  have hP := halfForm_test (r := r) (g := g) d e (fun p hp => (h p hp).le)
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hP.1,?_⟩
  intro p hne
  have hp : 0 < mass p := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hi' : 0 < p i ^ 2 := sq_pos_of_ne_zero hi
    have hle : p i ^ 2 ≤ mass p := by
      unfold mass
      fin_cases i <;> nlinarith! [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
    exact hi'.trans_le hle
  let t := (√(mass p))⁻¹
  have ht : t^2 * mass p = 1 := by
    rw [show t = (√(mass p))⁻¹ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hv := h (t • p) ((mass_scale t p).trans ht)
  have he : expense g (charge d e (t • p)) * mass p = expense g (charge d e p) := by
    unfold expense
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [charge_scale]
    calc
      _ = (t^2 * mass p) * (g i * charge d e p i) := by ring
      _ = _ := by rw [ht,one_mul]
  have hl : 0 < halfForm d e p (fromGaps r g) := by
    rw [halfForm_fromGaps]
    exact sub_pos.mpr (he.symm.trans_lt (mul_lt_mul_of_pos_right hv hp))
  simpa only [star_trivial,halfForm_eq] using mul_pos (by norm_num : (0:ℝ) < 2) hl

theorem exact_support_return {S : Mask} {b : Fees} (h : b ∉ Envelope S) :
    ∃ x, StrictAt S x ∧ x 8 < bill b x := by
  obtain ⟨r,g,hr,hg,hz,ht,hb⟩ := positive_separation h
  have hl := fromGaps_last r g
  have hd := gaps_fromGaps r g
  have ho : Antitone (fromGaps r g) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    apply sub_nonneg.mp
    change 0 ≤ gaps (fromGaps r g) i
    rw [hd]
    exact hg i
  have hp : ∀ i, 0 ≤ fromGaps r g i :=
    fun i => (hr.le.trans_eq hl.symm).trans (ho (Fin.le_last i))
  have h₁ : (H (fromGaps r g) 5 6).PosDef := by
    apply positive_pencil
    intro p h1
    simpa only [score,charge_zero,add_zero] using ht (p,0) (by simp [both,h1,mass_zero])
  have h₂ : (H (fromGaps r g) 6 5).PosDef := by
    apply positive_pencil
    intro p h1
    simpa only [score,charge_zero,zero_add] using ht (0,p) (by simp [both,h1,mass_zero])
  refine ⟨fromGaps r g,⟨⟨ho,hp,h₁.posSemidef,h₂.posSemidef⟩,hr.trans_eq hl.symm,
    h₁,h₂,?_⟩,?_⟩
  · rw [hd]; exact hz
  · change fromGaps r g 8 < expense (gaps (fromGaps r g)) b
    rw [hl,hd]
    exact hb

theorem strict_iff (S : Mask) (b : Fees) :
    (∀ x, StrictAt S x → bill b x ≤ x 8) ↔ ValidOn S b := by
  constructor
  · intro h
    rw [exact_dual]
    by_contra hn
    obtain ⟨x,hx,hb⟩ := exact_support_return hn
    exact hb.not_ge (h x hx)
  · exact fun h x hx => h x hx.1 hx.allowed

#print axioms positive_separation
#print axioms positive_pencil
#print axioms exact_support_return
#print axioms strict_iff
end Qutrit.CommonList
