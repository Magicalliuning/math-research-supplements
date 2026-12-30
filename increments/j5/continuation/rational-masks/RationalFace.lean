import ListStrict
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.BigOperators

/-! A failed price comparison has a rational separating spectrum
with exactly the selected set of gaps, even for a real price list. -/
noncomputable section
open Matrix Set Filter Topology
namespace Qutrit.CommonList

abbrev FaceVariables := ℝ × Fees
abbrev QGaps := Fin 8 → ℚ
abbrev RationalVariables := ℚ × QGaps

def asReal (z : RationalVariables) : FaceVariables := (z.1, fun i => z.2 i)
def retain (T : Finset (Fin 8)) (g : Fees) : Fees := fun i => if i ∈ T then g i else 0
def low (T : Finset (Fin 8)) (z : FaceVariables) : Prop :=
  ∀ p ∈ sphere, expense (retain T z.2) (score p) < z.1
def interiorAt (T : Finset (Fin 8)) (b : Fees) (z : FaceVariables) : Prop :=
  0 < z.1 ∧ (∀ i ∈ T, 0 < z.2 i) ∧ low T z ∧ z.1 < expense (retain T z.2) b

theorem retain_cont (T : Finset (Fin 8)) : Continuous (retain T) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ T
  · simp only [retain,if_pos hi]
    exact continuous_apply i
  · simp only [retain,if_neg hi]
    exact continuous_const

theorem expense_cont : Continuous (fun z : Fees × Fees => expense z.1 z.2) := by
  unfold expense
  fun_prop

theorem low_open (T : Finset (Fin 8)) : IsOpen {z | low T z} := by
  have hf : Continuous (fun z : FaceVariables × Param =>
      z.1.1 - expense (retain T z.1.2) (score z.2)) :=
    (continuous_fst.comp continuous_fst).sub (expense_cont.comp
      (((retain_cont T).comp (continuous_snd.comp continuous_fst)).prodMk
        (score_continuous.comp continuous_snd)))
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let f := fun w : FaceVariables × Param => w.1.1 - expense (retain T w.1.2) (score w.2)
  have hs : ({z} : Set FaceVariables) ×ˢ sphere ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨y,p⟩ ⟨(rfl : y = z),hp⟩
    exact sub_pos.mpr (hz p hp)
  obtain ⟨u,v,hu,_,hz',hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    sphere_compact (isOpen_Ioi.preimage hf) hs
  refine mem_of_superset (hu.mem_nhds (singleton_subset_iff.mp hz')) ?_
  intro y hy p hp
  exact sub_pos.mp (huv (mk_mem_prod hy (hv hp)))

theorem interior_open (T : Finset (Fin 8)) (b : Fees) :
    IsOpen {z | interiorAt T b z} := by
  have hf : Continuous (fun z : FaceVariables => expense (retain T z.2) b) :=
    expense_cont.comp (((retain_cont T).comp continuous_snd).prodMk continuous_const)
  have hg : IsOpen {z : FaceVariables | ∀ i ∈ T, 0 < z.2 i} := by
    have he : {z : FaceVariables | ∀ i ∈ T, 0 < z.2 i} =
        ⋂ i : T, {z : FaceVariables | 0 < z.2 i.val} := by
      ext z; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i.val).comp continuous_snd)
  exact (isOpen_lt continuous_const continuous_fst).inter
    (hg.inter ((low_open T).inter (isOpen_lt continuous_fst hf)))

theorem dense_real : DenseRange asReal := by
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact hr.prodMap (DenseRange.piMap (f:=fun _ : Fin 8 => ((↑) : ℚ → ℝ)) (fun _ => hr))

theorem interior_rational {T : Finset (Fin 8)} {b : Fees} (h : b ∉ Envelope (↑T)) :
    ∃ z : RationalVariables, interiorAt T b (asReal z) := by
  obtain ⟨r,g,hr,hg,hz,ht,hb⟩ := positive_separation h
  have hsame : retain T g = g := by
    funext i
    unfold retain
    split
    · rfl
    next hi => exact le_antisymm (hg i) (le_of_not_gt fun h' => hi ((hz i).mp h'))
  have hs : interiorAt T b (r,g) := by
    simp only [interiorAt,low,hsame]
    exact ⟨hr,fun i hi => (hz i).mpr hi,ht,hb⟩
  exact dense_real.exists_mem_open (interior_open T b) ⟨_,hs⟩

theorem interior_separates {T : Finset (Fin 8)} {b : Fees} {z : FaceVariables}
    (h : interiorAt T b z) :
    let x := fromGaps z.1 (retain T z.2)
    StrictAt (↑T) x ∧ x 8 < bill b x := by
  let g := retain T z.2
  have hg (i : Fin 8) : 0 ≤ g i := by
    by_cases hi : i ∈ T
    · simpa [g,retain,hi] using (h.2.1 i hi).le
    · simp [g,retain,hi]
  have hz (i : Fin 8) : 0 < g i ↔ i ∈ (↑T : Mask) := by
    by_cases hi : i ∈ T
    · simpa [g,retain,hi] using h.2.1 i hi
    · simp [g,retain,hi]
  have hl := fromGaps_last z.1 g
  have hd := gaps_fromGaps z.1 g
  have ho : Antitone (fromGaps z.1 g) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    apply sub_nonneg.mp
    change 0 ≤ gaps (fromGaps z.1 g) i
    rw [hd]; exact hg i
  have ha := h.1.trans_eq hl.symm
  have hb : ∀ i, 0 ≤ fromGaps z.1 g i := fun i => ha.le.trans (ho (Fin.le_last i))
  have h₁ : (H (fromGaps z.1 g) 5 6).PosDef := by
    apply positive_pencil
    intro p hp
    simpa only [score,charge_zero,add_zero] using
      h.2.2.1 (p,0) (show both (p,0) = 1 by simp [both,hp,mass_zero])
  have h₂ : (H (fromGaps z.1 g) 6 5).PosDef := by
    apply positive_pencil
    intro p hp
    simpa only [score,charge_zero,zero_add] using
      h.2.2.1 (0,p) (show both (0,p) = 1 by simp [both,hp,mass_zero])
  refine ⟨⟨⟨ho,hb,h₁.posSemidef,h₂.posSemidef⟩,ha,h₁,h₂,?_⟩,?_⟩
  · change ∀ i, 0 < gaps (fromGaps z.1 g) i ↔ _
    rw [hd];exact hz
  · change fromGaps z.1 g 8 < expense (gaps (fromGaps z.1 g)) b
    rw [hl,hd]
    exact h.2.2.2

def faceValues (T : Finset (Fin 8)) (q : RationalVariables) (i : Fin 9) : ℚ :=
  q.1 + ∑ j : Fin 8, (if j ∈ T then q.2 j else 0) * (if i.val ≤ j.val then 1 else 0)

theorem face_cast (T : Finset (Fin 8)) (q : RationalVariables) :
    (fun i => (faceValues T q i : ℝ)) = fromGaps (asReal q).1 (retain T (asReal q).2) := by
  funext i
  simp only [fromGaps,asReal,faceValues,retain,step,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Rat.cast_add,Rat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem strict_rational_iff (T : Finset (Fin 8)) (b : Fees) :
    (b ∉ Envelope (↑T)) ↔ ∃ q : Fin 9 → ℚ,
      StrictAt (↑T) (fun i => q i) ∧ (q 8 : ℝ) < bill b (fun i => q i) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := interior_rational h
    refine ⟨faceValues T z,?_⟩
    have hh := interior_separates hz
    change StrictAt (↑T) (fun i => (faceValues T z i : ℝ)) ∧
      (fun i => (faceValues T z i : ℝ)) (8 : Fin 9) <
      bill b (fun i => (faceValues T z i : ℝ))
    rw [face_cast]
    exact hh
  · rintro ⟨q,hq,h⟩ he
    exact h.not_ge (envelope_valid he _ hq.1 hq.allowed)

#print axioms interior_open
#print axioms interior_rational
#print axioms interior_separates
#print axioms strict_rational_iff
end Qutrit.CommonList
