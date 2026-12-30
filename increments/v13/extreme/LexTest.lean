import PullInt

/-!
A finite membership test for the pulling subdivision. Given the affine
coordinates in a candidate simplex, test one exchange per input label.
The criterion accepts coplanar and repeated labels with the same
lexicographic tie breaking as the volume decomposition.
-/

open Set
noncomputable section
namespace V13.Partition

variable {ι : Type} {l : List ι} {a b : ι → ℝ}

theorem noGain.zero (l : List ι) : noGain l (0 : ι → ℝ) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨le_rfl,fun _ => ih⟩

theorem noGain.add (ha : noGain l a) (hb : noGain l b) : noGain l (a+b) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [noGain] at ha hb ⊢
    rw [Pi.add_apply]
    refine ⟨add_nonpos ha.1 hb.1,fun h => ?_⟩
    exact ih (ha.2 (by linarith only [ha.1,hb.1,h])) (hb.2 (by linarith only [ha.1,hb.1,h]))

theorem noGain.smul (ha : noGain l a) {t : ℝ} (nn : 0 ≤ t) : noGain l (t • a) := by
  rcases nn.eq_or_lt with e|pos
  · rw [← e,zero_smul]
    exact noGain.zero _
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [noGain] at ha ⊢
    rw [Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos pos.le ha.1,fun h =>
      ih (ha.2 ((mul_eq_zero.mp h).resolve_left pos.ne'))⟩

theorem noGain.sum {J : Type} (s : Finset J) (f : J → ι → ℝ)
    (h : ∀ j ∈ s, noGain l (f j)) : noGain l (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact noGain.zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [Fintype ι] [DecidableEq ι] {s : Finset ι} {v : ι → E}

def spike (i : ι) : ι → ℝ := Pi.single i 1

theorem expandSpike (d : ι → ℝ) : ∑ j, d j • spike j = d := by
  ext i
  simp [Finset.sum_apply,spike,Pi.single_apply,smul_eq_mul]

theorem simplexInterior (v : ι → E) (hs : s.Nonempty) :
    ∃ x w, rep v x w ∧ s = keys w := by
  let t := (s.card:ℝ)⁻¹
  have pos : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have tp : 0 < t := inv_pos.mpr pos
  let w := fun i => if i ∈ s then t else 0
  refine ⟨point v w,w,⟨fun i => ?_,?_,rfl⟩,?_⟩
  · unfold w;split <;> simp [tp.le]
  · rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [w,hi])]
    rw [Finset.sum_congr rfl (show ∀ i ∈ s, w i = t from fun i h => if_pos h),
      Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  ext i
  by_cases hi : i ∈ s <;> simp [w,hi,tp]

/-- Only linear identities are required of the proposed affine coordinates.
No numerical or combinatorial precondition on the other labels is needed. -/
structure Chart (v : ι → E) (s : Finset ι) (B : ι → ι → ℝ) : Prop where
  unit : ∀ i, ∑ j, B i j = 1
  value : ∀ i, point v (B i) = v i
  support : ∀ i, onSet s (B i)
  hit : ∀ i ∈ s, B i = spike i
  relations : ∀ d : ι → ℝ, ∑ j, d j = 0 → point v d = 0 → ∑ j, d j • B j = 0

theorem active_iff_exchanges (hs : s.Nonempty) {B : ι → ι → ℝ} (chart : Chart v s B) :
    active v l s ↔ ∀ i, noGain l (spike i - B i) := by
  constructor
  · rintro ⟨x,w,hw,b,rfl⟩ i
    apply b
    refine ⟨?_,?_,fun j z => ?_⟩
    · simp only [Pi.sub_apply,Finset.sum_sub_distrib,chart.unit]
      simp [spike,Pi.single_apply]
    · have eq : point v (spike i - B i) = point v (spike i) - point v (B i) := by
        simp only [point,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
      rw [eq,chart.value]
      simp [point,spike,Pi.single_apply,ite_smul]
    rw [Pi.sub_apply,chart.support i j (by simp [z]),sub_zero]
    by_cases h : j=i <;> simp [spike,h]
  intro test
  obtain ⟨x,w,p,e⟩ := simplexInterior v hs
  refine ⟨x,w,p,fun d hd => ?_,e⟩
  have h (i) (_ : i ∈ Finset.univ) : noGain l (d i • (spike i - B i)) := by
    by_cases hi : i ∈ s
    · rw [chart.hit i hi,sub_self,smul_zero]
      exact noGain.zero _
    have z : w i = 0 := selected p i (e ▸ hi)
    exact (test i).smul (hd.2.2 i z)
  have all := noGain.sum _ _ h
  simp only [smul_sub,Finset.sum_sub_distrib,expandSpike,chart.relations d hd.1 hd.2.1,
    sub_zero] at all
  exact all

end V13.Partition

#print axioms V13.Partition.noGain.sum
#print axioms V13.Partition.active_iff_exchanges
