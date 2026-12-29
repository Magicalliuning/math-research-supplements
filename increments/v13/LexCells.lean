import LexWeights

open Set
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {x y : E} {w z : ι → ℝ} {l : List ι}
variable {s t : Finset ι}

def keys (w : ι → ℝ) := Finset.univ.filter fun i => 0 < w i

@[simp] theorem keys_iff (i : ι) : i ∈ keys w ↔ 0 < w i := by simp [keys]

theorem selected (h : rep v x w) : onSet (keys w) w :=
  fun i hi => le_antisymm (not_lt.mp (mt (keys_iff i).mpr hi)) (h.1 i)

def active (v : ι → E) (l : List ι) (s : Finset ι) :=
  ∃ x w, rep v x w ∧ best v l w ∧ s = keys w

omit [Fintype ι] in
theorem zero_of_gains {d : ι → ℝ} (pos : noGain l d) (neg : noGain l (-d)) :
    ∀ i ∈ l, d i = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [noGain] at pos neg
    rw [List.forall_mem_cons]
    have z := pos.1.antisymm (neg_nonpos.mp neg.1)
    exact ⟨z,ih (pos.2 z) (neg.2 (by simp [z]))⟩

theorem diffPermitted (a : rep v x w) (b : rep v x z) : permitted v w (z-w) := by
  refine ⟨?_,?_,?_⟩
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,a.2.1,b.2.1,sub_self]
  · have e : point v (z-w) = point v z-point v w := by
      simp only [point,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    rw [e,b.2.2,a.2.2,sub_self]
  · intro i hi; simpa [hi] using b.1 i

theorem unique (all : ∀ i, i ∈ l) (a : rep v x w) (b : rep v x z)
    (u : best v l w) (p : best v l z) : w = z := by
  have forward := u _ (diffPermitted a b)
  have back := p _ (diffPermitted b a)
  rw [← neg_sub z w] at back
  funext i
  exact (sub_eq_zero.mp (zero_of_gains forward back i (all i))).symm

theorem inheritBest (hs : active v l s) (sub : onSet s z) : best v l z := by
  obtain ⟨x,w,hw,b,rfl⟩ := hs
  intro d h
  refine b d ⟨h.1,h.2.1,fun i hi => h.2.2 i (sub i ?_)⟩
  simp [hi]

theorem common [DecidableEq ι] (all : ∀ i, i ∈ l) (hs : active v l s) (ht : active v l t)
    (x1 : x ∈ region v s) (x2 : x ∈ region v t) : x ∈ region v (s ∩ t) := by
  classical
  obtain ⟨w,a,p⟩ := memRegion.mp x1
  obtain ⟨z,b,q⟩ := memRegion.mp x2
  have eq := unique all a b (inheritBest hs p) (inheritBest ht q)
  subst z
  refine memRegion.mpr ⟨w,a,fun i hi => ?_⟩
  by_cases u : i ∈ s
  · exact q i (fun v => hi (Finset.mem_inter.mpr ⟨u,v⟩))
  exact p i u

theorem independent (all : ∀ i, i ∈ l) (hs : active v l s) :
    AffineIndependent ℝ (fun i : s => v i.val) := by
  classical
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro a h0 h1
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h0 (0:E),
    Finset.weightedVSubOfPoint_apply] at h1
  simp only [vsub_eq_sub,sub_zero] at h1
  let d (i : ι) := if hi : i ∈ s then a ⟨i,hi⟩ else 0
  have off : onSet s d := fun i hi => dif_neg hi
  have ds : ∑ i, d i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => off i hi),
      ← Finset.sum_finset_coe]
    simpa [d] using h0
  have dp : point v d = 0 := by
    unfold point
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [off i hi]),
      ← Finset.sum_finset_coe]
    simpa [d] using h1
  obtain ⟨x,w,hw,b,e⟩ := hs
  have dz (i : ι) (hi : w i = 0) : d i = 0 := off i (by rw [e];simp [hi])
  have pos := b d ⟨ds,dp,fun i hi => (dz i hi).ge⟩
  have neg : noGain l (-d) := by
    apply b
    refine ⟨?_,?_,fun i hi => by simp [dz i hi]⟩
    · simp only [Pi.neg_apply,Finset.sum_neg_distrib,ds,neg_zero]
    · simpa only [point,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,neg_eq_zero] using dp
  intro i
  simpa [d] using zero_of_gains pos neg i.val (all _)

end V13.Partition
