import ScreenPlane

/-!
The star of a pair in the lexicographic decomposition.
Directions within one cell are unique modulo the shared edge.
-/
open V13.Partition Set
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}
abbrev Cell (v : ι → E) (r : ι) := Sel v r

def nodes (t : Cell v r) := t.val.val
abbrev Star (v : ι → E) (r i j : ι) :=
  {t : Cell v r // i ∈ nodes t ∧ j ∈ nodes t}

def order (r : ι) := r::Finset.univ.sort (· ≤ ·)

theorem all (r i : ι) : i ∈ order r := by simp [order]

theorem activeCell (o : v r=0) (t : Cell v r) : active v (order r) (nodes t) :=
  (select_iff _ o).mp t.property

theorem size (t : Cell v r) : (nodes t).card=4 := t.val.property.2

theorem cellExt {s t : Cell v r} (e : nodes s = nodes t) : s=t := Subtype.ext (Subtype.ext e)

def other (t : Star v r i j) := ((nodes t.val).erase i).erase j

theorem otherMem (t : Star v r i j) (k : ι) :
    k ∈ other t ↔ k ≠ j ∧ k ≠ i ∧ k ∈ nodes t.val := by
  simp only [other,Finset.mem_erase]

theorem pairExists (ne : i ≠ j) (t : Star v r i j) :
    ∃ a b, a ≠ b ∧ other t = {a,b} := by
  apply Finset.card_eq_two.mp
  rw [other,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,t.property.2⟩),
    Finset.card_erase_of_mem t.property.1,size]

def a (ne : i ≠ j) (t : Star v r i j) := (pairExists ne t).choose
def b (ne : i ≠ j) (t : Star v r i j) := (pairExists ne t).choose_spec.choose

theorem pairSpec (ne : i ≠ j) (t : Star v r i j) :
    a ne t ≠ b ne t ∧ other t = {a ne t,b ne t} :=
  (pairExists ne t).choose_spec.choose_spec

theorem leftMem (ne : i ≠ j) (t : Star v r i j) :
    a ne t ≠ j ∧ a ne t ≠ i ∧ a ne t ∈ nodes t.val :=
  (otherMem t _).mp (by rw [(pairSpec ne t).2];simp)

theorem rightMem (ne : i ≠ j) (t : Star v r i j) :
    b ne t ≠ j ∧ b ne t ≠ i ∧ b ne t ∈ nodes t.val :=
  (otherMem t _).mp (by rw [(pairSpec ne t).2];simp)

theorem four (ne : i ≠ j) (t : Star v r i j) :
    nodes t.val={i,j,a ne t,b ne t} := by
  rw [← (pairSpec ne t).2]
  have hj := Finset.mem_erase.mpr ⟨ne.symm,t.property.2⟩
  rw [other,Finset.insert_erase hj,Finset.insert_erase t.property.1]

theorem signedUnique (o : v r=0) {s t : Cell v r} {d : ι → ℝ}
    (mass : ∑ k, d k = 0) (zero : point v d = 0)
    (left : ∀ k, k ∉ nodes s → 0 ≤ d k) (right : ∀ k, k ∉ nodes t → d k ≤ 0) :
    d=0 := by
  have check {u : Cell v r} {w : ι → ℝ} (off : ∀ k, k ∉ nodes u → 0 ≤ w k)
      (m : ∑ k, w k = 0) (z : point v w = 0) : noGain (order r) w := by
    obtain ⟨_,c,_,bestC,e⟩ := activeCell o u
    refine bestC _ ⟨m,z,fun k hk => off k ?_⟩
    rw [e,keys_iff,hk]
    exact lt_irrefl _
  have forward := check left mass zero
  have back : noGain (order r) (-d) := by
    apply check (u:=t)
    · intro k hk
      simpa using right k hk
    · simp [mass]
    simpa only [point,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,neg_eq_zero] using zero
  exact funext fun k => zero_of_gains forward back k (all r k)

theorem forceBoth (o : v r=0) (s : Star v r i j) (t : Cell v r)
    (mem : (1/2:ℝ) • v i + (1/2:ℝ) • v j ∈ region v (nodes t)) :
    i ∈ nodes t ∧ j ∈ nodes t := by
  obtain ⟨u,hu,q⟩ := memRegion.mp mem
  let w := (1/2:ℝ) • spike i + (1/2:ℝ) • spike j
  have h : rep v ((1/2:ℝ) • v i+(1/2:ℝ) • v j) w := by
    refine ⟨?_,?_,?_⟩
    · intro k
      simp only [w,Pi.add_apply,Pi.smul_apply,spike,Pi.single_apply,smul_eq_mul]
      split_ifs <;> norm_num
    · simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,spikeUnit]
      norm_num
    simp only [w,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,
      mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [show ∑ k, spike i k • v k = v i from pointSpike _ _,
        show ∑ k, spike j k • v k = v j from pointSpike _ _]
  have hs : onSet (nodes s.val) w := by
    intro k hk
    have ni : k ≠ i := fun e => hk (e.symm ▸ s.property.1)
    have nj : k ≠ j := fun e => hk (e.symm ▸ s.property.2)
    simp [w,spike,ni,nj]
  have e := Partition.unique (all r) hu h (inheritBest (activeCell o t) q)
    (inheritBest (activeCell o s.val) hs)
  subst u
  constructor
  · by_contra h
    have f := q i h
    simp [w,spike,Pi.single_apply] at f
    split_ifs at f <;> norm_num at f
  by_contra h
  have f := q j h
  simp [w,spike,Pi.single_apply] at f
  split_ifs at f <;> norm_num at f

end V13.Screen
#print axioms V13.Screen.four
#print axioms V13.Screen.signedUnique
#print axioms V13.Screen.forceBoth
