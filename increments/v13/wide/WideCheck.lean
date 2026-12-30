import WidePrice

/-! A single test of the stress inequalities over a product of
independent closed boxes, with an affine field at each label. -/
open V13.Screen
namespace V13.Wide

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def turns (P R : ι → IP) :=
  decide (∀ i j k, i ≠ j → k ≠ i → k ≠ j →
    areaRad (P i) (P j) (P k) (R i) (R j) (R k) < |turnI (P i) (P j) (P k)|)

def test (P R : ι → IP) (W : ι → Price) (b : ℤ) :=
  turns P R && decide (∀ i j, i ≠ j →
    let c := cost b (P i) (P j) (R i) (R j) (W i) (W j)
    let g := gapI b (P i) (P j) (W i).center (W j).center
    if innerI P i j then c ≤ g else c ≤ -g)

noncomputable section

def movedList {ι : Type} (P : ι → IP) (x : ι → Plan) := fun i => embed (P i)+x i

variable {P R : ι → IP} {x : ι → Plan} {W : ι → Price} {b : ℤ}

omit [DecidableEq ι] [Fintype ι] in
theorem sideSigns {a z : ℝ} (h : |a-z| < |z|) :
    a ≠ 0 ∧ (a < 0 ↔ z < 0) ∧ (0 < a ↔ 0 < z) := by
  rcases le_total z 0 with s|s
  · rw [abs_of_nonpos s,abs_lt] at h
    have na : a < 0 := by linarith
    have nz : z < 0 := by linarith
    exact ⟨na.ne,iff_of_true na nz,iff_of_false na.not_gt nz.not_gt⟩
  rw [abs_of_nonneg s,abs_lt] at h
  have na : 0 < a := by linarith
  have nz : 0 < z := by linarith
  exact ⟨na.ne',iff_of_false na.not_gt nz.not_gt,iff_of_true na nz⟩

theorem keepTurn (valid : turns P R = true) (near : ∀ i, fits (x i) (R i)) (i j k : ι) :
    let a := area (movedList P x i) (movedList P x j) (movedList P x k)
    let z := turnI (P i) (P j) (P k)
    (i ≠ j → k ≠ i → k ≠ j → a ≠ 0) ∧ (a < 0 ↔ z < 0) ∧ (0 < a ↔ 0 < z) := by
  dsimp only
  by_cases ij : i=j
  · subst j
    simp only [area,turnI,ne_eq,not_true_eq_false,false_implies,true_and]
    unfold cross detI
    ring_nf
    simp
  by_cases ki : k=i
  · subst k
    simp only [area,turnI,ne_eq,not_true_eq_false,false_implies,implies_true,true_and]
    unfold cross detI
    ring_nf
    simp
  by_cases kj : k=j
  · subst k
    simp only [area,turnI,ne_eq,not_true_eq_false,false_implies,implies_true,true_and]
    unfold cross detI
    ring_nf
    simp
  have h := of_decide_eq_true valid i j k ij ki kj
  have e : (areaRad (P i) (P j) (P k) (R i) (R j) (R k):ℝ) <
      |(turnI (P i) (P j) (P k):ℝ)| := by exact_mod_cast h
  have q := sideSigns ((turnCost _ _ _ (near i) (near j) (near k)).trans_lt e)
  exact ⟨fun _ _ _ => q.1,by exact_mod_cast q.2.1,by exact_mod_cast q.2.2⟩

theorem stable (valid : turns P R = true) (near : ∀ i, fits (x i) (R i)) :
    proper (movedList P x) ∧ ∀ i j, internal (movedList P x) i j ↔ innerI P i j = true := by
  refine ⟨fun i j k => (keepTurn valid near i j k).1,fun i j => ?_⟩
  rw [internal,innerI,decide_eq_true_eq]
  constructor
  · rintro ⟨k,l,a,c⟩
    exact ⟨⟨k,(keepTurn valid near i j k).2.1.mp a⟩,⟨l,(keepTurn valid near i j l).2.2.mp c⟩⟩
  rintro ⟨⟨k,a⟩,⟨l,c⟩⟩
  exact ⟨k,l,(keepTurn valid near i j k).2.1.mpr a,(keepTurn valid near i j l).2.2.mpr c⟩

theorem stress (check : test P R W b = true) (near : ∀ i, fits (x i) (R i)) :
    proper (movedList P x) ∧ tested (movedList P x) (fun i => moved (W i) (x i)) b := by
  rw [test,Bool.and_eq_true] at check
  obtain ⟨a,c⟩ := stable check.1 near
  refine ⟨a,fun i j ne => ?_⟩
  have d := abs_le.mp (gapCost b (P i) (P j) (W i) (W j) (near i) (near j))
  have q := of_decide_eq_true check.2 i j ne
  dsimp only at q
  rw [c]
  unfold movedList
  constructor
  · intro e
    rw [if_pos e] at q
    have h : (cost b (P i) (P j) (R i) (R j) (W i) (W j):ℝ) ≤
        gapI b (P i) (P j) (W i).center (W j).center := by exact_mod_cast q
    linarith only [d.1,h]
  intro e
  rw [if_neg e] at q
  have h : (cost b (P i) (P j) (R i) (R j) (W i) (W j):ℝ) ≤
      -(gapI b (P i) (P j) (W i).center (W j).center:ℝ) := by exact_mod_cast q
  linarith only [d.2,h]

end
end V13.Wide
#print axioms V13.Wide.keepTurn
#print axioms V13.Wide.stable
#print axioms V13.Wide.stress
