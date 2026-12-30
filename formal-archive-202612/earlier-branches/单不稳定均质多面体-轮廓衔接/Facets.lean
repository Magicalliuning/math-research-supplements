import Cycle

namespace Border
open Shadow Lens Mesh Real
noncomputable section

def D (p : ℕ → P) (i : ℕ) (c : P) := Shadow.turn c (p i) (p (i+1))
def InHull (p : ℕ → P) (n : ℕ) (c : P) := ∀ i, i<n → 0 ≤ D p i c
def Triangle (c u v x : P) :=
  0 ≤ Shadow.turn x u v ∧ 0 ≤ Shadow.turn c x v ∧ 0 ≤ Shadow.turn c u x
def OpenTri (c u v x : P) :=
  0 < Shadow.turn x u v ∧ 0 < Shadow.turn c x v ∧ 0 < Shadow.turn c u x

variable {p : ℕ → P} {n : ℕ} {c x : P}

theorem rotate (a b c : P) : Shadow.turn a b c = Shadow.turn c a b := by
  unfold Shadow.turn; ring

theorem Loop.corner (r : Loop p n) (j : ℕ) (h : j≤n) : InHull p n (p j) := by
  intro i hi
  rw [D,← rotate]
  exact r.side i hi j h

theorem weights (c u v x a b : P) :
    Shadow.turn c u v * Shadow.turn x a b - Shadow.turn x u v * Shadow.turn c a b =
    Shadow.turn u a b * Shadow.turn c x v + Shadow.turn v a b * Shadow.turn c u x := by
  unfold Shadow.turn; ring

theorem Loop.prev (r : Loop p n) (i : ℕ) (h : i<n) :
    ∃ j, j<n ∧ D p j (p i) = 0 ∧ 0 < D p j (p (i+1)) := by
  have sz := r.size
  by_cases t : i=0
  · subst i
    refine ⟨n-1,by omega,?_,?_⟩
    · simp [D,show n-1+1=n by omega,r.last,Shadow.turn]
    · rw [D,show n-1+1=n by omega,r.last,← rotate]; exact r.seam
  refine ⟨i-1,by omega,?_,?_⟩
  · simp [D,show i-1+1=i by omega,Shadow.turn]
  · rw [D,show i-1+1=i by omega,← rotate]; exact r.bend i (by omega) h

theorem Loop.next (r : Loop p n) (i : ℕ) (h : i<n) :
    ∃ j, j<n ∧ D p j (p (i+1)) = 0 ∧ 0 < D p j (p i) := by
  by_cases t : i+1=n
  · refine ⟨0,by omega,?_,?_⟩
    · simp [D,t,r.last,Shadow.turn]
    · rw [D,show i=n-1 by omega]; exact r.seam
  refine ⟨i+1,by omega,by simp [D,Shadow.turn],?_⟩
  simpa only [D,Nat.add_sub_cancel] using r.bend (i+1) (by omega) (by omega)

theorem Loop.mass (r : Loop p n) (c : P) :
    (∑ i ∈ Finset.range n, D p i c) = ∑ i ∈ Finset.range n, D p i O := by
  let f (i : ℕ) := Shadow.turn O (p i) c
  have e (i : ℕ) : D p i c = D p i O + (f (i+1) - f i) := by
    simp only [f,D,Shadow.turn,O]; ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_range_sub f n]
  simp [f,r.last]

theorem Loop.positive (r : Loop p n) (c : P) :
    0 < ∑ i ∈ Finset.range n, D p i c := by
  rw [r.mass c]
  exact Finset.sum_pos (fun i hi => r.inside i (Finset.mem_range.mp hi))
    ⟨0, Finset.mem_range.mpr (by have := r.size; omega)⟩

/-- Minimise a support-slack ratio over positive-area sides.
Zero-area sides still participate in the comparison. -/
theorem Loop.cover (r : Loop p n) (hc : InHull p n c) (hx : InHull p n x) :
    ∃ i, i<n ∧ 0 < D p i c ∧ Triangle c (p i) (p (i+1)) x := by
  classical
  let S := (Finset.range n).filter fun i => 0 < D p i c
  have ne : S.Nonempty := by
    by_contra bad
    apply (r.positive c).not_ge
    apply Finset.sum_nonpos
    intro i hi
    exact le_of_not_gt fun e => bad ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
  obtain ⟨i,hi,best⟩ := Finset.exists_min_image S (fun j => D p j x / D p j c) ne
  obtain ⟨l,a⟩ := Finset.mem_filter.mp hi
  have h := Finset.mem_range.mp l
  have cmp (j : ℕ) (lj : j<n) :
      0 ≤ D p j (p i) * Shadow.turn c x (p (i+1)) +
        D p j (p (i+1)) * Shadow.turn c (p i) x := by
    unfold D
    rw [← weights]
    change 0 ≤ D p i c * D p j x - D p i x * D p j c
    apply sub_nonneg.mpr
    rw [mul_comm (D p i c)]
    rcases (hc j lj).eq_or_lt with e|e
    · rw [← e,mul_zero]; exact mul_nonneg (hx j lj) a.le
    exact (div_le_div_iff₀ a e).mp
      (best j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lj,e⟩))
  refine ⟨i,h,a,hx i h,?_,?_⟩
  · obtain ⟨j,lj,eq,pos⟩ := r.next i h
    have q := cmp j lj
    rw [eq,zero_mul,add_zero] at q
    exact nonneg_of_mul_nonneg_right q pos
  · obtain ⟨j,lj,eq,pos⟩ := r.prev i h
    have q := cmp j lj
    rw [eq,zero_mul,zero_add] at q
    exact nonneg_of_mul_nonneg_right q pos

theorem Loop.within (r : Loop p n) (hc : InHull p n c) {i : ℕ} (hi : i<n)
    (a : 0 < D p i c) (t : Triangle c (p i) (p (i+1)) x) : InHull p n x := by
  intro j hj
  apply nonneg_of_mul_nonneg_right _ a
  unfold D
  rw [← sub_add_cancel (Shadow.turn c _ _ * _) (Shadow.turn x (p i) (p (i+1)) * Shadow.turn c (p j) (p (j+1))),weights]
  exact add_nonneg (add_nonneg (mul_nonneg (r.corner i hi.le j hj) t.2.1)
    (mul_nonneg (r.corner (i+1) hi j hj) t.2.2)) (mul_nonneg t.1 (hc j hj))

theorem Loop.compare (r : Loop p n) {i j : ℕ} (hi : i<n) (hj : j<n) (ne : i≠j)
    (t : OpenTri c (p i) (p (i+1)) x) :
    D p i x * D p j c < D p i c * D p j x := by
  have d := r.distinct j hj i hi ne.symm
  rw [rotate (p j) _ (p i),rotate (p j) _ (p (i+1))] at d
  apply sub_pos.mp
  unfold D
  rw [weights]
  rcases lt_or_ge 0 (D p j (p i)) with a|a
  · exact add_pos_of_pos_of_nonneg (mul_pos a t.2.1)
      (mul_nonneg (r.corner (i+1) hi j hj) t.2.2.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (r.corner i hi.le j hj) t.2.1.le)
      (mul_pos (by unfold D at a;linarith only [d,a]) t.2.2)

theorem Loop.disjoint (r : Loop p n) {i j : ℕ} (hi : i<n) (hj : j<n)
    (s : OpenTri c (p i) (p (i+1)) x) (t : OpenTri c (p j) (p (j+1)) x) : i=j := by
  by_contra ne
  linarith only [r.compare hi hj ne s,r.compare hj hi (Ne.symm ne) t]

def dot (a b : ℝ) (u : P) := a*u.x+b*u.y
def T (p : ℕ → P) (n : ℕ) := ∑ i ∈ Finset.range n, D p i O
def M (p : ℕ → P) (n : ℕ) (a b : ℝ) :=
  ∑ i ∈ Finset.range n, D p i O*(dot a b (p i)+dot a b (p (i+1)))

theorem Loop.moment (r : Loop p n) (a b : ℝ) (c : P) :
    (∑ i ∈ Finset.range n, D p i c*(dot a b c+dot a b (p i)+dot a b (p (i+1)))) =
      M p n a b := by
  let f (i : ℕ) := Shadow.turn O (p i) c * (dot a b c+dot a b (p i))
  have e (i : ℕ) : D p i c*(dot a b c+dot a b (p i)+dot a b (p (i+1))) =
      D p i O*(dot a b (p i)+dot a b (p (i+1))) + (f (i+1) - f i) := by
    simp only [f,D,Shadow.turn,O,dot]; ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_range_sub f n]
  simp [f,r.last,M]

def Bounds (p : ℕ → P) (n : ℕ) (a b H : ℝ) :=
  ∀ i, i≤n → dot a b (p i) ≤ H

def Support (p : ℕ → P) (n : ℕ) :=
  ∀ a b H, Bounds p n a b H → 0 ≤ T p n*H+M p n a b

theorem Loop.opposition (r : Loop p n) (s : Support p n) {a b H : ℝ}
    (d : Bounds p n a b H) (i : ℕ) (hi : i≤n) : -(3*H) ≤ dot a b (p i) := by
  have m : M p n a b ≤ T p n * (dot a b (p i)+2*H) := by
    rw [← r.moment a b (p i)]
    unfold T
    rw [← r.mass (p i), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have l := Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (by linarith only [d j l.le,d (j+1) l])
      (r.corner i hi j l)
  apply le_of_mul_le_mul_left _ (show 0 < T p n from r.positive O)
  linarith only [s a b H d,m]

end
end Border
