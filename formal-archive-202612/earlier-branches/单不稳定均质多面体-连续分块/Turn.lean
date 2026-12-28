import Schedule
namespace Block
open Shadow Lens Border Mesh
noncomputable section

variable {k n i : ℕ} {z : ℤ} {X : ℝ} {p : ℕ → P}

theorem swept (r : Root p n) (s : Support p n) (c : Cut p n k)
    (l : 1/3 ≤ X) (h : X≤2) : feasible p k n X := by
  have unit (j : ℕ) (u : j ≤ n) : (p j).x*(p j).x + (p j).y*(p j).y ≤ 1 := by
    have f := r.farthest j u
    rw [r.start] at f
    simpa [Shadow.dist2,O,rootV,pow_two] using f
  intro i u
  refine ⟨unit i u.le,unit (i+1) u,?_,?_,?_,?_,?_,l,h⟩
  · simpa [Shadow.turn,O] using (r.inside i u).le
  · have f := r.corner 0 (Nat.zero_le _) i u
    rw [r.start] at f
    simp only [Border.D,Shadow.turn,rootV] at f
    linarith only [f]
  · intro e
    have f := c.left (i+1) (by omega) e
    simp only [Back,Nat.add_sub_cancel,Shadow.slope,O] at f
    linarith only [f]
  · intro e
    have f := c.right i e u
    simp only [Ahead,Shadow.slope,O] at f
    linarith only [f]
  · rintro rfl
    have a := c.outL
    have b := c.outR
    have d := (r.sideData s i u).2.2
    simp only [Shadow.turn,Shadow.slope,O,opposite] at a b d
    exact ⟨by linarith only [b], by linarith only [a], by linarith only [d]⟩

def backward (p : ℕ → P) (n i : ℕ) := mirror (p (n-i))

theorem oppositeSteps (h : feasible p k n X) (hk : k<n) :
    feasible (backward p n) (n-1-k) n X := by
  intro i hi
  let j := n-(i+1)
  have u : j+1=n-i := by unfold j;omega
  have t := h j (by unfold j;omega)
  unfold backward
  rw [← u]
  change Side (n-1-k) i (p (j+1)).x (-(p (j+1)).y) (p j).x (-(p j).y) X
  refine ⟨by linarith only [t.unitB],by linarith only [t.unitA],
    by linarith only [t.area],by linarith only [t.fan],?_,?_,?_,t.lower,t.upper⟩
  · intro e; linarith only [t.right (by unfold j;omega)]
  · intro e; linarith only [t.left (by unfold j;omega)]
  · intro e
    obtain ⟨a,b,d⟩ := t.close (by unfold j;omega)
    exact ⟨by linarith only [b],by linarith only [a],by linarith only [d]⟩

theorem reverseSum (p : ℕ → P) (n : ℕ) (z : ℤ) (X : ℝ) :
    (∑ i ∈ Finset.range n, charge (backward p n) z X i) =
    ∑ i ∈ Finset.range n, charge p (-z) X i := by
  rw [← Finset.sum_range_reflect (charge p (-z) X)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l := Finset.mem_range.mp hi
  have f (a : P) : Lens.linear z (mirror a) = Lens.linear (-z) a := by
    simpa only [neg_neg] using reflectLinear (-z) a
  unfold charge backward
  rw [show n-1-i+1=n-i by omega,show n-1-i=n-(i+1) by omega,mirrorArea,f,f,add_comm
    (Lens.linear (-z) (p (n-i)))]

theorem supportSum (s : Support p n) (h : Bounds p n 1 (tiltR z) X) :
    0 ≤ ∑ i ∈ Finset.range n, charge p z X i := by
  have a := s _ _ _ h
  rw [Border.T,Border.M,Finset.sum_mul,← Finset.sum_add_distrib] at a
  apply a.trans
  apply le_of_eq
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Border.D,charge,Lens.linear,Border.dot];ring

theorem tiltRange (l : k≤6) : -1250 ≤ tilt k ∧ tilt k ≤ 1250 := by
  interval_cases k <;> decide +kernel

theorem cap (r : Root p n) (e : i<n) (h : -1250≤z ∧ z≤1250) :
    Border.dot 1 (tiltR z) (p i) ≤ 2 := by
  have a := r.farthest i e.le
  rw [r.start] at a
  simp [Shadow.dist2,O,rootV] at a
  have b : -5/4 ≤ tiltR z ∧ tiltR z ≤ 5/4 := by
    have l : (-1250:ℝ) ≤ (z:ℝ) := by exact_mod_cast h.1
    have m : (z:ℝ) ≤ 1250 := by exact_mod_cast h.2
    unfold tiltR;constructor <;> linarith
  have d := mul_nonneg (sub_nonneg.mpr b.1) (sub_nonneg.mpr b.2)
  unfold Border.dot
  nlinarith only [a,d,sq_nonneg ((p i).x-1/2),sq_nonneg ((p i).y-tiltR z/2)]

theorem planar (b : Books) (r : Root p n) (s : Support p n) (small : n≤14) : False := by
  obtain ⟨k,c⟩ := r.split
  have l := c.bound
  have t : p n=rootV := r.last.trans r.start
  by_cases short : k ≤ 6
  · obtain ⟨j,hj,u,low,f⟩ := r.mark s (tiltR (tilt k))
    exact eliminate b small l short r.start t (swept r s c low (cap r u (tiltRange short)))
      hj u (by simp [Border.dot,Lens.linear]) (supportSum s f)
  let j := n-1-k
  have w : j≤6 := by unfold j;omega
  obtain ⟨i,hi,u,low,f⟩ := r.mark s (tiltR (-tilt j))
  have e := cap r u (z:=-tilt j) (by have := tiltRange w;omega)
  have ok := oppositeSteps (swept r s c low e) l
  refine eliminate b small (show j<n by unfold j;omega) w ?_ ?_ ok
    (show 0<n-i by omega) (by omega) ?_ ?_
  · rw [backward,Nat.sub_zero,t];simp [mirror,rootV]
  · rw [backward,Nat.sub_self,r.start];simp [mirror,rootV]
  · rw [backward,show n-(n-i)=i by omega]
    simpa only [Border.dot,one_mul,Lens.linear,neg_neg] using (reflectLinear (-tilt j) (p i)).symm
  · rw [reverseSum]
    exact supportSum s f

end
end Block
