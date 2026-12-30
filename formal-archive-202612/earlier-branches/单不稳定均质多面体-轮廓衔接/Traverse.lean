import Order

namespace Border
open Shadow Lens Mesh Real
noncomputable section

structure Steps (q : ℕ → P) (k : ℕ) : Prop where
  first : q 0=rootV
  follows : ∀ i, i<k →
    -1 < (q (i+1)).x ∧ 0 < Shadow.turn O (q (i+1)) (q i) ∧
    0 ≤ Shadow.turn rootV (q (i+1)) (q i) ∧ 0 ≤ Shadow.slope O (q (i+1)) (q i)

def cost (z : ℤ) (u v : P) := Shadow.turn O v u * (Lens.linear z u + Lens.linear z v)
def A (q : ℕ → P) (k : ℕ) := ∑ i ∈ Finset.range k, Shadow.turn O (q (i+1)) (q i)
def B (z : ℤ) (q : ℕ → P) (k : ℕ) := ∑ i ∈ Finset.range k, cost z (q i) (q (i+1))
def Mark (z : ℤ) (X : ℝ) (q : ℕ → P) (j : ℕ) (f : Bool) :=
  f=true → ∃ i, 0 < i ∧ i≤j ∧ X=Lens.linear z (q i)

variable {q p : ℕ → P} {k n : ℕ} {z : ℤ} {X : ℝ} {f : Bool}

theorem Mark.step (h : Mark z X q (k+1) f) : ∃ m : Move,
    m.dst=f ∧ Mark z X q k m.src ∧ (m=.take → X=Lens.linear z (q (k+1))) := by
  cases f with
  | false => exact ⟨.skip,rfl,by simp [Mark,Move.src],by simp⟩
  | true =>
    obtain ⟨i,hi,li,e⟩ := h rfl
    by_cases t : i=k+1
    · exact ⟨.take,rfl,by simp [Mark,Move.src],fun _ => t ▸ e⟩
    exact ⟨.keep,rfl,fun _ => ⟨i,hi,by omega,e⟩,by simp⟩

theorem Steps.strict (w : Steps q k) (h : 0<k) : -1 < (q k).x := by
  cases k with
  | zero => omega
  | succ i => exact (w.follows i (by omega)).1

theorem Steps.lower (w : Steps q k) : -1 ≤ (q k).x := by
  by_cases e : k=0
  · rw [e,w.first]; exact le_rfl
  exact (w.strict (by omega)).le

theorem Steps.traverse (w : Steps q k) (mark : Mark z X q k f) :
    ∃ a r, Polar (q k) a r ∧ Chain z X k a r f (A q k) (B z q k) := by
  induction k generalizing f with
  | zero =>
    have h : f=false := by
      cases f
      · rfl
      · obtain ⟨i,hi,li,_⟩ := mark rfl;omega
    have pt : q 0=atAngle 0 1 := by simp [w.first,rootV,atAngle]
    refine ⟨0,1,⟨le_rfl,by positivity,one_pos,pt⟩,?_⟩
    simpa [A,B,h] using (Chain.root (z:=z) (X:=X))
  | succ k ih =>
    obtain ⟨m,mf,old,hit⟩ := mark.step
    have u : Steps q k := ⟨w.first,fun i hi => w.follows i (by omega)⟩
    obtain ⟨a,r,p,chain⟩ := ih u old
    obtain ⟨x,o,d,t⟩ := w.follows k (by omega)
    have ne : q (k+1) ≠ O := by intro e;rw [e] at o;simp [Shadow.turn] at o
    obtain ⟨b,s,h⟩ := polar ne
    obtain ⟨low,high⟩ := progress p h u.lower x o d
    refine ⟨b,s,h,?_⟩
    unfold A B cost
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← mf,h.point,p.point]
    rw [h.point,p.point] at d t
    rw [h.point] at hit
    exact Chain.append b s m chain low.le high h.pos t d hit

def firstArm (p : ℕ → P) (i : ℕ) := mirror (p i)
def secondArm (p : ℕ → P) (n i : ℕ) := p (n-i)

theorem Root.above (r : Root p n) (i : ℕ) (h : 0 < i) (l : i<n) : -1 < (p i).x := by
  have e := r.strict i h l
  rw [r.start] at e
  simp only [Shadow.slope,O,rootV] at e
  linarith

theorem Cut.steps (r : Root p n) (h : Cut p n k) :
    Steps (firstArm p) k ∧ Steps (secondArm p n) (n-1-k) := by
  have l := h.bound
  have g (i : ℕ) (hi : i<n) : 0 ≤ Shadow.turn rootV (p i) (p (i+1)) := by
    rw [← r.start]
    exact r.corner 0 (Nat.zero_le _) i hi
  constructor
  · refine ⟨by simp [firstArm,r.start,rootV,mirror],?_⟩
    intro i hi
    unfold firstArm
    have a := reflectTurn O (p i) (p (i+1))
    have b := reflectTurn rootV (p i) (p (i+1))
    rw [show mirror O=O by simp [mirror,O]] at a
    rw [show mirror rootV=rootV by simp [mirror,rootV]] at b
    rw [a,b,reflectSlope]
    exact ⟨r.above (i+1) (by omega) (by omega),r.inside i (by omega),g i (by omega),
      h.left (i+1) (by omega) hi⟩
  · refine ⟨by simp [secondArm,r.last,r.start],?_⟩
    intro i hi
    unfold secondArm
    have d : n-i=n-(i+1)+1 := by omega
    rw [d]
    exact ⟨r.above _ (by omega) (by omega),r.inside _ (by omega),g _ (by omega),
      h.right _ (by omega) (by omega)⟩

end
end Border
