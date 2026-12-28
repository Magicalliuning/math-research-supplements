import Cover

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

/-- Tangent coordinates. All shape manipulations in this chart apply to
area moments only. The three-dimensional dot products stay in the original frame. -/
def a : P := ⟨1,0⟩
def b : P := ⟨0,1⟩
def z (u : P) := u.x+u.y-1
def area (u : ℕ → P) (n : ℕ) (c : P) := ∑ i ∈ Finset.range n, D u i c
def mass (u : ℕ → P) (n : ℕ) (c : P) (f : P → ℝ) :=
  ∑ i ∈ Finset.range n, D u i c*(f c+f (u i)+f (u (i+1)))

theorem diff (c d u v : P) :
    Shadow.turn c u v = Shadow.turn d u v+(Shadow.turn d v c-Shadow.turn d u c) := by
  unfold Shadow.turn;ring

theorem massShift {u : ℕ → P} {n : ℕ} (h : u n=u 0) (c d : P) (F : Form) :
    mass u n c F.eval = mass u n d F.eval := by
  simpa only [mass,D,Border.residual,mul_zero,sub_zero] using shiftSum h F 0 d c

theorem areaShift {u : ℕ → P} {n : ℕ} (h : u n=u 0) (c d : P) :
    area u n c = area u n d := by
  let f (i : ℕ) := Shadow.turn d (u i) c
  have e (i : ℕ) : D u i c=D u i d+(f (i+1)-f i) := diff _ _ _ _
  unfold area
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_range_sub f n]
  simp [f,h]

/-- Lists are the base in counterclockwise order, starting at the
first of the two far tangent contacts, then reaching b at index m.
All fields are point or side tests. Zero determinant is allowed on the
arc facing the apex. No assumed section, fan area or centroid equation. -/
structure Data (u : ℕ → P) (m k : ℕ) : Prop where
  first : u 0=a
  contact : u m=b
  last : u (m+k)=a
  rear : 0<m
  front : 0<k
  quad : ∀ i, i≤m+k → 0 ≤ (u i).x ∧ 0 ≤ (u i).y
  support : ∀ i, i<m+k → ∀ j, j≤m+k → 0 ≤ D u i (u j)
  high : ∀ i, i≤m → 0 ≤ z (u i)
  low : ∀ i, m ≤ i → i≤m+k → z (u i) ≤ 0
  visible : ∀ i, m ≤ i → i<m+k → D u i O ≤ 0

/-- Replace the near chain by b, the projection O, and a. -/
def hull (u : ℕ → P) (m i : ℕ) := if i≤m then u i else if i=m+1 then O else a

variable {u : ℕ → P} {m k : ℕ}
theorem Data.atA (s : Data u m k) (i : ℕ) (h : i<m+k) : 0 ≤ D u i a :=
  s.first ▸ s.support i h 0 (Nat.zero_le _)
theorem Data.atB (s : Data u m k) (i : ℕ) (h : i<m+k) : 0 ≤ D u i b := by
  rw [← s.contact];exact s.support i h m (by omega)

theorem Data.closed (s : Data u m k) : u (m+k)=u 0 := s.last.trans s.first.symm

theorem Data.hclosed (s : Data u m k) : hull u m (m+2)=hull u m 0 := by
  simp [hull,s.first]

theorem replaceArc (u : ℕ → P) (m : ℕ) (F : P → P → ℝ) :
    (∑ i ∈ Finset.range (m+2), F (hull u m i) (hull u m (i+1))) =
      (∑ i ∈ Finset.range m, F (u i) (u (i+1))) + F (u m) O + F O a := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  have e : (∑ i ∈ Finset.range m, F (hull u m i) (hull u m (i+1))) =
      ∑ i ∈ Finset.range m, F (u i) (u (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    simp only [hull,if_pos (show i≤m by omega),if_pos (show i+1≤m by omega)]
  rw [e]
  simp [hull]

theorem Data.harea (s : Data u m k) : area (hull u m) (m+2) a=area u m a+1 := by
  unfold area D
  rw [replaceArc u m (fun v w => Shadow.turn a v w),s.contact]
  norm_num [Shadow.turn,a,b,O]

theorem Data.hmass (s : Data u m k) (c : P) (F : P → ℝ)
    (e : c=a ∨ c=b) :
    mass (hull u m) (m+2) c F=mass u m c F+(F a+F b+F O) := by
  unfold mass D
  rw [replaceArc u m (fun v w => Shadow.turn c v w*(F c+F v+F w)),s.contact]
  have aa : Shadow.turn a b O=1 := by norm_num [Shadow.turn,a,b,O]
  have bb : Shadow.turn b O a=1 := by norm_num [Shadow.turn,a,b,O]
  rcases e with rfl|rfl
  · rw [aa,show Shadow.turn a O a=0 by simp [Shadow.turn]];ring
  · rw [bb,show Shadow.turn b b O=0 by simp [Shadow.turn]];ring

theorem Data.inclusion (s : Data u m k) : area u (m+k) a ≤ area (hull u m) (m+2) a := by
  rw [areaShift s.closed a O,areaShift s.hclosed a O]
  unfold area D
  rw [replaceArc u m (fun v w => Shadow.turn O v w),
    show Shadow.turn O (u m) O=0 by simp [Shadow.turn],
    show Shadow.turn O O a=0 by simp [Shadow.turn],add_zero,add_zero,Finset.sum_range_add]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro i hi
  have := Finset.mem_range.mp hi
  exact s.visible (m+i) (by omega) (by omega)

end
end Chord
