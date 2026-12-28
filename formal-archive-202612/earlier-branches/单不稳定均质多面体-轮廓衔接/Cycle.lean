import Geometry

namespace Border
open Shadow Lens Mesh Real
noncomputable section

/-- A closed CCW list of genuine projected corners in coordinates
centred at the projected mass centre. Endpoints are repeated only at n.
Side tests (including the strict test off a side) are finite. -/
structure Loop (p : ℕ → P) (n : ℕ) : Prop where
  size : 3 ≤ n
  last : p n = p 0
  inside : ∀ i, i<n → 0 < Shadow.turn O (p i) (p (i+1))
  side : ∀ i, i<n → ∀ j, j≤n → 0 ≤ Shadow.turn (p i) (p (i+1)) (p j)
  distinct : ∀ i, i<n → ∀ j, j<n → i≠j →
    0 < Shadow.turn (p i) (p (i+1)) (p j) + Shadow.turn (p i) (p (i+1)) (p (j+1))
  bend : ∀ i, 0 < i → i<n → 0 < Shadow.turn (p (i-1)) (p i) (p (i+1))
  seam : 0 < Shadow.turn (p (n-1)) (p 0) (p 1)
  simple : ∀ i, 0 < i → i<n → p i ≠ p 0

def Back (p : ℕ → P) (i : ℕ) := 0 ≤ Shadow.slope O (p i) (p (i-1))
def Ahead (p : ℕ → P) (i : ℕ) := 0 ≤ Shadow.slope O (p i) (p (i+1))

structure Root (p : ℕ → P) (n : ℕ) : Prop extends Loop p n where
  start : p 0 = rootV
  escape : ∀ i, 0 < i → i<n → Back p i ∨ Ahead p i

structure Cut (p : ℕ → P) (n k : ℕ) : Prop where
  bound : k<n
  left : ∀ i, 0 < i → i≤k → Back p i
  right : ∀ i, k < i → i<n → Ahead p i
  outL : Shadow.slope O (p k) (p (k+1)) < 0
  outR : Shadow.slope O (p (k+1)) (p k) < 0

variable {p : ℕ → P} {n k : ℕ}

theorem nonzero {u v : P} (pos : 0 < Shadow.turn O u v) : u ≠ v := by
  rintro rfl
  simp [Shadow.turn,mul_comm] at pos

theorem rise {u v : P} (ne : u ≠ v) (s : 0 ≤ Shadow.slope O u v) :
    dist2 O u < dist2 O v :=
  lt_of_not_ge fun h => (far h ne).not_ge s

theorem Root.farthest (r : Root p n) :
    ∀ i, i≤n → dist2 O (p i) ≤ dist2 O (p 0) := by
  obtain ⟨i,hi,best⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun j => dist2 O (p j)) ⟨0,by simp⟩
  have li := Finset.mem_range.mp hi
  have e : p i = p 0 := by
    by_cases h : i=0
    · rw [h]
    by_cases h' : i=n
    · rw [h',r.last]
    exfalso
    rcases r.escape i (by omega) (by omega) with a|a
    · have ne := nonzero (r.inside (i-1) (by omega))
      rw [show i-1+1=i by omega] at ne
      exact (rise ne.symm a).not_ge (best _ (Finset.mem_range.mpr (by omega)))
    · exact (rise (nonzero (r.inside i (by omega))) a).not_ge
        (best _ (Finset.mem_range.mpr (by omega)))
  intro j hj
  simpa only [e] using best j (Finset.mem_range.mpr (by omega))

theorem Root.strict (r : Root p n) (i : ℕ) (hi : 0 < i) (l : i<n) :
    Shadow.slope O (p 0) (p i) < 0 :=
  far (r.farthest i l.le) (r.simple i hi l).symm

theorem Root.x (r : Root p n) (i : ℕ) (l : i≤n) : -1 ≤ (p i).x := by
  by_cases h : i=0 ∨ i=n
  · have e : p i = p 0 := h.elim (fun e => congrArg p e) (fun e => e ▸ r.last)
    rw [e,r.start]; exact le_rfl
  have e := r.strict i (by omega) (by omega)
  rw [r.start] at e
  simp only [Shadow.slope,O,rootV] at e
  linarith

theorem exclusive {u v w : P} (a : 0 < Shadow.turn O u v)
    (b : 0 < Shadow.turn O v w) (c : 0 < Shadow.turn u v w)
    (s : 0 ≤ Shadow.slope O v u) : Shadow.slope O v w < 0 := by
  have pos : 0 < v.x^2+v.y^2 := by
    by_cases e : v.x=0
    · have en : v.y≠0 := by
        intro f
        simp [Shadow.turn,O,e,f] at b
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero en)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)
  have id : Shadow.turn O v w*Shadow.slope O v u+Shadow.turn O u v*Shadow.slope O v w =
      -(v.x^2+v.y^2)*Shadow.turn u v w := by simp only [Shadow.slope,Shadow.turn,O]; ring
  apply neg_of_mul_neg_right _ a.le
  linarith only [id,mul_neg_of_neg_of_pos (neg_neg_of_pos pos) c,mul_nonneg b.le s]

theorem Root.only (r : Root p n) (i : ℕ) (h : 0 < i) (l : i<n) (a : Back p i) :
    Shadow.slope O (p i) (p (i+1)) < 0 := by
  have t := r.inside (i-1) (by omega)
  rw [show i-1+1=i by omega] at t
  exact exclusive t (r.inside i l) (r.bend i h l) a

theorem Root.split (r : Root p n) : ∃ k, Cut p n k := by
  classical
  have sz := r.size
  let S := (Finset.range n).filter fun i => i=0 ∨ Back p i
  have ne : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl rfl⟩⟩
  let k := S.max' ne
  obtain ⟨lt,br⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  have bound : k<n := Finset.mem_range.mp lt
  have right (i : ℕ) (h : k < i) (l : i<n) : ¬Back p i := by
    intro a
    exact h.not_ge (Finset.le_max' S i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,Or.inr a⟩))
  have left (i : ℕ) (h : 0 < i) (l : i≤k) : Back p i := by
    induction l using Nat.decreasingInduction with
    | self => exact br.resolve_left (by omega)
    | of_succ i le ih =>
      have a := ih (by omega)
      exact (r.escape i h (by omega)).resolve_right fun b =>
        (rise (nonzero (r.inside i (by omega))) b).not_ge
          (rise (nonzero (r.inside i (by omega))).symm a).le
  refine ⟨k,bound,left,fun i h l => (r.escape i (by omega) l).resolve_left (right i h l),?_,?_⟩
  · by_cases h : k=0
    · rw [h]; exact r.strict 1 (by omega) (by omega)
    exact r.only k (by omega) bound (left k (by omega) le_rfl)
  · by_cases h : k+1=n
    · rw [h,r.last]; exact r.strict k (by omega) bound
    exact lt_of_not_ge (right (k+1) (by omega) (by omega))

theorem Cut.unique {a : ℕ} (r : Root p n) (x : Cut p n a) (y : Cut p n k) : a=k := by
  have le {s t : ℕ} (u : Cut p n s) (v : Cut p n t) : s≤t := by
    by_contra! h
    exact (r.only s (by omega) u.bound (u.left s (by omega) le_rfl)).not_ge
      (v.right s h u.bound)
  exact le_antisymm (le x y) (le y x)

end
end Border
