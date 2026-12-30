import IntegerRows

/-! Testing one finite raw lattice with bounded integer coefficients is
complete at fixed conditioning. The lattice is in the normalized list
coordinates; there is no rounding of the centroid. -/
open V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

abbrev Lattice (ι : Type) (N : ℕ) := ι → Fin 3 → Fin (2*N+1)

variable {N : ℕ} {ι : Type} {r : ι} {p : ι → ι} {v : ι → E} {k : ℕ}

def pointAt (N : ℕ) (m : Fin (2*N+1)) : ℝ := ((m.val:ℝ)-N)/N

def decode (a : Lattice ι N) (i : ι) : E := WithLp.toLp 2 fun j => pointAt N (a i j)

theorem pointIn (pos : 0 < N) (m : Fin (2*N+1)) : |pointAt N m| ≤ 1 := by
  have np : (0:ℝ) < N := by exact_mod_cast pos
  have hi : (m.val:ℝ) ≤ 2*N := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  have lo : (0:ℝ) ≤ m.val := Nat.cast_nonneg _
  unfold pointAt
  rw [abs_div,abs_of_pos np,div_le_iff₀ np]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem snap (pos : 0 < N) (x : ℝ) (mem : |x| ≤ 1) :
    ∃ m : Fin (2*N+1), |pointAt N m-x| ≤ 1/N ∧
      (x = 0 → pointAt N m = 0) ∧ (x = 1 → pointAt N m = 1) := by
  have np : (0:ℝ) < N := by exact_mod_cast pos
  obtain ⟨hl,hu⟩ := abs_le.mp mem
  let y := (x+1)*(N:ℝ)
  have y0 : 0 ≤ y := mul_nonneg (by linarith only [hl]) np.le
  have y2 : y ≤ (↑(2*N:ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) np.le
  have le : ⌊y⌋₊ ≤ 2*N := by exact_mod_cast (Nat.floor_le y0).trans y2
  refine ⟨⟨⌊y⌋₊,Nat.lt_succ_of_le le⟩,?_,?_,?_⟩
  · change |((⌊y⌋₊:ℝ)-N)/N-x| ≤ 1/N
    have lo := Nat.floor_le y0
    have hi := Nat.lt_floor_add_one y
    unfold y at lo hi
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [lo,hi]
  · rintro rfl
    simp [pointAt,y]
  rintro rfl
  have eq : y = (↑(2*N:ℕ):ℝ) := by unfold y;push_cast;ring
  simp only [pointAt,eq,Nat.floor_natCast]
  push_cast
  field_simp
  ring

theorem gridNear (pos : 0 < N) (bv : box v r) :
    ∃ a : Lattice ι N, box (decode a) r ∧ close (decode a) v (1/(N:ℝ)) := by
  choose a near zero one using fun i j => snap pos (v i j) (bv.2.2 i j)
  refine ⟨a,⟨?_,?_,fun i j => pointIn pos (a i j)⟩,near⟩
  · ext j
    exact zero r j (by rw [bv.1];rfl)
  intro j
  obtain ⟨i,h⟩ := bv.2.1 j
  refine ⟨i,?_⟩
  ext k
  by_cases e : k=j
  · subst k
    have unit : axis j j = 1 := by simp [axis]
    exact (one i j (by rw [h,unit])).trans unit.symm
  have vanish : axis j k = 0 := by simp [axis,e]
  exact (zero i k (by rw [h,vanish])).trans vanish.symm

def gridTest (r : ι) (p : ι → ι) (k N : ℕ) :=
  ∀ a : Lattice ι N, box (decode a) r → integerTest (decode a) r p k N

variable [Fintype ι]
theorem grid_iff : cover r p k ↔ ∃ N : ℕ, 0 < N ∧ gridTest r p k N := by
  constructor
  · intro c
    obtain ⟨M,h⟩ := integerUniform c
    exact ⟨M+1,Nat.succ_pos _,fun a b => h _ (Nat.le_succ M) _ b⟩
  rintro ⟨N,pos,all⟩
  apply cover_iff.mpr
  intro v bv
  obtain ⟨a,ba,d⟩ := gridNear pos bv
  exact excludesNear ba bv d (integerRadius pos (all a ba))

theorem gridEventually (h : cover r p k) :
    ∃ M : ℕ, ∀ N ≥ M, gridTest r p k N := by
  obtain ⟨M,b⟩ := integerUniform h
  exact ⟨M,fun N le a h => b N le _ h⟩

def allGrid (n : ℕ) :=
  ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ gridTest r p k N

theorem lowerGrid (n : ℕ) : n < minimum ↔ allGrid n := by
  rw [lower]
  exact ⟨fun h r p t k => grid_iff.mp (h r p t k),
    fun h r p t k => grid_iff.mpr (h r p t k)⟩

theorem grid14 : minimum = 14 ↔ allGrid 13 := by
  rw [← lowerGrid];have := interval.2;omega

theorem grid13 : minimum = 13 ↔ allGrid 12 ∧ ¬allGrid 13 := by
  rw [← lowerGrid,← lowerGrid];omega

theorem fromGridFailure (tree : rooted r p)
    (bad : ∀ N : ℕ, 0 < N → ¬gridTest r p k N) :
    ∃ m ≤ Fintype.card ι, attainable m := by
  apply failedCover (k:=k) tree
  rintro c
  obtain ⟨N,pos,w⟩ := grid_iff.mp c
  exact bad N pos w

end V13.Orbit.Motion
#print V13.Orbit.Motion.gridTest
#print axioms V13.Orbit.Motion.gridNear
#print axioms V13.Orbit.Motion.grid_iff
#print axioms V13.Orbit.Motion.gridEventually
#print axioms V13.Orbit.Motion.lowerGrid
#print axioms V13.Orbit.Motion.grid13
#print axioms V13.Orbit.Motion.grid14
#print axioms V13.Orbit.Motion.fromGridFailure
