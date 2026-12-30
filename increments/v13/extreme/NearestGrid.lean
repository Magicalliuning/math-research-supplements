import DiscreteCount

/-! Nearest-integer rounding preserves every normalized anchor. -/
namespace V13.Orbit.Motion
noncomputable section
variable {N : ℕ} {ι : Type} {r : ι} {v : ι → E}

theorem exactHalfRound (pos : 0 < N) (x : ℝ) (mem : |x| ≤ 1) :
    ∃ m : Fin (2*N+1), |pointAt N m-x| ≤ 1/(2*N) ∧
      (x = 0 → pointAt N m = 0) ∧ (x = 1 → pointAt N m = 1) := by
  have np : (0:ℝ) < N := by exact_mod_cast pos
  by_cases hz : x=0
  · subst x
    let i : Fin (2*N+1) := ⟨N,by omega⟩
    have q := (gridZero pos i).mpr rfl
    exact ⟨i,by rw [q,sub_self,abs_zero];positivity,fun _ => q,by norm_num⟩
  by_cases ho : x=1
  · subst x
    let i : Fin (2*N+1) := ⟨2*N,by omega⟩
    have q := (gridOne pos i).mpr rfl
    exact ⟨i,by rw [q,sub_self,abs_zero];positivity,by norm_num,fun _ => q⟩
  obtain ⟨hl,hu⟩ := abs_le.mp mem
  let y := (x+1)*(N:ℝ)+1/2
  have y0 : 0 ≤ y := add_nonneg (mul_nonneg (by linarith only [hl]) np.le) (by norm_num)
  have le : ⌊y⌋₊ < 2*N+1 := by
    have a : (⌊y⌋₊:ℝ) < ((2*N+1:ℕ):ℝ) := by
      apply (Nat.floor_le y0).trans_lt
      unfold y
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hu np.le]
    exact_mod_cast a
  refine ⟨⟨⌊y⌋₊,le⟩,?_,fun z => (hz z).elim,fun h => (ho h).elim⟩
  change |((⌊y⌋₊:ℝ)-N)/N-x| ≤ 1/(2*N)
  have lo := Nat.floor_le y0
  have hi := Nat.lt_floor_add_one y
  unfold y at lo hi
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [lo,hi]

theorem halfGrid (pos : 0 < N) (bv : box v r) :
    ∃ a : Lattice ι N, box (decode a) r ∧ close (decode a) v (1/(2*N)) := by
  choose a near zero one using fun i j => exactHalfRound pos (v i j) (bv.2.2 i j)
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

end
end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.halfGrid
