import FloorGrid
import FloorWeightSeven

/-! Finite certificates for floor sums of total coefficient eight. The first
rank row peels the five forbidden partitions. Each other rank row peels all
partitions except one specified compulsory partition. Rank 22 marks an omission.
Numerators in the probe tables use the common denominator 840. -/
namespace FloorWeightEight

abbrev Row := Fin 22

def terms : Row → List ℕ := ![
    [1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,2],
    [1,1,1,1,1,3],
    [1,1,1,1,2,2],
    [1,1,1,1,4],
    [1,1,1,2,3],
    [1,1,1,5],
    [1,1,2,2,2],
    [1,1,2,4],
    [1,1,3,3],
    [1,1,6],
    [1,2,2,3],
    [1,2,5],
    [1,3,4],
    [1,7],
    [2,2,2,2],
    [2,2,4],
    [2,3,3],
    [2,6],
    [3,5],
    [4,4],
    [8]]
def val (i : Row) (k : ℕ) : ℕ := FloorSumResearch.gridValue (terms i) k 840
def required : Fin 4 → Row := ![5, 7, 9, 15]
def core : Finset Row := Finset.univ.image required
def allowed : Finset Row := Finset.univ.filter fun i => 5 ≤ i.val

def rank : Fin 5 → Row → ℕ := ![![0, 1, 2, 3, 4, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
    ![0, 1, 2, 3, 4, 22, 6, 7, 9, 5, 14, 10, 13, 15, 19, 8, 12, 11, 18, 17, 16, 20],
    ![0, 1, 2, 3, 5, 6, 8, 22, 9, 7, 14, 10, 13, 15, 19, 4, 12, 11, 18, 17, 16, 20],
    ![0, 1, 2, 3, 4, 5, 6, 7, 9, 22, 14, 10, 13, 15, 19, 8, 12, 11, 18, 17, 16, 20],
    ![0, 1, 2, 3, 5, 6, 8, 4, 9, 7, 14, 10, 13, 15, 19, 22, 12, 11, 18, 17, 16, 20]]
def probe : Fin 5 → Row → ℕ := ![![420, 560, 420, 630, 560, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![420, 560, 420, 630, 560, 1, 420, 630, 560, 504, 630, 700, 280, 504, 105, 280, 336, 210, 120, 140, 168, 1],
    ![420, 560, 420, 630, 560, 672, 420, 1, 560, 504, 630, 700, 280, 504, 105, 280, 336, 210, 120, 140, 168, 1],
    ![420, 560, 420, 630, 560, 504, 420, 630, 560, 1, 630, 700, 280, 504, 105, 280, 336, 210, 120, 140, 168, 1],
    ![420, 560, 420, 630, 560, 672, 420, 280, 560, 504, 630, 700, 280, 504, 105, 1, 336, 210, 120, 140, 168, 1]]
private def knot : Fin 22 → ℕ := ![0, 105, 120, 140, 168, 210, 240, 280, 315, 336, 360, 420, 480, 504, 525, 560, 600, 630, 672, 700, 720, 735]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem term_data : ∀ i : Row, (terms i).sum = 8 ∧ ∀ n ∈ terms i, 0 < n ∧ n ∣ 840 := by decide +kernel

theorem coverage : ∀ ns ∈ FloorWeightSeven.compositions 8, ∃ i : Row, ns.Perm (terms i) := by decide +kernel

theorem separation : ∀ i j : Row, i ≠ j → ∃ m : Fin 22, val i (knot m) ≠ val j (knot m) := by decide +kernel

theorem separate_some (i j : Row) (h : i ≠ j) : ∃ k : ℕ, val i k ≠ val j k := by
  obtain ⟨m,hm⟩ := separation i j h
  exact ⟨knot m,hm⟩

theorem peel_certificate : ∀ c : Fin 5, ∀ i j : Row, rank c i < 22 →
    (c = 0 ∨ rank c j < 22) → i ≠ j → rank c i ≤ rank c j →
    val i (probe c i) < val j (probe c i) := by decide +kernel
theorem positive_probes : ∀ c i, 0 < probe c i := by decide +kernel
theorem forbidden_ranks : ∀ i : Row, i ∉ allowed → rank 0 i < 22 := by decide +kernel
theorem missing_ranks : ∀ m : Fin 4, ∀ i : Row, i ≠ required m → rank m.succ i < 22 := by decide +kernel

def left (k : ℕ) : Row := if k < 420 then 7 else 5
def right (k : ℕ) : Row := if k < 420 then 15 else if k < 560 then 9 else 7
def level (k : ℕ) : ℕ := if k < 420 then 0 else if k < 560 then 2 else if k < 840 then 3 else 8

theorem core_pairs : ∀ k : Fin 841, left k ∈ core ∧ right k ∈ core ∧ left k ≠ right k ∧
    val (left k) k = level k ∧ val (right k) k = level k := by decide +kernel
theorem edge_values : ∀ i : Row, i ∈ allowed →
    2 ≤ val i 420 ∧ 3 ≤ val i 560 ∧ 8 ≤ val i 840 := by decide +kernel

theorem val_mono (i : Row) {a b : ℕ} (h : a ≤ b) : val i a ≤ val i b := by
  suffices mono : ∀ ns : List ℕ,
      FloorSumResearch.gridValue ns a 840 ≤ FloorSumResearch.gridValue ns b 840 by
    exact mono (terms i)
  intro ns
  induction ns with
  | nil => exact le_rfl
  | cons n ns ih => exact Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left n h)) ih

theorem above_level {i : Row} (hi : i ∈ allowed) (k : Fin 841) : level k ≤ val i k := by
  obtain ⟨ha,hb,hc⟩ := edge_values i hi
  unfold level
  split_ifs with h j l
  · exact Nat.zero_le _
  · exact ha.trans (val_mono i (by omega))
  · exact hb.trans (val_mono i (by omega))
  · exact hc.trans (val_mono i (by omega))

theorem interval_count : (Finset.Icc core allowed).card = 8192 := by
  rw [Finset.card_Icc_finset (by decide +kernel : core ⊆ allowed)]
  decide +kernel

end FloorWeightEight
