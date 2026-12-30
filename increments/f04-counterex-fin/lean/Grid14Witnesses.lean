import OMAStatements.S_maximum_axis_parallel_square_free_grid_subsets

/-!
# Kernel-Certified 112-Point Square-Free Witnesses on the 14×14 Grid

Certifies against the exact upstream predicate
`OMA.S_maximum_axis_parallel_square_free_grid_subsets.HasSquare` that three
pairwise distant 112-point configurations (a Karpov-family representative and
the two independent boards A and B reported by @ddanila) are square-free
subsets of `Finset.range 14 ×ˢ Finset.range 14` of cardinality 112.

Note: `OMA.S_maximum_axis_parallel_square_free_grid_subsets.main` asserts the
matching upper bound `S.card ≤ 112`, which remains open.
-/

namespace F04.Grid14

open OMA.S_maximum_axis_parallel_square_free_grid_subsets

def grid14 : Finset (ℕ × ℕ) :=
  Finset.range 14 ×ˢ Finset.range 14

def bitAt (rows : List ℕ) (x y : ℕ) : Bool :=
  (rows.getD y 0).testBit x

def boardOfRows (rows : List ℕ) : Finset (ℕ × ℕ) :=
  grid14.filter fun p => bitAt rows p.1 p.2

lemma boardOfRows_subset (rows : List ℕ) : boardOfRows rows ⊆ grid14 :=
  Finset.filter_subset _ _

def noSquareCheck (rows : List ℕ) : Bool :=
  (List.range 14).all fun d =>
    d == 0 ||
    (List.range (14 - d)).all fun x =>
      (List.range (14 - d)).all fun y =>
        !(bitAt rows x y && bitAt rows (x + d) y &&
          bitAt rows x (y + d) && bitAt rows (x + d) (y + d))

lemma mem_boardOfRows_iff {rows : List ℕ} {x y : ℕ} :
    (x, y) ∈ boardOfRows rows ↔ x < 14 ∧ y < 14 ∧ bitAt rows x y = true := by
  simp [boardOfRows, grid14, and_assoc]

lemma noSquare_of_check {rows : List ℕ} (h : noSquareCheck rows = true) :
    ¬ HasSquare (boardOfRows rows) := by
  rintro ⟨x, y, d, hd, h1, h2, h3, h4⟩
  rw [mem_boardOfRows_iff] at h1 h2 h3 h4
  have hd_lt : d < 14 := by omega
  have hx_lt : x < 14 - d := by omega
  have hy_lt : y < 14 - d := by omega
  have hcheck := h
  unfold noSquareCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have h1' := hcheck d (List.mem_range.mpr hd_lt)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1'
  rcases h1' with rfl | h2'
  · omega
  · rw [List.all_eq_true] at h2'
    have h3' := h2' x (List.mem_range.mpr hx_lt)
    rw [List.all_eq_true] at h3'
    have h4' := h3' y (List.mem_range.mpr hy_lt)
    simp [h1.2.2, h2.2.2, h3.2.2, h4.2.2] at h4'

def countRow (m : ℕ) : ℕ :=
  ((List.range 14).map fun x => if m.testBit x then 1 else 0).sum

def countBoard (rows : List ℕ) : ℕ :=
  ((List.range 14).map fun y => countRow (rows.getD y 0)).sum

lemma sum_range_eq_list_map_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

lemma card_boardOfRows (rows : List ℕ) :
    (boardOfRows rows).card = countBoard rows := by
  rw [boardOfRows, Finset.card_filter, grid14, Finset.sum_product_right]
  simp only [sum_range_eq_list_map_sum, countBoard, countRow, bitAt]; congr

/-- Karpov-family representative (112 points, matching all 54 Karpov P-core bits). -/
def karpovRows : List ℕ :=
  [5566, 11627, 7117, 13895, 7409, 12627, 10814, 7957, 12967, 9162, 14483, 9426, 9661, 8042]

/-- Independent 112-point island A reported by @ddanila (parity [28,28,28,28]). -/
def ddanilaARows : List ℕ :=
  [13941, 990, 14995, 5561, 13453, 11851, 14398, 5699, 3537, 14699, 11069, 6886, 14002, 9694]

/-- Independent 112-point island B reported by @ddanila (parity [26,28,28,30]). -/
def ddanilaBRows : List ℕ :=
  [15787, 6010, 13009, 10934, 13541, 6223, 4033, 10617, 15383, 10013, 8755, 15244, 3770, 13806]

theorem karpov_witness :
    boardOfRows karpovRows ⊆ grid14 ∧
    ¬ HasSquare (boardOfRows karpovRows) ∧
    (boardOfRows karpovRows).card = 112 :=
  ⟨boardOfRows_subset _, noSquare_of_check (by decide), by rw [card_boardOfRows]; decide⟩

theorem ddanilaA_witness :
    boardOfRows ddanilaARows ⊆ grid14 ∧
    ¬ HasSquare (boardOfRows ddanilaARows) ∧
    (boardOfRows ddanilaARows).card = 112 :=
  ⟨boardOfRows_subset _, noSquare_of_check (by decide), by rw [card_boardOfRows]; decide⟩

theorem ddanilaB_witness :
    boardOfRows ddanilaBRows ⊆ grid14 ∧
    ¬ HasSquare (boardOfRows ddanilaBRows) ∧
    (boardOfRows ddanilaBRows).card = 112 :=
  ⟨boardOfRows_subset _, noSquare_of_check (by decide), by rw [card_boardOfRows]; decide⟩

theorem exists_112_square_free :
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range 14 ×ˢ Finset.range 14 ∧ ¬ HasSquare S ∧ S.card = 112 :=
  ⟨boardOfRows karpovRows, karpov_witness⟩

end F04.Grid14

#print axioms F04.Grid14.karpov_witness
#print axioms F04.Grid14.ddanilaA_witness
#print axioms F04.Grid14.ddanilaB_witness
#print axioms F04.Grid14.exists_112_square_free
