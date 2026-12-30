import FourClose

/-! Integer inverse certificate for the labelled four-terminal forest tests.
Liuning Peng with OpenAI Codex (GPT-6). -/

namespace ForestWords.Four
abbrev Idx := Fin 14
abbrev Vec := Idx → ℤ
def trial (i : Idx) : Probe := rep i.castSucc
def row (i : Fin 15) (j : Idx) : ℤ := check (colors i) (trial j)

/-- Twice the inverse of the first fourteen compatibility rows. -/
def inv (i j : Idx) : ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
    ![0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, -1, -1, 0],
    ![0, 0, 1, -1, 0, 0, 1, 0, 1, 0, 0, -1, -1, 0],
    ![0, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0],
    ![0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 1, -1, -1, 0],
    ![0, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, 2, 1, 1],
    ![0, 0, -1, 1, 1, -1, 0, -1, -1, -1, -1, 1, 2, 1],
    ![2, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0]] i j

def decode (v : Vec) (j : Idx) : ℤ := ∑ i, v i * inv i j
def pair (x y : Vec) : ℤ := ∑ j, decode x j * y j

set_option maxHeartbeats 3000000 in
theorem basis : ∀ i j : Idx, decode (row i.castSucc) j =
    (if j = i then 2 else 0) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem extra : ∀ j : Idx, decode (row 14) j =
    (if j = 7 then 2 else 0) + (if j = 8 then 2 else 0) +
    (if j = 9 then 2 else 0) + (if j = 10 then 2 else 0) -
    (if j = 11 then 2 else 0) - (if j = 12 then 2 else 0) - (if j = 13 then 2 else 0) := by decide +kernel

theorem pairBasis (i : Idx) (y : Vec) : pair (row i.castSucc) y = 2 * y i := by
  unfold pair
  simp [basis]

theorem pairExtra (y : Vec) :
    pair (row 14) y = 2*(y 7 + y 8 + y 9 + y 10 - y 11 - y 12 - y 13) := by
  unfold pair
  simp [extra,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

lemma pairAdd (x y z : Vec) :
    pair (fun i => x i + y i) z = pair x z + pair y z := by
  simp only [pair,decode,add_mul,Finset.sum_add_distrib]

lemma pairZero (z : Vec) : pair (fun _ => 0) z = 0 := by simp [pair,decode]

/-- Independence in the linear sense, for labelled forest probes. -/
theorem independent (c : Vec) (h : ∀ i : Idx, ∑ j, c j * row i.castSucc j = 0) :
    ∀ j, c j = 0 := by
  intro j
  have sym : ∀ i j : Idx, row i.castSucc j = row j.castSucc i := by decide +kernel
  have eq : 2 * c j = 0 := by
    calc
      _ = ∑ k, c k * decode (row k.castSucc) j := by
        simp [basis, mul_comm]
      _ = ∑ i, (∑ k, c k * row i.castSucc k) * inv i j := by
        simp only [decode,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [sym k i, mul_assoc]
      _ = 0 := by simp [h]
  omega

end ForestWords.Four
