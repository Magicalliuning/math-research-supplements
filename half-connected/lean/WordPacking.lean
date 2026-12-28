import MaskCertificate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Natural-number packing. All the operations in a closed instance reduce
in the kernel. The proof separates the no-carry condition on fibres from
the uniqueness of a key on an input table.
-/

open Finset
namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words

variable {α : Type*} {d : ℕ} {I : Finset α} {k v : α → ℕ}

def base (d : ℕ) : ℕ := 2 ^ d
def pos (d j : ℕ) : ℕ := 1 <<< (d*j)
def lane (d z j : ℕ) : ℕ := (z >>> (d*j)) % base d
def pack (d : ℕ) (I : Finset α) (k v : α → ℕ) : ℕ :=
  ∑ x ∈ I, v x * (base d) ^ k x

lemma base_pos (d : ℕ) : 0 < base d := Nat.two_pow_pos d
lemma pos_eq (d j : ℕ) : pos d j = base d ^ j := by
  simp only [pos, base, Nat.shiftLeft_eq, Nat.one_mul, pow_mul]

lemma lane_eq (d z j : ℕ) : lane d z j = z / (base d)^j % base d := by
  simp only [lane, Nat.shiftRight_eq_div_pow, base, pow_mul]

lemma lane_and (d z w j : ℕ) :
    lane d (z &&& w) j = lane d z j &&& lane d w j := by
  unfold lane base
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma lane_ext (hd : 0 < d) {z w : ℕ} (h : ∀ j, lane d z j = lane d w j) : z = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have he := congrArg (fun x : ℕ => x.testBit (i % d)) (h (i/d))
  have hi : i % d < d := Nat.mod_lt i hd
  simp only [lane, base, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_shiftRight, Nat.div_add_mod] at he
  exact he

private def tailWord (d : ℕ) (I : Finset α) (k v : α → ℕ) (j : ℕ) : ℕ :=
  ∑ x ∈ I, if j ≤ k x then v x * base d ^ (k x-j) else 0

private lemma advance (d : ℕ) (I : Finset α) (k v : α → ℕ) (j : ℕ) :
    tailWord d I k v j = (∑ x ∈ I with k x = j, v x) +
      base d * tailWord d I k v (j+1) := by
  simp only [tailWord, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rcases lt_trichotomy (k x) j with h | h | h
  · simp [h.ne, not_le.mpr h, show ¬ j+1 ≤ k x by omega]
  · simp [h]
  · have ht : k x-j = (k x-(j+1))+1 := by omega
    rw [if_pos h.le, if_neg h.ne', if_pos (show j+1 ≤ k x from h), zero_add, ht, pow_succ]
    ac_rfl

theorem lane_pack (h : ∀ j, (∑ x ∈ I with k x = j, v x) < base d) (j : ℕ) :
    lane d (pack d I k v) j = ∑ x ∈ I with k x = j, v x := by
  have hv : ∀ i, pack d I k v / base d ^ i = tailWord d I k v i := by
    intro i
    induction i with
    | zero => simp [pack, tailWord]
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, advance d I k v i,
        Nat.add_mul_div_left _ _ (base_pos d), Nat.div_eq_of_lt (h i), zero_add]
  rw [lane_eq, hv, advance, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h j)]

private lemma one_key {a : α} (ha : a ∈ I)
    (hi : Set.InjOn k (↑I : Set α)) :
    (∑ x ∈ I with k x = k a, v x) = v a := by
  have hs : I.filter (fun x => k x = k a) = {a} := by
    classical
    ext x
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => hi h.1 ha h.2, by rintro rfl; exact ⟨ha, rfl⟩⟩
  rw [hs, sum_singleton]

private lemma no_key {j : ℕ} (h : ¬∃ a ∈ I, k a = j) :
    (∑ x ∈ I with k x = j, v x) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  exact (h ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩).elim

lemma fit (hi : Set.InjOn k (↑I : Set α)) (hv : ∀ a ∈ I, v a < base d) :
    ∀ j, (∑ x ∈ I with k x = j, v x) < base d := by
  intro j
  by_cases h : ∃ a ∈ I, k a = j
  · obtain ⟨a,ha,rfl⟩ := h
    rw [one_key ha hi]
    exact hv a ha
  · rw [no_key h]
    exact base_pos _

theorem read (hi : Set.InjOn k (↑I : Set α))
    (hv : ∀ a ∈ I, v a < base d) {a : α} (ha : a ∈ I) :
    lane d (pack d I k v) (k a) = v a := by
  rw [lane_pack (fit hi hv), one_key ha hi]

theorem select (hd : 0 < d) (hi : Set.InjOn k (↑I : Set α))
    (hv : ∀ a ∈ I, v a < base d) (z : ℕ) :
    z &&& pack d I k v = pack d I k (fun a => lane d z (k a) &&& v a) := by
  have hs : ∀ a ∈ I, lane d z (k a) &&& v a < base d :=
    fun a ha => lt_of_le_of_lt Nat.and_le_right (hv a ha)
  apply lane_ext hd
  intro j
  rw [lane_and, lane_pack (fit hi hv), lane_pack (fit hi hs)]
  by_cases h : ∃ a ∈ I, k a = j
  · obtain ⟨a,ha,rfl⟩ := h
    rw [one_key ha hi, one_key ha hi]
  · rw [no_key h, no_key h, Nat.and_zero]

lemma pack_add (d : ℕ) (I : Finset α) (k u v : α → ℕ) :
    pack d I k u + pack d I k v = pack d I k (fun x => u x + v x) := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

lemma pack_scale (d : ℕ) (I : Finset α) (k v : α → ℕ) (z : ℕ) :
    z * pack d I k v = pack d I k (fun x => z * v x) := by
  simp only [pack, Finset.mul_sum, mul_assoc]

lemma pack_mul {β : Type*} (d : ℕ) (I : Finset α) (J : Finset β)
    (k v : α → ℕ) (l w : β → ℕ) :
    pack d I k v * pack d J l w =
      pack d (I ×ˢ J) (fun p => k p.1 + l p.2) (fun p => v p.1 * w p.2) := by
  unfold pack
  rw [Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  dsimp only
  rw [pow_add]
  ac_rfl

#print axioms lane_pack
#print axioms read
#print axioms select
#print axioms pack_mul

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
