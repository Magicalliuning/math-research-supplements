import MaskSum

/-!
The index of a subset is its binary code plus 2^k times its cardinality.
A carry decreases the binary digit sum. Thus a product landing in a
legal slot must come from two disjoint supports. The proof also covers
overflow across the top of the k-bit block.
-/

open Finset
namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words
open Masks

variable {n : ℕ} {X Y S : Finset (Fin n)} {w : Fin n → ℕ} {l : List (Fin n)}

def rankTest (w : Fin n → ℕ) (B : ℕ) : ℕ → List (Fin n) → Bool
  | _, [] => true
  | p, a :: l => (w a == B+p) && rankTest w B (2*p) l

private def bit (a : Fin n) (S : Finset (Fin n)) : ℕ := if a ∈ S then 1 else 0
private def numeral (S : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => bit a S + 2*numeral S l
private def weight (S : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => bit a S + weight S l

private lemma bit_le (a : Fin n) (S : Finset (Fin n)) : bit a S ≤ 1 := by
  unfold bit
  split <;> decide

private lemma num_lt (S : Finset (Fin n)) (l : List (Fin n)) :
    numeral S l < 2 ^ l.length := by
  induction l with
  | nil => simp [numeral]
  | cons a l ih =>
    have := bit_le a S
    rw [List.length_cons, pow_succ, numeral]
    omega

private lemma carries (X Y S : Finset (Fin n)) (l : List (Fin n)) (c y : ℕ)
    (h : c + numeral X l + numeral Y l = numeral S l + 2 ^ l.length * y) :
    weight S l + y ≤ weight X l + weight Y l + c ∧
    (c = 0 → weight S l + y = weight X l + weight Y l + c →
      ∀ a ∈ l, bit a X + bit a Y = bit a S) := by
  induction l generalizing c with
  | nil =>
    simp only [List.length_nil, numeral, pow_zero, one_mul] at h
    simp [weight, show y = c by omega]
  | cons a l ih =>
    simp only [List.length_cons, numeral, pow_succ, Nat.mul_right_comm (2 ^ l.length) 2 y] at h
    have hs := bit_le a S
    let b := numeral S l + 2 ^ l.length * y - (numeral X l + numeral Y l)
    have hh : b + numeral X l + numeral Y l = numeral S l + 2 ^ l.length * y := by
      unfold b
      omega
    obtain ⟨h₁,h₂⟩ := ih b hh
    simp only [weight]
    refine ⟨by omega, ?_⟩
    intro hc he i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact h₂ (by omega) (by omega) i hi

private lemma represent (S : Finset (Fin n)) (l : List (Fin n)) (hn : l.Nodup)
    (B p : ℕ) (hr : rankTest w B p l = true) :
    (∑ a ∈ l.toFinset, if a ∈ S then w a else 0) =
      B * weight S l + p * numeral S l := by
  induction l generalizing p with
  | nil => simp [weight, numeral]
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [rankTest, Bool.and_eq_true, beq_iff_eq] at hr
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp ha), ih hn _ hr.2,
      hr.1, weight, numeral]
    by_cases h : a ∈ S
    · simp only [bit, if_pos h, mul_add, mul_one]
      ac_rfl
    · simp only [bit, if_neg h, zero_add]
      ac_rfl

private lemma repr_code (hn : l.Nodup) (hr : rankTest w (2^l.length) 1 l = true)
    (hs : S ⊆ l.toFinset) :
    code w S = 2 ^ l.length * weight S l + numeral S l := by
  have h := represent S l hn _ _ hr
  have he : l.toFinset.filter (fun a => a ∈ S) = S := by
    ext i
    rw [mem_filter]
    exact ⟨And.right, fun hi => ⟨hs hi,hi⟩⟩
  rw [← sum_filter, he, one_mul] at h
  exact h

theorem key_add (hn : l.Nodup) (hr : rankTest w (2^l.length) 1 l = true)
    (hx : X ⊆ l.toFinset) (hy : Y ⊆ l.toFinset) (hs : S ⊆ l.toFinset)
    (he : code w X + code w Y = code w S) :
    X ⊆ S ∧ Y = S \ X := by
  rw [repr_code hn hr hx, repr_code hn hr hy, repr_code hn hr hs] at he
  let B := 2 ^ l.length
  have hnum : numeral S l < B := num_lt S l
  have hB : B * (weight X l + weight Y l) ≤ B * weight S l := by
    rw [Nat.mul_add]
    unfold B at hnum ⊢
    by_contra! h
    have hh : weight S l < weight X l + weight Y l := by
      by_contra! ht
      have := Nat.mul_le_mul_left (2^l.length) ht
      rw [Nat.mul_add] at this
      omega
    have := Nat.mul_le_mul_left (2^l.length) (show weight S l + 1 ≤ _ from hh)
    rw [Nat.mul_add, mul_one, Nat.mul_add] at this
    omega
  have hle : weight X l + weight Y l ≤ weight S l :=
    Nat.le_of_mul_le_mul_left hB (Nat.two_pow_pos _)
  let y := weight S l - (weight X l + weight Y l)
  have hspl : weight S l = (weight X l + weight Y l) + y :=
    (Nat.add_sub_of_le hle).symm
  have heq : 0 + numeral X l + numeral Y l = numeral S l + 2 ^ l.length * y := by
    rw [hspl, Nat.mul_add, Nat.mul_add] at he
    omega
  obtain ⟨hc, hb⟩ := carries X Y S l 0 y heq
  have hall : ∀ a, bit a X + bit a Y = bit a S := by
    intro a
    by_cases ha : a ∈ l
    · exact hb rfl (by omega) a ha
    · have ht : a ∉ l.toFinset := mt List.mem_toFinset.mp ha
      have h₁ : a ∉ X := fun h => ht (hx h)
      have h₂ : a ∉ Y := fun h => ht (hy h)
      have h₃ : a ∉ S := fun h => ht (hs h)
      simp [bit, h₁, h₂, h₃]
  constructor
  · intro i hi
    have h := hall i
    by_contra hm
    simp only [bit, if_pos hi, if_neg hm] at h
    omega
  · ext i
    rw [mem_sdiff]
    have h := hall i
    by_cases hi : i ∈ X <;> by_cases hj : i ∈ Y <;> by_cases hk : i ∈ S <;>
      simp [bit, hi, hj, hk] at h ⊢

theorem keys_injective (hn : l.Nodup) (hr : rankTest w (2^l.length) 1 l = true) :
    Set.InjOn (code w) (↑l.toFinset.powerset : Set (Finset (Fin n))) := by
  intro X hx Y hy he
  have hs {A B : Finset (Fin n)} (ha : A ∈ l.toFinset.powerset)
      (hb : B ∈ l.toFinset.powerset) (heq : code w A = code w B) : A ⊆ B :=
    (key_add hn hr (mem_powerset.mp ha) (Finset.empty_subset _) (mem_powerset.mp hb)
      (by simpa [code] using heq)).1
  exact Finset.Subset.antisymm (hs hx hy he) (hs hy hx he.symm)

#print axioms key_add
#print axioms keys_injective

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
