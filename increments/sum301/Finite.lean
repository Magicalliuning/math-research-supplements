import Window
import Transfer

/-!
# A single-width finite certificate for A301743

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The greedy cut theorem in Window adapts Left to Solve PR 385781 by @bjquinn.
-/

namespace Sum301
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1

/-- Every stored integer is an ordinary prefix of a real term at an index
from 12 through N-1. Only the shift operation uses left padding. -/
def Certificate (a : ℕ → ℕ) (N n k : ℕ) (S B : Finset ℕ) : Prop :=
  k ≤ n ∧
  (∀ x ∈ S, x < 10^n ∧ ∃ i, 12 ≤ i ∧ i < N ∧
    (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) ∧
  (∀ x ∈ S, x ∉ B → ∀ d < 10, (x + 10^n*d)/10 ∈ S) ∧
  10^k * B.card < 9 * S.card + B.card

/-- One certificate covers all m with 10m+1 below the same cutoff.
Both the exposing term and the forced occurrence precede N. -/
theorem captured {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {N n k : ℕ} {S B : Finset ℕ} (h : Certificate a N n k S B)
    {m : ℕ} (hm : 0 < m) (hk : 10*m+1 < 10^k) :
    ∃ i < N, ∃ j < i, a j = m ∧
      ∃ u, (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ 1 :: u := by
  obtain ⟨hkn,hw,hmv,hs⟩ := h
  obtain ⟨x,hx,he⟩ := covers (b:=10) (by decide) S B
    (fun y hy => (hw y hy).1) hmv hkn hs (p:=1+10*m) (by omega)
  obtain ⟨i,hi,hiN,w,hpre⟩ := (hw x hx).2
  have hl : (Nat.digits 10 (x % 10^(n-k))).length ≤ n-k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have ht := Nat.digits_append_zeroes_append_digits (b:=10)
    (k:=n-k-(Nat.digits 10 (x % 10^(n-k))).length) (n:=x%10^(n-k))
    (m:=1+10*m) (by decide) (by omega)
  rw [Nat.add_sub_of_le hl, ←he, Nat.mod_add_div] at ht
  have hd : Nat.digits 10 (x / 10^(n-k)) = 1 :: Nat.digits 10 m := by
    rw [he]
    exact Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hd] at ht
  rw [←ht,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc] at hpre
  obtain ⟨j,hj,hjm⟩ := guarded_cut ha hv hi hm (d:=1) (by decide) hpre.symm
  exact ⟨i,hiN,j,hj,hjm,_,hpre.symm⟩

/-- Permutation gives simultaneous finite witnesses at every width, by
choosing a sufficiently large multiple of each nonzero prefix. -/
theorem full_certificate {a : ℕ → ℕ}
    (onto : ∀ m, 0 < m → ∃ i, a i = m) (k : ℕ) :
    ∃ N, Certificate a N k k (Finset.range (10^k)) ∅ := by
  let j := (Finset.range 12).sup a
  have hj : j < 10^j := Nat.lt_pow_self (by decide)
  have hits (x : ℕ) : ∃ i, 12 ≤ i ∧
      (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse := by
    by_cases hx : x = 0
    · exact ⟨12,le_rfl,by simp [hx]⟩
    have hp : 0 < x := by omega
    obtain ⟨i,hi⟩ := onto (10^j*x) (by positivity)
    have hlarge : 12 ≤ i := by
      by_contra! h
      have hle : a i ≤ j := Finset.le_sup (f:=a) (Finset.mem_range.mpr h)
      have := Nat.le_mul_of_pos_right (10^j) hp
      omega
    have hs := Nat.digits_append_zeroes_append_digits (b:=10) (k:=j) (n:=0) (by decide) hp
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hs
    refine ⟨i,hlarge,?_⟩
    rw [hi, ←hs,List.reverse_append]
    exact ⟨_,rfl⟩
  choose f hf using hits
  refine ⟨(Finset.range (10^k)).sup f + 1,le_rfl,?_,?_,?_⟩
  · intro x hx
    exact ⟨Finset.mem_range.mp hx,f x,(hf x).1,Nat.lt_succ_of_le (Finset.le_sup hx),(hf x).2⟩
  · intro x hx _ d hd
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
    have hle := Nat.mul_le_mul_left (10^k) (show d+1 ≤ 10 from hd)
    rw [Nat.mul_succ] at hle
    have := Finset.mem_range.mp hx
    omega
  · simp only [Finset.card_empty,Finset.card_range,Nat.mul_zero,Nat.add_zero]
    positivity

theorem permutation_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
    ∀ k, ∃ N n S B, Certificate a N n k S B := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  constructor
  · intro h k
    obtain ⟨N,hN⟩ := full_certificate h.2.2 k
    exact ⟨N,k,_,_,hN⟩
  · intro h
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    obtain ⟨N,n,S,B,hc⟩ := h (10*m+1)
    obtain ⟨i,_,j,_,he,_⟩ := captured ha hv hc hm (Nat.lt_pow_self (by decide))
    exact ⟨j,he⟩

end Sum301
