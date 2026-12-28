import StepMatching
import TaggedBounds

/-! Carrying unrestricted integer data of average at most one through an interval.
This is a sufficient condition for the original problem at the given number of blocks.
The definitions come from the OMA statement credited in TaggedBounds.
Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

variable {m n k t u : ℕ} {X Y : Bag}

theorem Transform.zeros (k m : ℕ) : Transform k m 0 (pad (k*m)) := by
  induction k with
  | zero => simpa [pad_zero] using Transform.start m
  | succ k ih =>
    have h := ih.add (Transform.one (fill 0 m))
    rw [Nat.add_zero,pad_add] at h
    rw [Nat.succ_mul]
    exact h

theorem positive_card (X : Bag) (hp : ∀ x ∈ X, 0<x) : X.card ≤ X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    have h1 := ih (fun x hx => hp x (by simp [hx]))
    have h2 := hp a (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

theorem Transform.unit (X : Bag) (hm : 0<m) (hs : X.sum=m) (hc : X.card=n*m) :
    Transform n m 1 X := by
  obtain ⟨Y,z,rfl,hp⟩ := splitZeros X
  have he : Y.sum=m := by simpa [pad_eq] using hs
  have hle := positive_card Y hp
  rw [he] at hle
  rw [Multiset.card_add,pad_eq,Multiset.card_replicate] at hc
  let W := Y+pad (m-Y.card)
  have hw : W.card=m := by simp [W,pad_eq,hle]
  have hw' : W.sum=m := by simp [W,pad_eq,he]
  have h := Transform.one (unitMatching hw hw')
  cases n with
  | zero =>
    simp only [zero_mul] at hc
    have h0 := Multiset.card_eq_zero.mp (show Y.card=0 by omega)
    rw [h0,Multiset.sum_zero] at he
    omega
  | succ k =>
    rw [Nat.succ_mul] at hc
    have H := h.add (Transform.zeros k m)
    unfold W at H
    rw [add_assoc,pad_add,show m-Y.card+k*m=z by omega,Nat.add_zero,add_comm 1 k] at H
    exact H

theorem Transform.small (hm : 0<m) (hc : X.card=n*m) (hs : X.sum=t*m)
    (ht : t ≤ 1) : Transform n m t X := by
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
  · obtain ⟨Y,z,rfl,hp⟩ := splitZeros X
    have he : Y.sum=0 := by simpa [pad_eq] using hs
    have hle := positive_card Y hp
    have hz := Multiset.card_eq_zero.mp (show Y.card=0 by omega)
    rw [hz,zero_add,pad_eq,Multiset.card_replicate] at hc
    rw [hz,zero_add,hc]
    exact Transform.zeros n m
  · exact Transform.unit _ hm (by simpa using hs) hc

theorem Transform.by_parts {s : Multiset Bag}
    (hs : ∀ a ∈ s, a.sum=m ∧ a.card=m) :
    Transform s.card m s.card s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using Transform.start m
  | cons a s ih =>
    have ha := hs a (by simp)
    have ht := Transform.one (unitMatching ha.2 ha.1)
    have hh := ih fun b hb => hs b (by simp [hb])
    rw [Multiset.sum_cons,Multiset.card_cons,add_comm a s.sum]
    exact hh.add ht

theorem bandSum (m j : ℕ) :
    (stretch j (2*m)).sum = (2*j+2*m-1)*m := by
  induction m with
  | zero => simp [nil]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,← cat,← cat j (2*m) 1,single,single,
      Multiset.sum_add,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton,ih]
    cases m with
    | zero => simp;nlinarith
    | succ m =>
      rw [show 2*j+(2*(m+1)+1+1)-1=2*j+2*m+3 by omega,
        show 2*j+2*(m+1)-1=2*j+2*m+1 by omega]
      ring

theorem useBand {j c : ℕ} (hn : 2 ≤ n) (hm : 0<m)
    (hc : X.card=n*m) (hs : X.sum=c*m) (hb : stretch j (2*m) ≤ X)
    (h : c ≤ 2*j+2*m) : Grouped n m c X := by
  obtain ⟨Y,he⟩ := exists_add_of_le hb
  rw [he,add_comm] at hs hc ⊢
  rw [Multiset.sum_add,bandSum] at hs
  rw [Multiset.card_add,stretch,seq_size] at hc
  let a := 2*j+2*m-1
  have ha : a ≤ c := Nat.le_of_mul_le_mul_right
    (show a*m ≤ c*m by unfold a;omega) hm
  let t := c-a
  have ht : t≤1 := by unfold t a;omega
  have hw : Y.sum=t*m := by unfold t a;rw [Nat.sub_mul];omega
  have hl : Y.card=(n-2)*m := by rw [Nat.sub_mul];omega
  have g := (Transform.small hm hl hw ht).finish hm j
  rw [show n-2+2=n by omega,show 2*j+2*m-1+t=c by change a+t=c;unfold t;omega] at g
  exact g

theorem stretch_count (j k v : ℕ) : Multiset.count v (stretch j k) =
    if j≤v ∧ v<j+k then 1 else 0 := by
  induction k with
  | zero => simp [nil]
  | succ k ih =>
    rw [← cat,single,Multiset.count_add,ih,Multiset.count_singleton]
    split_ifs <;> omega

end DenewadePair

open DenewadePair
namespace OMA.S_finance_monotone_count_vector_blocks

theorem realize {n m K c : ℕ} (y : ℕ → ℕ) (h : Grouped n m c (countMultiset K y)) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  obtain ⟨f,hf,he⟩ := h.asFin
  refine ⟨f,fun i => ⟨(hf i).1,?_,(hf i).2⟩,he⟩
  intro x hx
  apply Tagged.entryBound (y:=y)
  rw [← he]
  exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩

theorem top_band_solution (n K m c : ℕ) (hn : 2 ≤ n) (_hK : 1 ≤ K)
    (hm : 1 ≤ m) (_hkc : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (hmass : ∑ v ∈ Finset.range (K + 1), y v = n * m)
    (hweight : ∑ v ∈ Finset.range (K + 1), v * y v = c * m)
    (hpos : 0<y K) (hband : 2*m ≤ K+1) (h : c+2*m ≤ 2*K+2) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  let j := K+1-2*m
  refine realize y (useBand (j:=j) hn hm ?_ ?_ ?_ (by unfold j;omega))
  · rw [Tagged.inventory_card,hmass]
  · rw [Tagged.inventory_sum,hweight]
  · apply Multiset.le_iff_count.mpr
    intro v
    rw [stretch_count]
    split_ifs with hv
    · have hx : v ≤ K := by unfold j at hv;omega
      rw [Tagged.inventory_count y hx]
      have mono (b : ℕ) (h₁ : v ≤ b) (h₂ : b ≤ K) : y b ≤ y v := by
        induction b,h₁ using Nat.le_induction with
        | base => exact le_rfl
        | succ b _ ih => exact (hy b (by omega)).trans (ih (by omega))
      exact hpos.trans_le (mono K hx le_rfl)
    · omega

end OMA.S_finance_monotone_count_vector_blocks
