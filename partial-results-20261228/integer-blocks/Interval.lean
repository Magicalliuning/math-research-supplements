import TailPack

/-!
A single positive interval with additional zeros.
An application of the unrestricted displacement construction.
Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

theorem interval_with_padding (n K m c : ℕ) (hm : 0<m) (hl : 2*m ≤ K+1)
    (hmass : K+1 ≤ n*m) (hw : K*(K+1)=2*(m*c)) :
    Grouped n m c (stretch 1 K + pad (n*m-K)) := by
  induction K using Nat.strong_induction_on generalizing n c with
  | h K ih =>
    by_cases h0 : K+1=2*m
    · have he : c=K := by
        apply Nat.eq_of_mul_eq_mul_left hm
        rw [h0] at hw
        nlinarith
      subst c
      have h2 : 2≤n := Nat.le_of_mul_le_mul_right (by omega) hm
      apply Grouped.longer h2 (by omega)
      have h := pairs hm 0
      have hi : stretch 0 (2*m) = stretch 1 K + pad (2*m-K) := by
        rw [show 2*m-K=1 by omega,add_comm]
        change stretch 0 (2*m) = stretch 0 1 + stretch (0+1) K
        rw [cat,show 1+K=2*m by omega]
      rw [hi,show 2*0+2*m-1=K by omega] at h
      exact h
    let r := K-2*m
    have he : K=2*m+r := by unfold r;omega
    by_cases hs : r<2*m
    · rw [he] at hmass hw ⊢
      exact midCase hm hs hmass hw
    obtain ⟨t,ht,hc⟩ := splitWeight hm he hw
    have hn : 2 ≤ n := Nat.le_of_mul_le_mul_right (by omega) hm
    have hmass' : r+1 ≤ (n-2)*m := by
      rw [Nat.sub_mul]
      omega
    have hshort := ih r (by omega) (n-2) t (by omega) hmass' ht
    have hp := pairs hm (r+1)
    have h := hshort.add hp
    have hpad : (n-2)*m-r=n*m-K := by rw [Nat.sub_mul];omega
    rw [add_right_comm (stretch 1 r),join 1 (r+1) r (2*m) K (by omega) (by omega),
      hpad, Nat.sub_add_cancel hn,show t+(2*(r+1)+2*m-1)=c by omega] at h
    exact h

theorem interval_fin (n K m c : ℕ) (hm : 0<m) (hl : 2*m ≤ K+1)
    (hmass : K+1 ≤ n*m) (hw : K*(K+1)=2*(m*c)) :
    ∃ f : Fin m → Multiset ℕ, (∀ i, (f i).card=n ∧ (f i).sum=c) ∧
      ∑ i, f i=stretch 1 K + Multiset.replicate (n*m-K) 0 := by
  rw [← pad_eq]
  exact (interval_with_padding n K m c hm hl hmass hw).asFin

end DenewadePair
