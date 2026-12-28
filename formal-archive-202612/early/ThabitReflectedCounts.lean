import ThabitReflectedSieve

/-! Every finite divisor signature has the same frequency in the two full periods. -/
namespace ThabitReflectedCounts
open Finset
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

def original (D n : ℕ) : ℕ × ℕ × ℕ :=
  (D.gcd (thabitNumber (n-1)),D.gcd (thabitNumber n),D.gcd (third n))

def reflected (D m : ℕ) : ℕ × ℕ × ℕ :=
  (D.gcd (2^(m+1)-3),D.gcd (2^m-3),D.gcd (2^(2*m+1)-9))

/-- This is equality of the full distribution, including the coprime signature (1,1,1). -/
theorem distribution {D L : ℕ} (bound : 3 ≤ L) (per : 2^L ≡ 1 [MOD D]) (v : ℕ × ℕ × ℕ) :
    ((Icc 2 (L+1)).filter (fun n => original D n=v)).card =
      ((Icc (L-1) (2*L-2)).filter (fun m => reflected D m=v)).card := by
  have double : 2^(2*L) ≡ 1 [MOD D] := by rw [Nat.mul_comm 2 L,pow_mul]; simpa only [one_pow] using per.pow 2
  have eq {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (sum : n+m=2*L) : original D n=reflected D m := by
    have combined : 2^(n+m) ≡ 1 [MOD D] := sum ▸ double
    obtain ⟨a,b,c⟩ := ThabitReflectedSieve.triple hn hm combined
    simp only [original,reflected,a,b,c]
  apply card_bij (fun n _ => 2*L-n)
  · intro n h; obtain ⟨⟨lo,hi⟩,hv⟩ := (by simpa only [mem_filter,mem_Icc] using h : (2≤n ∧ n≤L+1) ∧ original D n=v)
    simp only [mem_filter,mem_Icc]; exact ⟨⟨by omega,by omega⟩,(eq (by omega) (by omega) (by omega)).symm.trans hv⟩
  · intro a ha b hb same; simp only [mem_filter,mem_Icc] at ha hb; omega
  · intro m h; simp only [mem_filter,mem_Icc] at h
    refine ⟨2*L-m,?_,by omega⟩
    simp only [mem_filter,mem_Icc]; exact ⟨⟨by omega,by omega⟩,(eq (by omega) (by omega) (by omega)).trans h.2⟩

#print axioms distribution
end ThabitReflectedCounts
