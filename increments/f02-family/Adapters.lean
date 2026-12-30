import Escape

namespace F02
variable {a : ℕ → ℕ}

lemma min_mem_of_pos (s : Set ℕ) (pos : 0 < sInf s) : sInf s ∈ s := by
  apply Nat.sInf_mem
  by_contra no
  rw [Set.not_nonempty_iff_eq_empty.mp no, Nat.sInf_empty] at pos
  omega

lemma from_tail {c : ℕ} (w : Walk c (fun i => a (i+2))) (e : a 1 = 2+c)
    (even : Even c) (diff : ∀ i, a (i+2) ≠ a 1)
    (recurs : Recurs (fun i => a (i+2))) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ N, ∃ n ≥ N, p ∣ a n := by
  obtain ⟨p,pr,inf⟩ := recurs
  refine ⟨p,pr,?_,fun N => by
    obtain ⟨i,hi,h⟩ := inf N
    exact ⟨i+2,by omega,h⟩⟩
  rintro rfl
  obtain ⟨i,_,di⟩ := inf 0
  have hp := w.prime i
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by have := diff i; omega))
  obtain ⟨d,hd⟩ := even
  have := hp.two_le
  change 2 ∣ a (i+2) at di
  change (a (i+2) - c) % 2 = 1 at odd
  omega

end F02
