import GapCross

/-!
No gap in a variance-minimizing partition of a one-hole interval
when the mean load is at least the largest label.
Liuning Peng, with OpenAI Codex.
-/
namespace Hole
open Finset
variable {m n r l : ℕ} {s : Bag} {B : Fin m → Bag}

lemma entry (T : Bag) (p : 0 < T.sum) : ∃ v ∈ T, T.sum ≥ v := by
  induction T using Multiset.induction_on with
  | empty => simp at p
  | cons v T _ => exact ⟨v,by simp,by rw [Multiset.sum_cons]; omega⟩

lemma force (a : Interval s n r) (h : Optimal s B) (cut : Cut B l)
    {i j : Fin m} (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum) :
    l = r-1 ∧ r < n := by
  obtain ⟨v,hv,_⟩ := entry (B j) (by omega)
  have e := a.bounds _ (h.mem hv)
  have rv := (barrier a h cut lo hi (x:=0) (.inl rfl) hv e.1).2
  obtain ⟨q,hq⟩ := h.locate (a.filled (r+1) (by omega) (by omega) (by omega))
  have high : l+2 ≤ (B q).sum := by
    rcases cut q with small|large
    · rcases lt_or_eq_of_le (show r+1 ≤ v by omega) with lt|eq
      · have := barrier a h cut small hi (.inr hq) hv lt
        omega
      · subst v
        have := h.unique a.dup hq hv
        subst q; omega
    · exact large
  refine ⟨?_,by omega⟩
  by_cases rz : r-1 = 0
  · exact cross a h cut lo high (.inl rz) hq
  obtain ⟨p,hp⟩ := h.locate (a.filled (r-1) (by omega) (by omega) (by omega))
  have low : (B p).sum ≤ l := by
    rcases cut p with small|large
    · exact small
    · have := barrier a h cut lo large (x:=0) (.inl rfl) hp (by omega)
      omega
  exact cross a h cut low high (.inr hp) hq

lemma no_cut (a : Interval s n r) (h : Optimal s B)
    (mean : n*m ≤ s.sum)
    (cut : Cut B l) {i j : Fin m} (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum) :
    False := by
  obtain ⟨eq,rn⟩ := force a h cut lo hi
  have all (k : Fin m) : (B k).sum ≤ n := by
    rcases cut k with low|high
    · omega
    obtain ⟨v,hv,_⟩ := entry (B k) (by omega)
    have e := a.bounds _ (h.mem hv)
    have bd := h.bound (i:=i) (x:=0) (.inl rfl) hv e.1
    obtain ⟨R,er⟩ := Multiset.exists_cons_of_mem hv
    rw [er,Multiset.sum_cons] at bd ⊢
    by_cases pos : 0 < R.sum
    · obtain ⟨w,hw,bw⟩ := entry R pos
      have wk : w ∈ B k := by rw [er]; simp [hw]
      have := barrier a h cut lo high (x:=0) (.inl rfl) wk (a.bounds _ (h.mem wk)).1
      omega
    · omega
  have low : s.sum < n*m := by
    rw [← h.cover,Multiset.sum_sum]
    calc
      _ < ∑ _k : Fin m, n := sum_lt_sum (fun k _ => all k) ⟨i,mem_univ _,by omega⟩
      _ = _ := by simp [mul_comm]
  omega

theorem gapless (a : Interval s n r) (h : Optimal s B) (mean : n*m ≤ s.sum) :
    ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  intro i j lt
  by_contra! missing
  have cut : Cut B (B i).sum := by
    intro k
    have := missing k
    omega
  exact no_cut a h mean cut (i:=i) le_rfl (j:=j) (by have := missing j; omega)

theorem packets (a : Interval s n r) (hm : 1 ≤ m) (mean : n*m ≤ s.sum) :
    ∃ B : Fin m → Bag, (∑ i, B i) = s ∧
      ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  obtain ⟨B,h⟩ := minimizing hm s
  exact ⟨B,h.cover,gapless a h mean⟩
end Hole
