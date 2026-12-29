import GapEnergy

/-!
A two-unit exchange at a missing value cannot exchange nonempty remainders.
Liuning Peng with OpenAI Codex.
-/

namespace Hole
open Finset
variable {m n r l : ℕ} {s : Bag} {B : Fin m → Bag}

structure Interval (s : Bag) (n r : ℕ) : Prop where
  dup : s.Nodup
  pos : 1 ≤ r
  bounds : ∀ v ∈ s, 1 ≤ v ∧ v ≤ n
  filled : ∀ v, 1 ≤ v → v ≤ n → v ≠ r → v ∈ s

def Cut (B : Fin m → Bag) (l : ℕ) := ∀ i, (B i).sum ≤ l ∨ l+2 ≤ (B i).sum

lemma barrier (a : Interval s n r) (h : Optimal s B) (cut : Cut B l)
    {i j : Fin m} (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum)
    {x y : ℕ} (hx : x=0 ∨ x ∈ B i) (hy : y ∈ B j) (lt : x < y) :
    x < r ∧ r < y := by
  induction y generalizing j with
  | zero => omega
  | succ y ih =>
    have b := a.bounds _ (h.mem hy)
    by_cases xy : x = y
    · subst y
      have := h.bound hx hy (Nat.lt_succ_self _)
      omega
    by_cases yr : y = r
    · omega
    obtain ⟨k,hk⟩ := h.locate (a.filled y (by omega) (by omega) yr)
    have above := (cut k).resolve_left (by
      have := h.bound (Or.inr hk) hy (Nat.lt_succ_self _)
      omega)
    have := ih above hk (by omega)
    omega

lemma cross (a : Interval s n r) (h : Optimal s B) (cut : Cut B l)
    {i j : Fin m} (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum)
    (low : r-1=0 ∨ r-1 ∈ B i) (high : r+1 ∈ B j) :
    l = r-1 := by
  have pos := a.pos
  have bd := h.bound low high (by omega)
  have ij : i ≠ j := by rintro rfl; omega
  obtain ⟨L,e⟩ := remove low
  obtain ⟨R,f⟩ := remove (Or.inr high)
  have same : L.sum = R.sum := by
    rw [e,Multiset.sum_add,token_sum] at lo bd
    rw [f,Multiset.sum_add,token_sum] at hi bd
    omega
  have exchange := (h.change (i:=i) (j:=j) (L:=token (r+1)+L) (R:=token (r-1)+R)
    ij (by rw [e,f]; ac_rfl)).2
  obtain ⟨C,hC,ci,cj,others⟩ := exchange (by
    simp only [e,f,Multiset.sum_add,token_sum,same]; rw [add_comm])
  have ei : (C i).sum = (B j).sum := by rw [ci,f,Multiset.sum_add,Multiset.sum_add,same]
  have ej : (C j).sum = (B i).sum := by rw [cj,e,Multiset.sum_add,Multiset.sum_add,same]
  have cutC : Cut C l := by
    intro k
    by_cases ki : k=i
    · rw [ki,ei]; exact cut j
    by_cases kj : k=j
    · rw [kj,ej]; exact cut i
    rw [others k ki kj]; exact cut k
  have hiC : l+2 ≤ (C i).sum := by omega
  have loC : (C j).sum ≤ l := by omega
  by_cases zero : L.sum = 0
  · rw [e,Multiset.sum_add,token_sum] at lo bd
    omega
  have find (T : Bag) (ne : T.sum ≠ 0) : ∃ v, v ∈ T := by
    induction T using Multiset.induction_on with
    | empty => simp at ne
    | cons v T _ => exact ⟨v,by simp⟩
  obtain ⟨u,hu⟩ := find L zero
  obtain ⟨v,hv⟩ := find R (by omega)
  have ui : u ∈ B i := e.symm ▸ Multiset.mem_add.mpr (.inr hu)
  have vj : v ∈ B j := f.symm ▸ Multiset.mem_add.mpr (.inr hv)
  have ui' : u ∈ C i := ci.symm ▸ Multiset.mem_add.mpr (.inr hu)
  have vj' : v ∈ C j := cj.symm ▸ Multiset.mem_add.mpr (.inr hv)
  have pu := (a.bounds u (h.mem ui)).1
  have pv := (a.bounds v (h.mem vj)).1
  have ru := (barrier a hC cutC loC hiC (x:=0) (.inl rfl) ui' pu).2
  have rv := (barrier a h cut lo hi (x:=0) (.inl rfl) vj pv).2
  rcases lt_trichotomy u v with lt|eq|gt
  · have := barrier a h cut lo hi (.inr ui) vj lt
    omega
  · subst v
    exact (ij (h.unique a.dup ui vj)).elim
  · have := barrier a hC cutC loC hiC (.inr vj') ui' gt
    omega

end Hole
