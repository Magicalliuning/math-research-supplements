import Layers
import Gap
/-!
Extracting a prescribed weight with at most one missing label.
Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

theorem row_mem {n i : ℕ} : i ∈ row n ↔ 1 ≤ i ∧ i ≤ n := by
  rw [row,Multiset.mem_sum]
  constructor
  · rintro ⟨v,hv,eq⟩
    have := mem_range.mp hv
    have := Multiset.mem_singleton.mp eq
    omega
  · rintro ⟨h1,h2⟩
    exact ⟨i-1,mem_range.mpr (by omega),Multiset.mem_singleton.mpr (by omega)⟩

theorem row_clean (n : ℕ) : (row n).Nodup := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have e : row (n+1) = (n+1) ::ₘ row n := by
      rw [row,sum_range_succ,add_comm,Multiset.singleton_add]; rfl
    rw [e,Multiset.nodup_cons]
    exact ⟨by rw [row_mem]; omega,ih⟩

theorem row_le {n m : ℕ} (h : n ≤ m) : row n ≤ row m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Multiset.zero_le _)

lemma carve {q t M : ℕ} (pq : 0 < q) (lb : 2*q ≤ t) (fit : q*t ≤ tri M) :
    ∃ (s a : Bag) (n r : ℕ), s + a = row M ∧ s.sum = q*t ∧
      Hole.Interval s n r ∧ n ≤ t := by
  have ex : ∃ n, q*t ≤ tri n := ⟨M,fit⟩
  let n := Nat.find ex
  have hn : q*t ≤ tri n := Nat.find_spec ex
  have le : n ≤ M := Nat.find_min' ex fit
  have pos : 0 < n := by
    by_contra! neg
    rw [Nat.eq_zero_of_le_zero neg] at hn
    have tz : tri 0 = 0 := by simp [tri,row]
    have := Nat.mul_pos pq (by omega : 0 < t)
    omega
  have prev : tri (n-1) < q*t := lt_of_not_ge (Nat.find_min ex (show n-1 < n by omega))
  have upper : n ≤ t := by
    by_contra! bad
    have lt := tri_le (show t ≤ n-1 by omega)
    have e := tri_twice t
    nlinarith
  let r := tri n - q*t
  have small : r < n := by
    have e := tri_step (n-1)
    rw [Nat.sub_add_cancel pos] at e
    unfold r; omega
  obtain ⟨rest,er⟩ := exists_add_of_le (row_le le)
  by_cases z : r = 0
  · refine ⟨row n, rest,n,n+1,er.symm,?_,⟨row_clean n,by omega,
      fun _ h => row_mem.mp h,fun _ a b _ => row_mem.mpr ⟨a,b⟩⟩,upper⟩
    change tri n = q*t; unfold r at z; omega
  obtain ⟨s,es⟩ := Multiset.exists_cons_of_mem (row_mem.mpr
    (show 1 ≤ r ∧ r ≤ n by omega))
  have nd := row_clean n
  rw [es,Multiset.nodup_cons] at nd
  refine ⟨s,({r} : Bag)+rest,n,r,?_,?_,⟨nd.2,by omega,?_,?_⟩,upper⟩
  · rw [er,es,← Multiset.singleton_add]; ac_rfl
  · have e : tri n = r+s.sum := by rw [tri,es,Multiset.sum_cons]
    unfold r at e
    omega
  · intro v hv
    apply row_mem.mp
    rw [es]; simp [hv]
  · intro v a b ne
    have h := row_mem.mpr ⟨a,b⟩
    rw [es,Multiset.mem_cons] at h
    exact h.resolve_left ne

end PositiveBlocks
