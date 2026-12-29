import Fit
import ChenStep
import Length
/-!
A Lean proof of the prescribed-sums theorem and its consequence for Denewade 2.27.
Liuning Peng with OpenAI Codex. The single-set theorem is due to Chen,
Fu, Wang and Zhou, Taiwanese J. Math. (2005), Theorem 1.1. The scan
across layers follows @Alex-Bouchet, Left to Solve note 3261366.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice little Prescribed)

lemma sum_bins (P : Bins) : (P.map Multiset.sum).sum = P.sum.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons X P ih => simp [ih]

lemma sum_map_list {m : ℕ} (t : Fin m → ℕ) (F : ℕ → ℕ) :
    ((listBag t).map F).sum = ∑ i, F (t i) := by
  rw [← list_map,listBag,Multiset.sum_sum]
  simp

lemma enumerate {m : ℕ} (t : Fin m → ℕ) (P : Bins) (map : P.map Multiset.sum = listBag t) :
    ∃ f : Fin m → Bag, (∑ i, f i) = P.sum ∧ ∀ i, (f i).sum = t i := by
  induction m generalizing P with
  | zero =>
    have eq : P.card = 0 := by simpa [list_size] using congrArg Multiset.card map
    rw [Multiset.card_eq_zero.mp eq]
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have ex : t 0 ∈ P.map Multiset.sum := by rw [map]; exact list_mem.mpr ⟨0,rfl⟩
    obtain ⟨X,hx,e⟩ := Multiset.mem_map.mp ex
    obtain ⟨Q,eq⟩ := Multiset.exists_cons_of_mem hx
    rw [eq,Multiset.map_cons,e,← Multiset.singleton_add,listBag,Fin.sum_univ_succ] at map
    obtain ⟨f,hf,wf⟩ := ih (fun i => t i.succ) Q (add_left_cancel map)
    refine ⟨Fin.cons X f,?_,?_⟩
    · rw [eq,Multiset.sum_cons,Fin.sum_univ_succ]; simp [hf]
    · intro i
      exact Fin.cases (by simpa using e) (fun j => by simpa using wf j) i

lemma member_le {v : ℕ} {s : Bag} (h : v ∈ s) : v ≤ s.sum := by
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem h
  rw [e,Multiset.sum_cons]; omega

lemma reserve {l : ℕ} {A : Bag} (pos : 0 < A.sum)
    (lim : (A.map (little l)).sum ≤ 1) :
    ∃ w R, 0 < w ∧ A = w ::ₘ R ∧ ∀ i ∈ R, i=0 ∨ l ≤ i := by
  by_cases small : ∃ w ∈ A, 0 < w ∧ w < l
  · obtain ⟨w,hw,p,e⟩ := small
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    rw [eq,Multiset.map_cons,Multiset.sum_cons,show little l w = 1 from if_pos ⟨p,e⟩] at lim
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    have h := member_le (Multiset.mem_map.mpr ⟨v,hv,rfl⟩ :
        little l v ∈ R.map (little l))
    by_cases low : 0 < v ∧ v < l
    · rw [show little l v = 1 from if_pos low] at h
      omega
    · omega
  · have choose (s : Bag) (h : 0 < s.sum) : ∃ i ∈ s, 0 < i := by
      induction s using Multiset.induction_on with
      | empty => simp at h
      | cons i s ih =>
        by_cases z : i=0
        · rw [z,Multiset.sum_cons,zero_add] at h
          obtain ⟨v,hv,vp⟩ := ih h
          exact ⟨v,by simp [hv],vp⟩
        · exact ⟨i,by simp,by omega⟩
    obtain ⟨w,hw,p⟩ := choose A pos
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    by_contra! bad
    exact small ⟨v,by rw [eq];simp [hv],by omega,bad.2⟩

theorem chen_fu_wang_zhou : Prescribed := by
  intro l m pl t total lim
  have wt : (listBag t).sum = tri l := by
    simp only [listBag,Multiset.sum_sum,Multiset.sum_singleton,total]
  have pos : 0 < (listBag t).sum := by
    rw [wt]
    have := tri_twice l
    nlinarith
  obtain ⟨w,A,pw,e,large⟩ := reserve (l:=l) pos (by rw [sum_map_list]; exact lim)
  rw [e,Multiset.sum_cons] at wt
  obtain ⟨P,hp,le⟩ := fits l A large (by omega)
  obtain ⟨X,hx⟩ := exists_add_of_le le
  have wx : X.sum = w := by
    have eq : tri l = P.sum.sum + X.sum := by rw [tri,hx,Multiset.sum_add]
    rw [← sum_bins,hp] at eq
    omega
  obtain ⟨f,hf,ew⟩ := enumerate t (X ::ₘ P) (by rw [Multiset.map_cons,hp,wx,e])
  rw [Multiset.sum_cons,add_comm,hx.symm] at hf
  exact ⟨f,hf,ew⟩

end PrescribedSums

namespace PositiveBlocks
open OMA.S_finance_monotone_count_vector_blocks

theorem all_long_rows : LongRows :=
  long_rows_of_prescribed PrescribedSums.chen_fu_wang_zhou

theorem positive_all (c : ℕ) (hc : 0 < c) : All c :=
  (core_equiv.mp (long_iff_odd.mp all_long_rows)) c hc

theorem stock_solution {K c m n : ℕ} (hK : 1 ≤ K) (hk : K ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (h : ℕ) (room : c + (∑ i ∈ range K, y (i+1) * (h-(i+1))) < (n+1)*h) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have pack := (positive_all c (by omega)).small hk y down ⟨m,(weight_total K y).trans wt⟩
  exact pad_by_stock pack (by omega) mass wt h (by rwa [shortage_formula])
end PositiveBlocks
