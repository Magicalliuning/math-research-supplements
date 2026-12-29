import Pivot
import Dual

noncomputable section
namespace V13.TenTable

abbrev N := Fin 10
abbrev Index := N × N × N
def make (r : N) (x : Index) : Finset N := {r,x.1,x.2.1,x.2.2}

theorem threeSorted (s : Finset N) (c : s.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ s = {i,j,k} := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := Finset.card_eq_three.mp c
  rcases ab.lt_or_gt with h|h
  · rcases bd.lt_or_gt with l|l
    · exact ⟨a,b,d,h,l,rfl⟩
    rcases ad.lt_or_gt with p|p
    · exact ⟨a,d,b,p,l,by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩
    · exact ⟨d,a,b,p,h,by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩
  · rcases ad.lt_or_gt with l|l
    · exact ⟨b,a,d,h,l,by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩
    rcases bd.lt_or_gt with p|p
    · exact ⟨b,d,a,p,l,by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩
    · exact ⟨d,b,a,p,h,by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto⟩

theorem allCases (r : N) (L : List Index)
    (all : ∀ i j k : N, i < j → j < k → i ≠ r → j ≠ r → k ≠ r → (i,j,k) ∈ L)
    (P : Finset N → Prop) (ok : ∀ x ∈ L, P (make r x)) :
    ∀ s, (s : Finset N).card=4 → r ∈ s → P s := by
  intro s c mem
  have sz : (s.erase r).card = 3 := by rw [Finset.card_erase_of_mem mem,c]
  obtain ⟨i,j,k,h,g,e⟩ := threeSorted _ sz
  have dis : r ∉ ({i,j,k}:Finset N) := e ▸ Finset.notMem_erase _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at dis
  have p := ok _ (all i j k h g (Ne.symm dis.1) (Ne.symm dis.2.1) (Ne.symm dis.2.2))
  change P (insert r {i,j,k}) at p
  rwa [← e,Finset.insert_erase mem] at p

set_option maxRecDepth 7000
set_option maxHeartbeats 1400000


abbrev Item := Index × List ℕ

def batch (r : N) (ts : List (Gram.Term 10)) (f : Finset N → Gram.Mat 10)
    (L : List Item) := L.all fun e => Gram.validMatrix
      (Gram.plus (f (make r e.1)) (Gram.combine ts e.2))

theorem batchSound (r : N) (ts : List (Gram.Term 10)) (f : Finset N → Gram.Mat 10)
    (L : List Item) (h : batch r ts f L = true) :
    ∀ e ∈ L, Gram.positiveGiven 0 ts (f (make r e.1)) := by
  rw [batch,List.all_eq_true] at h
  exact fun e he => Gram.checkPivot _ _ _ _ (h _ he)

theorem covers (r : N) (ts : List (Gram.Term 10)) (f : Finset N → Gram.Mat 10)
    (I : List Index) (L : List Item)
    (all : ∀ i j k : N, i < j → j < k → i ≠ r → j ≠ r → k ≠ r → (i,j,k) ∈ I)
    (matchesIx : L.map Prod.fst = I)
    (ok : ∀ e ∈ L, Gram.positiveGiven 0 ts (f (make r e.1))) :
    ∀ s : Finset N, s.card = 4 → r ∈ s → Gram.positiveGiven 0 ts (f s) := by
  refine allCases r I all _ ?_
  intro x hx
  rw [← matchesIx,List.mem_map] at hx
  obtain ⟨e,he,rfl⟩ := hx
  exact ok _ he

end V13.TenTable
