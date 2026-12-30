import Dual

noncomputable section
namespace V13.Table

abbrev N := Fin 9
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

def triples0 : List Index :=
  [(1, 2, 3),(1, 2, 4),(1, 2, 5),(1, 2, 6),(1, 2, 7),(1, 2, 8),(1, 3, 4),(1, 3, 5),(1, 3, 6),(1, 3, 7),(1, 3, 8),(1, 4, 5),(1, 4, 6),(1, 4, 7),(1, 4, 8),(1, 5, 6),(1, 5, 7),(1, 5, 8),(1, 6, 7),(1, 6, 8),(1, 7, 8),(2, 3, 4),(2, 3, 5),(2, 3, 6),(2, 3, 7),(2, 3, 8),(2, 4, 5),(2, 4, 6),(2, 4, 7),(2, 4, 8),(2, 5, 6),(2, 5, 7),(2, 5, 8),(2, 6, 7),(2, 6, 8),(2, 7, 8),(3, 4, 5),(3, 4, 6),(3, 4, 7),(3, 4, 8),(3, 5, 6),(3, 5, 7),(3, 5, 8),(3, 6, 7),(3, 6, 8),(3, 7, 8),(4, 5, 6),(4, 5, 7),(4, 5, 8),(4, 6, 7),(4, 6, 8),(4, 7, 8),(5, 6, 7),(5, 6, 8),(5, 7, 8),(6, 7, 8)]

theorem all0 : ∀ i j k : N, i < j → j < k → i ≠ 0 → j ≠ 0 → k ≠ 0 →
    (i,j,k) ∈ triples0 := by decide +kernel

theorem cover0 (P : Finset N → Prop)
    (h0 : P {0,1,2,3})
    (h1 : P {0,1,2,4})
    (h2 : P {0,1,2,5})
    (h3 : P {0,1,2,6})
    (h4 : P {0,1,2,7})
    (h5 : P {0,1,2,8})
    (h6 : P {0,1,3,4})
    (h7 : P {0,1,3,5})
    (h8 : P {0,1,3,6})
    (h9 : P {0,1,3,7})
    (h10 : P {0,1,3,8})
    (h11 : P {0,1,4,5})
    (h12 : P {0,1,4,6})
    (h13 : P {0,1,4,7})
    (h14 : P {0,1,4,8})
    (h15 : P {0,1,5,6})
    (h16 : P {0,1,5,7})
    (h17 : P {0,1,5,8})
    (h18 : P {0,1,6,7})
    (h19 : P {0,1,6,8})
    (h20 : P {0,1,7,8})
    (h21 : P {0,2,3,4})
    (h22 : P {0,2,3,5})
    (h23 : P {0,2,3,6})
    (h24 : P {0,2,3,7})
    (h25 : P {0,2,3,8})
    (h26 : P {0,2,4,5})
    (h27 : P {0,2,4,6})
    (h28 : P {0,2,4,7})
    (h29 : P {0,2,4,8})
    (h30 : P {0,2,5,6})
    (h31 : P {0,2,5,7})
    (h32 : P {0,2,5,8})
    (h33 : P {0,2,6,7})
    (h34 : P {0,2,6,8})
    (h35 : P {0,2,7,8})
    (h36 : P {0,3,4,5})
    (h37 : P {0,3,4,6})
    (h38 : P {0,3,4,7})
    (h39 : P {0,3,4,8})
    (h40 : P {0,3,5,6})
    (h41 : P {0,3,5,7})
    (h42 : P {0,3,5,8})
    (h43 : P {0,3,6,7})
    (h44 : P {0,3,6,8})
    (h45 : P {0,3,7,8})
    (h46 : P {0,4,5,6})
    (h47 : P {0,4,5,7})
    (h48 : P {0,4,5,8})
    (h49 : P {0,4,6,7})
    (h50 : P {0,4,6,8})
    (h51 : P {0,4,7,8})
    (h52 : P {0,5,6,7})
    (h53 : P {0,5,6,8})
    (h54 : P {0,5,7,8})
    (h55 : P {0,6,7,8})
    : ∀ s : Finset N, s.card = 4 → 0 ∈ s → P s := by
  apply allCases 0 triples0 all0 P
  simp only [triples0,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55⟩

def triples1 : List Index :=
  [(0, 2, 3),(0, 2, 4),(0, 2, 5),(0, 2, 6),(0, 2, 7),(0, 2, 8),(0, 3, 4),(0, 3, 5),(0, 3, 6),(0, 3, 7),(0, 3, 8),(0, 4, 5),(0, 4, 6),(0, 4, 7),(0, 4, 8),(0, 5, 6),(0, 5, 7),(0, 5, 8),(0, 6, 7),(0, 6, 8),(0, 7, 8),(2, 3, 4),(2, 3, 5),(2, 3, 6),(2, 3, 7),(2, 3, 8),(2, 4, 5),(2, 4, 6),(2, 4, 7),(2, 4, 8),(2, 5, 6),(2, 5, 7),(2, 5, 8),(2, 6, 7),(2, 6, 8),(2, 7, 8),(3, 4, 5),(3, 4, 6),(3, 4, 7),(3, 4, 8),(3, 5, 6),(3, 5, 7),(3, 5, 8),(3, 6, 7),(3, 6, 8),(3, 7, 8),(4, 5, 6),(4, 5, 7),(4, 5, 8),(4, 6, 7),(4, 6, 8),(4, 7, 8),(5, 6, 7),(5, 6, 8),(5, 7, 8),(6, 7, 8)]

theorem all1 : ∀ i j k : N, i < j → j < k → i ≠ 1 → j ≠ 1 → k ≠ 1 →
    (i,j,k) ∈ triples1 := by decide +kernel

theorem cover1 (P : Finset N → Prop)
    (h0 : P {1,0,2,3})
    (h1 : P {1,0,2,4})
    (h2 : P {1,0,2,5})
    (h3 : P {1,0,2,6})
    (h4 : P {1,0,2,7})
    (h5 : P {1,0,2,8})
    (h6 : P {1,0,3,4})
    (h7 : P {1,0,3,5})
    (h8 : P {1,0,3,6})
    (h9 : P {1,0,3,7})
    (h10 : P {1,0,3,8})
    (h11 : P {1,0,4,5})
    (h12 : P {1,0,4,6})
    (h13 : P {1,0,4,7})
    (h14 : P {1,0,4,8})
    (h15 : P {1,0,5,6})
    (h16 : P {1,0,5,7})
    (h17 : P {1,0,5,8})
    (h18 : P {1,0,6,7})
    (h19 : P {1,0,6,8})
    (h20 : P {1,0,7,8})
    (h21 : P {1,2,3,4})
    (h22 : P {1,2,3,5})
    (h23 : P {1,2,3,6})
    (h24 : P {1,2,3,7})
    (h25 : P {1,2,3,8})
    (h26 : P {1,2,4,5})
    (h27 : P {1,2,4,6})
    (h28 : P {1,2,4,7})
    (h29 : P {1,2,4,8})
    (h30 : P {1,2,5,6})
    (h31 : P {1,2,5,7})
    (h32 : P {1,2,5,8})
    (h33 : P {1,2,6,7})
    (h34 : P {1,2,6,8})
    (h35 : P {1,2,7,8})
    (h36 : P {1,3,4,5})
    (h37 : P {1,3,4,6})
    (h38 : P {1,3,4,7})
    (h39 : P {1,3,4,8})
    (h40 : P {1,3,5,6})
    (h41 : P {1,3,5,7})
    (h42 : P {1,3,5,8})
    (h43 : P {1,3,6,7})
    (h44 : P {1,3,6,8})
    (h45 : P {1,3,7,8})
    (h46 : P {1,4,5,6})
    (h47 : P {1,4,5,7})
    (h48 : P {1,4,5,8})
    (h49 : P {1,4,6,7})
    (h50 : P {1,4,6,8})
    (h51 : P {1,4,7,8})
    (h52 : P {1,5,6,7})
    (h53 : P {1,5,6,8})
    (h54 : P {1,5,7,8})
    (h55 : P {1,6,7,8})
    : ∀ s : Finset N, s.card = 4 → 1 ∈ s → P s := by
  apply allCases 1 triples1 all1 P
  simp only [triples1,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55⟩

def triples2 : List Index :=
  [(0, 1, 3),(0, 1, 4),(0, 1, 5),(0, 1, 6),(0, 1, 7),(0, 1, 8),(0, 3, 4),(0, 3, 5),(0, 3, 6),(0, 3, 7),(0, 3, 8),(0, 4, 5),(0, 4, 6),(0, 4, 7),(0, 4, 8),(0, 5, 6),(0, 5, 7),(0, 5, 8),(0, 6, 7),(0, 6, 8),(0, 7, 8),(1, 3, 4),(1, 3, 5),(1, 3, 6),(1, 3, 7),(1, 3, 8),(1, 4, 5),(1, 4, 6),(1, 4, 7),(1, 4, 8),(1, 5, 6),(1, 5, 7),(1, 5, 8),(1, 6, 7),(1, 6, 8),(1, 7, 8),(3, 4, 5),(3, 4, 6),(3, 4, 7),(3, 4, 8),(3, 5, 6),(3, 5, 7),(3, 5, 8),(3, 6, 7),(3, 6, 8),(3, 7, 8),(4, 5, 6),(4, 5, 7),(4, 5, 8),(4, 6, 7),(4, 6, 8),(4, 7, 8),(5, 6, 7),(5, 6, 8),(5, 7, 8),(6, 7, 8)]

theorem all2 : ∀ i j k : N, i < j → j < k → i ≠ 2 → j ≠ 2 → k ≠ 2 →
    (i,j,k) ∈ triples2 := by decide +kernel

theorem cover2 (P : Finset N → Prop)
    (h0 : P {2,0,1,3})
    (h1 : P {2,0,1,4})
    (h2 : P {2,0,1,5})
    (h3 : P {2,0,1,6})
    (h4 : P {2,0,1,7})
    (h5 : P {2,0,1,8})
    (h6 : P {2,0,3,4})
    (h7 : P {2,0,3,5})
    (h8 : P {2,0,3,6})
    (h9 : P {2,0,3,7})
    (h10 : P {2,0,3,8})
    (h11 : P {2,0,4,5})
    (h12 : P {2,0,4,6})
    (h13 : P {2,0,4,7})
    (h14 : P {2,0,4,8})
    (h15 : P {2,0,5,6})
    (h16 : P {2,0,5,7})
    (h17 : P {2,0,5,8})
    (h18 : P {2,0,6,7})
    (h19 : P {2,0,6,8})
    (h20 : P {2,0,7,8})
    (h21 : P {2,1,3,4})
    (h22 : P {2,1,3,5})
    (h23 : P {2,1,3,6})
    (h24 : P {2,1,3,7})
    (h25 : P {2,1,3,8})
    (h26 : P {2,1,4,5})
    (h27 : P {2,1,4,6})
    (h28 : P {2,1,4,7})
    (h29 : P {2,1,4,8})
    (h30 : P {2,1,5,6})
    (h31 : P {2,1,5,7})
    (h32 : P {2,1,5,8})
    (h33 : P {2,1,6,7})
    (h34 : P {2,1,6,8})
    (h35 : P {2,1,7,8})
    (h36 : P {2,3,4,5})
    (h37 : P {2,3,4,6})
    (h38 : P {2,3,4,7})
    (h39 : P {2,3,4,8})
    (h40 : P {2,3,5,6})
    (h41 : P {2,3,5,7})
    (h42 : P {2,3,5,8})
    (h43 : P {2,3,6,7})
    (h44 : P {2,3,6,8})
    (h45 : P {2,3,7,8})
    (h46 : P {2,4,5,6})
    (h47 : P {2,4,5,7})
    (h48 : P {2,4,5,8})
    (h49 : P {2,4,6,7})
    (h50 : P {2,4,6,8})
    (h51 : P {2,4,7,8})
    (h52 : P {2,5,6,7})
    (h53 : P {2,5,6,8})
    (h54 : P {2,5,7,8})
    (h55 : P {2,6,7,8})
    : ∀ s : Finset N, s.card = 4 → 2 ∈ s → P s := by
  apply allCases 2 triples2 all2 P
  simp only [triples2,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55⟩

end V13.Table
