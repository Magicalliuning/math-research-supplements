import OrderedEight
import End58x32
import End61x32

namespace DelacorteRadialBound.Eight

def selected (q : Layout) :=
  (q 19=58 ∧ q 31=2 ∧ q 63=61) ∨ (q 19=61 ∧ q 31=5 ∧ q 63=58)

theorem choices32 (q : Layout) (h : tight q) (ex : 550468 < objective q) :
    (q 19=58 → q 31=2 ∨ q 31=61) ∧ (q 19=61 → q 31=5 ∨ q 31=58) := by
  obtain ⟨⟨a,b,c,d,e,g,f,u,v,w,_⟩,m,n,o,p,r⟩ := h
  have ne : ¬ siteScore (physical q) ≤ 137617 := fun t => ex.not_ge (cap q t)
  constructor
  · intro x
    by_contra! miss
    have y := avoidTwo miss.1 miss.2
    rw [← indexed] at y
    exact ne ((Pack.End58x32.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w) (placed m) (placed n)
      (placed x) (placed o) (placed p) (placed r) y).trans (by decide))
  intro x
  by_contra! miss
  have y := avoidTwo miss.1 miss.2
  rw [← indexed] at y
  exact ne ((Pack.End61x32.cap (physical q) (placed a) (placed b) (placed c) (placed d)
    (placed e) (placed f) (placed g) (placed u) (placed v) (placed w) (placed m) (placed n)
    (placed x) (placed o) (placed p) (placed r) y).trans (by decide))

theorem from_swap (q : Layout) (h : arranged q) (ex : 550468 < objective q) : selected q := by
  have s := choices32 q h.1 ex
  have z := choices32 _ (same_seats q h.1 31 63 (.inr ⟨rfl,rfl⟩))
    (by rw [apply_profile pair32]; exact ex)
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,
    show Equiv.swap (31:Fin 64) 63 19 = 19 from by decide] at z
  have lt := h.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,(a|a)⟩ := h.1.1
  · exact .inl ⟨a,by have e1 := s.1 a; have e2 := z.1 a; omega⟩
  exact .inr ⟨a,by have e1 := s.2 a; have e2 := z.2 a; omega⟩

theorem aligned_exact :
    (∀ q, inherited q → objective q ≤ 550468) ↔
    (∀ q, arranged q → selected q → objective q ≤ 550468) := by
  rw [ordered_exact]
  exact ⟨fun h q a _ => h q a,fun h q a =>
    le_of_not_gt fun ex => ex.not_ge (h q a (from_swap q a ex))⟩

end DelacorteRadialBound.Eight
#print axioms DelacorteRadialBound.Eight.choices32
#print axioms DelacorteRadialBound.Eight.from_swap
#print axioms DelacorteRadialBound.Eight.aligned_exact
