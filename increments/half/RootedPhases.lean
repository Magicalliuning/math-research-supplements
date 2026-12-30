import PhaseCycle

/-! Fix one of the three labels at an old vertex, using the free cyclic
action on colorings. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def fixLabel (a : Fin n) (c : Fin n → Fin 3) (w : ℤ) := if c a=0 then w else 0

lemma rotation_indicator (x : Fin 3) (w : ℤ) :
    (if x=0 then w else 0)+(if turn x=0 then w else 0)+
      (if turn (turn x)=0 then w else 0) = w := by
  have h : ∀ z : Fin 3, (if z=0 then (1:ℤ) else 0)+(if turn z=0 then 1 else 0)+
      (if turn (turn z)=0 then 1 else 0) = 1 := by decide +kernel
  have ht := congrArg (fun a => a*w) (h x)
  simpa only [add_mul,ite_mul,zero_mul,one_mul] using ht

theorem rooted_score (G : SimpleGraph (Fin n)) (a : Fin n) :
    score G = ∑ c, fixLabel a c (weight G c) := by
  let f := fun c => fixLabel a c (weight G c)
  have he : total G=∑ c, (f c+f (cycle n c)+f (cycle n (cycle n c))) := by
    unfold total
    apply sum_congr rfl
    intro c _
    simp only [f,rotate_weight]
    exact (rotation_indicator (c a) (weight G c)).symm
  have h2 := Equiv.sum_comp ((cycle n).trans (cycle n)) f
  change (∑ c, f (cycle n (cycle n c))) = ∑ c,f c at h2
  rw [three_score a,sum_add_distrib,sum_add_distrib,Equiv.sum_comp (cycle n) f,h2] at he
  change score G = ∑ c,f c
  linarith

lemma one_mod : ∀ x : V, one x ≡ (if x=0 then 0 else -1) [ZMOD 3] := by decide +kernel

#print axioms rooted_score
#print axioms one_mod
end OMA.S_half_connected_spanning_subgraphs.Phase
