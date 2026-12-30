import PrefixStep

namespace HalfRuns
namespace Cross
theorem one_place {X t u d s p a b c i : ℕ}
    (ht : 3≤t) (hu : 2*t<u) (he : 0<d)
    (h : Law t X s a) (hf : Front X u d b p c)
    (h0 : t≤i+d) (h1 : i+d≤t+1) :
    (head a i+head c i)%2=one (t+1) (i+d) := by
  have h2 := hf.edge (by omega : 3≤i+d) (by omega)
  have h3 := hf.edge (by omega : 3≤i+t+d) (by omega)
  have h4 := h i (by omega)
  have h5 := h (i+d) (by omega)
  rw [head,if_neg (by omega),if_neg (by omega),show i+t+d=i+d+t by omega] at h3
  rw [one,if_neg (by omega)] at h4
  rw [head,if_neg (by omega),if_neg (by omega)] at h5
  omega

theorem far {X t u d s p a b c : ℕ}
    (ht : 3≤t) (hu : 2*t<u) (he : 0<d)
    (h : Law t X s a) (hf : Front X u d b p c) : t+2≤d := by
  by_contra! hl
  let j := t+1-d
  have hj : j+d=t+1 := by unfold j;omega
  have h1 := one_place ht hu he h hf (by omega : t≤j+d) (by omega)
  rw [one,if_pos hj] at h1
  have h2 : (j=1 ∨ j=2) ∧ (a+c)%2=1 := by
    unfold head at h1
    split_ifs at h1
    all_goals omega
  rcases h2.1 with hj'|hj'
  · have h3 := hf.edge (by omega : 3≤0+d) (by omega)
    have h4 := hf.edge (by omega : 3≤t+1+d) (by omega)
    rw [show d=t by omega,zero_add,head,if_pos rfl] at h3
    rw [show d=t by omega,head,if_neg (by omega),if_neg (by omega)] at h4
    have h5 := h 0 (by omega)
    have h6 := h (t+1) (by omega)
    rw [zero_add,head,if_pos rfl,one,if_neg (by omega)] at h5
    rw [head,if_neg (by omega),if_neg (by omega),one,if_pos rfl] at h6
    omega
  · have h3 := one_place ht hu he h hf (by omega : t≤1+d) (by omega)
    rw [one,if_neg (by omega)] at h3
    norm_num [head] at h3
    omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.one_place
#print axioms HalfRuns.Cross.far
