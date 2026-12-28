import BorderGap

namespace HalfRuns
namespace Cross

/-- A signed translation on the initial block. Its two endpoint
corrections retain the three lowest digits of both laws. -/
def Front (X u d b p c : ℕ) : Prop :=
  ∀ i, 2≤i+d → i+d≤u →
  (bit X i+bit X (i+d)+p)%2=(head c i+head b (i+d))%2

theorem front_of_two {X u v d r p b c : ℕ} (hd : v=2*u+d)
    (g : Law u X r b) (f : Law v X p c) : Front X u d b p c := by
  intro i hi hl
  have h1 := g (i+d) (by omega)
  have h2 := g (i+d+u) (by omega)
  have h3 := f i (by omega)
  rw [one,if_neg (by omega)] at h1
  rw [head,if_neg (by omega),if_neg (by omega),one,if_neg (by omega)] at h2
  rw [one,if_neg (by omega),add_zero] at h3
  rw [show i+d+u+u=i+v by omega] at h2
  omega

theorem Front.descend {X u d e t s p a b c : ℕ} (hf : Front X u d b p c)
    (h : Law t X s a) (hu : 2*t<u) (he : d=t+e) :
    Front X t e a (p+s) c := by
  intro i hi hl
  have h1 := hf i (by omega) (by omega)
  have h2 := h (i+e) (by omega)
  rw [show head b (i+d)=0 by unfold head;split_ifs<;>omega] at h1
  rw [one,if_neg (by omega),show i+e+t=i+d by omega] at h2
  omega

theorem Front.edge {X u d b p c i : ℕ} (hf : Front X u d b p c)
    (hi : 3≤i+d) (hl : i+d≤u) :
    (bit X i+bit X (i+d)+p)%2=head c i%2 := by
  have h := hf i (by omega) hl
  rwa [show head b (i+d)=0 by unfold head;split_ifs<;>omega,add_zero] at h

theorem Front.border {X u d p c : ℕ} (hf : Front X u d 1 p c) (hd : 2≤d) :
    Border (clean X 1) u d p c := by
  intro i hi
  have h := hf i (by omega) hi
  unfold clean
  omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.front_of_two
#print axioms HalfRuns.Cross.Front.descend
#print axioms HalfRuns.Cross.Front.edge
#print axioms HalfRuns.Cross.Front.border
