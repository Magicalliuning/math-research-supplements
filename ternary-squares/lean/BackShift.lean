import Lucas

namespace HalfRuns
namespace Back
open Cross

/-- A second translation, with its only defect at the fixed index 1. -/
def Shift (z : ℕ → ℕ) (k t p : ℕ) : Prop :=
  ∀ i≤t, (z i+z (i+k)+p)%2=one 1 i

def Period (z : ℕ → ℕ) (t s : ℕ) : Prop :=
  ∀ i≤t, (z i+z (i+t)+s)%2=0

theorem basic {X t s a : ℕ} (ht : 3≤t) (h : Law t X s a) :
    Period (clean X a) t s := by
  intro i hi
  have he := clean_law h ht (show i≤2*t by omega)
  rwa [one,if_neg (by omega)] at he

theorem tags {X u t d s p a b c : ℕ} (ht : 3≤t) (hl : t+2≤d) (hh : d<2*t)
    (hu : t+d<u) (ha : a≤1) (hc : c≤1) (h : Law t X s a) (f : Front X u d b p c) :
    a=c := by
  have h1 := h 1 (by omega)
  have h2 := h (1+d) (by omega)
  have h3 := f.edge (by omega : 3≤1+d) (by omega)
  have h4 := f.edge (by omega : 3≤1+t+d) (by omega)
  rw [one,if_neg (by omega)] at h1 h2
  rw [head,if_neg (by omega),if_neg (by omega),show 1+d+t=1+t+d by omega] at h2
  rw [head,if_neg (by omega),if_neg (by omega)] at h4
  norm_num [head] at h1 h3
  omega

theorem reverse_shift {X u t d k s p a b : ℕ} (ht : 3≤t) (hl : t+2≤d)
    (hk : k+d=2*t) (hu : t+d<u) (h : Law t X s a) (f : Front X u d b p a) :
    Shift (clean X a) k t p := by
  have front (i : ℕ) (hi : i≤t) : (clean X a i+clean X a (i+d)+p)%2=0 := by
    have h1 := f.edge (by omega : 3≤i+d) (by omega)
    unfold clean
    rw [show head a (i+d)=0 by unfold head;split_ifs<;>omega]
    omega
  intro i hi
  have h1 := basic ht h i hi
  by_cases he : i+k≤t
  · have h2 := front (i+k) he
    have h3 := clean_law h ht (show i+t≤2*t by omega)
    rw [show i+k+d=i+t+t by omega] at h2
    rw [show one (t+1) (i+t)=one 1 i by unfold one;split_ifs<;>omega] at h3
    omega
  · let j := i+k-t
    have hj : j+t=i+k := by unfold j;omega
    have h2 := front j (by omega)
    have h3 := basic ht h j (by omega)
    rw [show j+d=i+t by omega] at h2
    rw [hj] at h3
    rw [one,if_neg (by omega)]
    omega

end Back
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Back.basic
#print axioms HalfRuns.Back.tags
#print axioms HalfRuns.Back.reverse_shift
