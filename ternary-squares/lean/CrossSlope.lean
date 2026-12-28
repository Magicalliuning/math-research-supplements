import CrossGap
import CrossMass

namespace HalfRuns
namespace Cross

def clean (X b i : ℕ) := (bit X i+head b i)%2
def slope (X b i : ℕ) := (clean X b i+clean X b (i+1))%2

theorem clean_law {X t s b i : ℕ} (h : Law t X s b) (ht : 3≤t) (hi : i≤2*t) :
    (clean X b i+clean X b (i+t)+s)%2=one (t+1) i := by
  have h1 := h i hi
  have h2 : head b (i+t)=0 := by unfold head;split_ifs<;>omega
  have h3 : one (t+1) i≤1 := by unfold one;split<;>omega
  unfold clean
  rw [h2,add_zero,Nat.add_mod _ s 2,← Nat.add_mod (bit X i+head b i) (bit X (i+t)) 2,← Nat.add_mod]
  rw [show bit X i+head b i+bit X (i+t)+s=
    bit X i+bit X (i+t)+s+head b i by omega,Nat.add_mod,h1]
  omega

theorem pair_mod {a b c d s m n : ℕ} (h1 : (a+c+s)%2=m) (h2 : (b+d+s)%2=n) :
    ((a+b)%2+(c+d)%2)%2=(m+n)%2 := by
  rw [← Nat.add_mod,← h1,← h2,← Nat.add_mod]
  rw [show a+c+s+(b+d+s)=a+b+(c+d)+2*s by omega,Nat.add_mul_mod_self_left]

theorem slope_law {X t s b i : ℕ} (h : Law t X s b) (ht : 3≤t) (hi : i<2*t) :
    (slope X b i+slope X b (i+t))%2=(one t i+one (t+1) i)%2 := by
  have h1 := clean_law h ht hi.le
  have h2 := clean_law h ht (show i+1≤2*t by omega)
  rw [show i+1+t=i+t+1 by omega,show one (t+1) (i+1)=one t i by
    unfold one;split_ifs<;>omega] at h2
  rw [add_comm (one t i)]
  exact pair_mod h1 h2

theorem steady {X t s b i : ℕ} (h : Law t X s b) (ht : 3≤t) (hi : i<2*t)
    (h1 : i≠t) (h2 : i≠t+1) : slope X b (i+t)=slope X b i := by
  have hv := slope_law h ht hi
  rw [one,if_neg h1,one,if_neg h2] at hv
  unfold slope at *
  omega

theorem jump {X t s b i : ℕ} (h : Law t X s b) (ht : 3≤t)
    (hi : i=t ∨ i=t+1) : slope X b (i+t)+slope X b i=1 := by
  have hv := slope_law h ht (show i<2*t by omega)
  have h1 : one t i+one (t+1) i=1 := by unfold one;split_ifs<;>omega
  rw [h1] at hv
  unfold slope at *
  omega

theorem initial {X b : ℕ} (hx : X%27=9) (hb : b≤1) :
    slope X b 0+b=1 ∧ slope X b 1=1 := by
  have h0 : bit X 0=0 := by simp [bit];omega
  have h1 : bit X 1=0 := by simp [bit];omega
  have h2 : bit X 2=1 := by norm_num [bit];omega
  norm_num [slope,clean,h0,h1,h2,head]
  omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.clean_law
#print axioms HalfRuns.Cross.pair_mod
#print axioms HalfRuns.Cross.slope_law
#print axioms HalfRuns.Cross.steady
#print axioms HalfRuns.Cross.jump
#print axioms HalfRuns.Cross.initial
