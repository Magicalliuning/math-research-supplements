import ThreeScale

namespace HalfRuns
namespace Cross

/-- On the first u=t+k positions, stepping k flips its normal sign exactly at h. -/
def Notch (z : ℕ → ℕ) (k t h c : ℕ) : Prop :=
  ∀ i≤t, (z i+z (i+k)+c)%2=one h i

def Border (z : ℕ → ℕ) (u d p b : ℕ) : Prop :=
  ∀ i, i+d≤u → (z i+z (i+d)+p)%2=(head 1 i+head b i)%2

theorem from_pair {X t u k h s r : ℕ} (ht : 3≤t) (hk : t+k=u)
    (hh : h+k=t+1) (_hu : t<u) (hr : u<2*t) (h1 : Law t X s 1) (h2 : Law u X r 1) :
    Notch (clean X 1) k t h (s+r) := by
  intro i hi
  have h3 := clean_law h1 ht (show i+k≤2*t by omega)
  have h4 := clean_law h2 (by omega) (show i≤2*u by omega)
  rw [show i+k+t=i+u by omega,show one (t+1) (i+k)=one h i by unfold one;split_ifs<;>omega] at h3
  rw [one,if_neg (by omega)] at h4
  have h5 : one h i≤1 := by unfold one;split<;>omega
  omega

theorem from_third {X u v d r p b : ℕ} (hu : 3≤u) (hd : 2≤d) (he : v=2*u+d)
    (h : Law u X r 1) (g : Law v X p b) :
    Border (clean X 1) u d p b := by
  intro i hi
  have h1 := clean_law h hu (show i+d≤2*u by omega)
  have h2 := clean_law h hu (show i+d+u≤2*u by omega)
  have h3 := clean_law g (by omega) (show i≤2*v by omega)
  rw [one,if_neg (by omega)] at h1 h2 h3
  rw [show i+d+u+u=i+v by omega] at h2
  have hh : head b (i+v)=head 1 (i+v) := by unfold head;split_ifs <;> omega
  unfold clean at *
  rw [hh] at h3
  omega

theorem commute {z : ℕ → ℕ} {u t k h c d p b i : ℕ} (hn : Notch z k t h c)
    (hf : Border z u d p b) (hk : t+k=u) (hi : i+d≤t) (he : 3≤i+k) :
    (one h i+one h (i+d))%2=(head 1 i+head b i)%2 := by
  have h1 := hn i (by omega)
  have h2 := hn (i+d) hi
  have h3 := hf i (by omega)
  have h4 := hf (i+k) (by omega)
  rw [show i+k+d=i+d+k by omega,show head 1 (i+k)=0 by unfold head;split_ifs<;>omega,
    show head b (i+k)=0 by unfold head;split_ifs<;>omega] at h4
  have hv := pair_mod h1 h2
  omega

theorem border_one {z : ℕ → ℕ} {u t k h c d p b : ℕ} (hn : Notch z k t h c)
    (hf : Border z u d p b) (hk : t+k=u) (hh : h+k=t+1) (hr : 2≤k) (hti : k<t)
    (hd : 2≤d) (hl : d<t) (hb : b≤1) : b=1 := by
  by_contra! he
  have h1 := commute hn hf hk (show 1+d≤t by omega) (by omega)
  rw [show b=0 by omega] at h1
  norm_num [head] at h1
  have h2 : 1+d=h := by
    unfold one at h1
    split_ifs at h1 <;> omega
  have h3 := commute hn hf hk (show 2+d≤t by omega) (by omega)
  rw [show b=0 by omega] at h3
  norm_num [head,one,show 2≠h by omega,show 2+d≠h by omega] at h3

theorem min_border {z : ℕ → ℕ} {u t k h c d p b s : ℕ} (hn : Notch z k t h c)
    (hf : Border z u d p b) (hk : t+k=u) (hh : h+k=t+1)
    (hr : 2≤k) (hti : k<t) (hh' : h≤k) (hd : 2≤d) (hb : b≤1)
    (hg : ∀ i≤k, (z i+z (i+t)+s)%2=0) : t≤d := by
  by_contra! hl
  have he := border_one hn hf hk hh hr hti hd hl hb
  subst b
  have f (i : ℕ) (hi : i+d≤u) : (z i+z (i+d)+p)%2=0 := by
    have hv := hf i hi
    omega
  by_cases hc : h+d≤t
  · have h1 := commute hn hf hk hc (by omega)
    rw [one,if_pos rfl,one,if_neg (by omega)] at h1
    omega
  let e := t-d
  have he : e+d=t := by unfold e;omega
  have h1 := hn h (by omega)
  have h2 := hn (h+e) (by omega)
  rw [one,if_pos rfl] at h1
  rw [one,if_neg (by omega),show h+e+k=h+k+e by omega] at h2
  have h3 := hg h hh'
  have h4 := f (h+e) (by omega)
  rw [show h+e+d=h+t by omega] at h4
  have h5 := hg (e+1) (by omega)
  have h6 := f (e+1) (by omega)
  rw [show e+1+t=h+k+e by omega] at h5
  rw [show e+1+d=h+k by omega] at h6
  omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.from_pair
#print axioms HalfRuns.Cross.from_third
#print axioms HalfRuns.Cross.commute
#print axioms HalfRuns.Cross.border_one
#print axioms HalfRuns.Cross.min_border
