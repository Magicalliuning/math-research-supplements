import PrefixFar
import ReturnFirst

namespace HalfRuns
namespace Cross

def Hit (X t : ℕ) : Prop := 3≤t ∧ ∃ s : ℕ, Small t X s

theorem min_front {X t u d s r b p c : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hx : X%27=9) (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hw : Small u X r)
    (g : Law u X r b) (hf : Front X u d b p c) (hd : 2≤d) (hc : c≤1) : t≤d := by
  obtain ⟨h,g',_,hh,_⟩ := overlapping ht hu hr hx hm hs hw
  have hb : b=1 := by
    have h0 := g 1 (by omega)
    have h1 := g' 1 (by omega)
    norm_num [head] at h0 h1
    omega
  subst b
  let k := u-t
  let j := t+1-k
  have hk : t+k=u := by unfold k;omega
  have hj : j+k=t+1 := by unfold j;omega
  have hn := from_pair ht hk hj hu hr h g'
  have hg : ∀ i≤k, (clean X 1 i+clean X 1 (i+t)+s)%2=0 := by
    intro i hi
    have hi' := clean_law h ht (show i≤2*t by omega)
    rwa [one,if_neg (by omega)] at hi'
  exact min_border hn (hf.border hd) hk hj (by omega) (by omega) (by omega) hd hc hg

/-- The budget d on the initial block pays for every shorter return.
The list is in decreasing order and can omit any subset of the returns. -/
theorem front_sum {X u d r b p c : ℕ} (ts : List ℕ) (hx : X%27=9)
    (hm : MirrorDigits (3*u+1) X) (hw : Small u X r) (g : Law u X r b)
    (hf : Front X u d b p c) (hd : 2≤d) (hc : c≤1)
    (hord : ts.Pairwise (· > ·)) (hl : ∀ i∈ts, i<u ∧ Hit X i) :
    ts.sum≤d := by
  induction ts generalizing u d r b p with
  | nil => simp
  | cons t ts ih =>
    rw [List.sum_cons]
    obtain ⟨hu,ht,s,hs⟩ := hl t (by simp)
    obtain ⟨hlt,hord'⟩ := List.pairwise_cons.mp hord
    have hl' : ∀ i∈ts, i<t ∧ Hit X i := fun i hi =>
      ⟨hlt i hi,(hl i (by simp [hi])).2⟩
    have hgap := strict_gap ht hu hx hm hs hw
    by_cases hr : u<2*t
    · have ht' := min_front ht hu hr hx hm hs hw g hf hd hc
      cases ts with
      | nil => simpa using ht'
      | cons j js =>
        obtain ⟨hj,h3,q,hq⟩ := hl' j (by simp)
        have he := Inverse.after_two h3 hj hu hx hm hq hs hw
        omega
    have hm' : MirrorDigits (3*t+1) X := fun i hi => hm i (by omega)
    obtain ⟨a,_,h⟩ := law ht hx hm' hs
    have he := far ht (by omega) (by omega) h hf
    have hf' := hf.descend h (by omega) (by omega : d=t+(d-t))
    have hi := ih hm' hs h hf' (by omega) hord' hl'
    omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.min_front
#print axioms HalfRuns.Cross.front_sum
