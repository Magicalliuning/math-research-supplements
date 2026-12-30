import Border

namespace HalfRuns
namespace Cross

theorem third_gap {X t u v s r p : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : u<v) (hx : X%27=9) (hm : MirrorDigits (3*v+1) X)
    (hs : Small t X s) (hw : Small u X r) (hp : Small v X p) :
    2*u+t≤v := by
  obtain ⟨h,g,_,hh,_⟩ := overlapping ht hu hr hx (fun i hi => hm i (by omega)) hs hw
  obtain ⟨b,hb,f⟩ := law (by omega) hx hm hp
  have h0 := three_scale ht hu hv hx hm hs hw hp
  let d := v-2*u
  let k := u-t
  let j := t+1-k
  have hd : v=2*u+d := by unfold d;omega
  have hk : t+k=u := by unfold k;omega
  have hj : j+k=t+1 := by unfold j;omega
  have hn := from_pair ht hk hj hu hr h g
  have hf := from_third (by omega) (by omega) hd g f
  have hg : ∀ i≤k, (clean X 1 i+clean X 1 (i+t)+s)%2=0 := by
    intro i hi
    have hi' := clean_law h ht (show i≤2*t by omega)
    rwa [one,if_neg (by omega)] at hi'
  have := min_border hn hf hk hj (by omega) (by omega) (by omega) (by omega) hb hg
  omega

/-- A short first gap forces a long second gap, uniformly in all signs. -/
theorem third_first {L x y t u v s r p : ℕ} (hl : SFAWindow L x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hv : u<v) (he : 3*v+1≤L)
    (hx : 3 ∣ x) (hn : ¬9 ∣ x) (hs : Small t (x^2) s) (hw : Small u (x^2) r)
    (hp : Small v (x^2) p) (hf : v<2*u+t) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*v+1) (x^2) := by
  have hb : ¬MirrorDigits (3*v+1) (x^2) := fun hm =>
    (not_le.mpr hf) (third_gap ht hu hr hv (Grow.short_tail_square hx hn) hm hs hw hp)
  exact ⟨window_first hl (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.third_gap
#print axioms HalfRuns.Cross.third_first
