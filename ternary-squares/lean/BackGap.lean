import BackLock

namespace HalfRuns
namespace Back
open Inverse Cross

theorem no_four {X j t u d s w p a b c f : ℕ}
    (hj : 3≤j) (hj' : j<t) (hl : t+2≤d) (hh : d<2*t) (hu : t+d<u)
    (ha : a≤1) (hc : c≤1) (hx : X%27=9) (g : Law j X w f)
    (h : Law t X s a) (hf : Front X u d b p c) : False := by
  have ht : 3≤t := by omega
  have he := tags ht hl hh hu ha hc h hf
  subst c
  let k := 2*t-d
  have hk : k+d=2*t := by unfold k;omega
  have f1 := reverse_shift ht hl hk hu h hf
  have f2 := basic ht h
  have h0 : diff (clean X a) 1=1 := (initial hx ha).2
  have co := prime_steps ht (by omega) f1 f2 h0
  obtain ⟨m,q,hq⟩ := pick ht co
  obtain ⟨g1,g2,g3,g4⟩ := hq.model
  have hz : clean X a 0%2=lev t m 0%2 := by
    have h3 : bit X 0=0 := by simp [bit];omega
    rw [g4,clean,h3,head,if_pos rfl]
  have hm := agree ht (by omega) (by omega) f1 f2 g1 g2 h0 g3 hz
  apply earlier_impossible ht hq.bound hj hj' hx g
  intro i hi hi'
  have h1 := hm i hi'
  rwa [clean,head,if_neg (by omega),if_neg (by omega),add_zero,Nat.mod_mod] at h1

/-- A genuine four-length restriction, independent of the total
number of shorter lengths chosen in the preceding sum rule. -/
theorem fourth {X j t u v : ℕ} (hx : X%27=9) (hm : MirrorDigits (3*v+1) X)
    (hj : j<t) (ht : t<u) (hu : u<v)
    (hj' : Hit X j) (ht' : Hit X t) (hu' : Hit X u) (hv' : Hit X v) :
    2*u+2*t≤v ∨ 3*u≤v+t := by
  have h1 := all_three hx (fun i hi => hm i (by omega)) hj ht hj' ht' hu'
  have h2 := all_three hx hm ht hu ht' hu' hv'
  obtain ⟨hj0,w,hw⟩ := hj'
  obtain ⟨ht0,s,hs⟩ := ht'
  obtain ⟨hu0,r,hr⟩ := hu'
  obtain ⟨hv0,p,hp⟩ := hv'
  obtain ⟨f,_,g⟩ := law hj0 hx (fun i hi => hm i (by omega)) hw
  obtain ⟨a,ha,h⟩ := law ht0 hx (fun i hi => hm i (by omega)) hs
  obtain ⟨b,_,h3⟩ := law hu0 hx (fun i hi => hm i (by omega)) hr
  obtain ⟨c,hc,h4⟩ := law hv0 hx hm hp
  let d := v-2*u
  have hd : v=2*u+d := by unfold d;omega
  have hf := front_of_two hd h3 h4
  by_contra! hh
  exact no_four hj0 hj (by omega) (by omega) (by omega) ha hc hx g h hf

theorem fourth_first {L x y j t u v : ℕ} (hw : SFAWindow L x y)
    (hx : 3 ∣ x) (hn : ¬9 ∣ x) (he : 3*v+1≤L)
    (hj : j<t) (ht : t<u) (hu : u<v) (hj' : Hit (x^2) j)
    (ht' : Hit (x^2) t) (hu' : Hit (x^2) u) (hv' : Hit (x^2) v)
    (h1 : v<2*u+2*t) (h2 : v+t<3*u) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*v+1) (x^2) := by
  have hb : ¬MirrorDigits (3*v+1) (x^2) := by
    intro hm
    have h := fourth (Grow.short_tail_square hx hn) hm hj ht hu hj' ht' hu' hv'
    omega
  exact ⟨window_first hw (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Back
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Back.no_four
#print axioms HalfRuns.Back.fourth
#print axioms HalfRuns.Back.fourth_first
