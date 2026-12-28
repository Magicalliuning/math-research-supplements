import CrossResult

namespace HalfRuns
namespace Cross

/-- The u-law transports a t-edge starting at 1 twice. Its sign must
change, since exactly one u-edge passes through the exceptional index. -/
theorem flipped {X u t s r : ℕ} (ht : 3≤t) (hu : t<u)
    (h : Law t X s 1) (g : Law u X r 1) :
    (clean X 1 (2*u+1)+clean X 1 (2*u+1+t)+s)%2=1 := by
  have h0 := clean_law h ht (show 1≤2*t by omega)
  have h1 := clean_law g (by omega) (show 1≤2*u by omega)
  have h2 := clean_law g (by omega) (show 1+t≤2*u by omega)
  have h3 := clean_law g (by omega) (show u+1≤2*u by omega)
  have h4 := clean_law g (by omega) (show u+1+t≤2*u by omega)
  rw [one,if_neg (by omega)] at h0
  rw [one,if_neg (by omega),add_comm 1 u] at h1
  rw [one,if_neg (by omega),show 1+t+u=u+1+t by omega] at h2
  rw [one,if_pos rfl,show u+1+u=2*u+1 by omega] at h3
  rw [one,if_neg (by omega),show u+1+t+u=2*u+1+t by omega] at h4
  omega

theorem no_chain {X t u v s r p : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : u<v) (hw : v<2*u)
    (h : Law t X s 1) (g : Law u X r 1) (f : Law v X p 1)
    (hg : 3*u<2*v) : False := by
  let i := 2*u+1-v
  have hi : i+v=2*u+1 := by unfold i;omega
  have h0 := flipped ht hu h g
  have h1 := clean_law h ht (show i≤2*t by omega)
  have h2 := clean_law f (by omega) (show i≤2*v by omega)
  have h3 := clean_law f (by omega) (show i+t≤2*v by omega)
  rw [one,if_neg (by omega)] at h1
  rw [one,if_neg (by omega),hi] at h2
  rw [one,if_neg (by omega),show i+t+v=2*u+1+t by omega] at h3
  omega

theorem no_edge {X t u v s r p b : ℕ} (ht : 3≤t) (hu : t<u)
    (hv : v=2*u+1) (h : Law t X s 1) (g : Law u X r 1) (f : Law v X p b) : False := by
  have h0 := flipped ht hu h g
  have he (j : ℕ) (hj : j=0 ∨ 3≤j) : clean X b j=clean X 1 j := by
    unfold clean head
    split_ifs <;> first | rfl | omega
  have h1 := clean_law h ht (show 0≤2*t by omega)
  have h2 := clean_law f (by omega) (show 0≤2*v by omega)
  have h3 := clean_law f (by omega) (show t≤2*v by omega)
  rw [one,if_neg (by omega),zero_add] at h1
  rw [one,if_neg (by omega),zero_add,he 0 (by omega),he v (by omega),hv] at h2
  rw [one,if_neg (by omega),he t (by omega),he (t+v) (by omega),
    show t+v=2*u+1+t by omega] at h3
  omega

/-- Three small residues cannot fit into two successive intervals of
ratio 2, even with the extra endpoint v = 2u+1. -/
theorem three_scale {X t u v s r p : ℕ} (ht : 3≤t) (hu : t<u) (hv : u<v)
    (hx : X%27=9) (hm : MirrorDigits (3*v+1) X) (hs : Small t X s)
    (hw : Small u X r) (hp : Small v X p) : 2*t+1≤u ∨ 2*u+2≤v := by
  have hm' : MirrorDigits (3*u+1) X := fun i hi => hm i (by omega)
  have he := strict_gap ht hu hx hm' hs hw
  have he' := strict_gap (by omega) hv hx hm hw hp
  by_contra! hn
  obtain ⟨h,g,_⟩ := overlapping ht hu (by omega) hx hm' hs hw
  by_cases hb : v<2*u
  · have f := (overlapping (by omega) hv hb hx hm hw hp).2.1
    exact no_chain ht hu (by omega) hv hb h g f he'.1
  obtain ⟨b,_,f⟩ := law (by omega) hx hm hp
  exact no_edge ht hu (by omega) h g f

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.flipped
#print axioms HalfRuns.Cross.no_chain
#print axioms HalfRuns.Cross.no_edge
#print axioms HalfRuns.Cross.three_scale
