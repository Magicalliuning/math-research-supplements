import ReturnLock

namespace HalfRuns
namespace Inverse
open Cross

theorem Param.no_earlier {X u v a q t s b : ℕ} (p : Param u v a q)
    (ht : 3≤t) (hu : t≤u) (hx : X%27=9)
    (he : X%3^(3*v+1)=word v a) (h : Law t X s b) : t=u := by
  have hg := p.gap
  have hc (i : ℕ) (hi : 3≤i) (hi' : i≤2*u+1) : bit X i=level v a i%2 := by
    rw [← low_bit (by omega : i<3*v+1),he,get (by omega : i≤3*v)]
    rw [code,head,if_neg (by omega),if_neg (by omega),one,if_neg (by omega),add_zero,add_zero]
  have h0 := h 0 (by omega)
  have h1 := h t (by omega)
  have h2 := h (t+1) (by omega)
  have hz : bit X 0=0 := by simp [bit];omega
  rw [zero_add,hz,zero_add,hc t ht (by omega),head,if_pos rfl,one,if_neg (by omega)] at h0
  rw [hc t ht (by omega),hc (t+t) (by omega) (by omega),head,if_neg (by omega),
    if_neg (by omega),one,if_neg (by omega)] at h1
  rw [hc (t+1) (by omega) (by omega),hc (t+1+t) (by omega) (by omega),head,if_neg (by omega),
    if_neg (by omega),one,if_pos rfl] at h2
  exact p.locked (s:=s) ht hu (by omega) (by omega) (by omega)

/-- After any two earlier lengths, each further small return has to
lie strictly beyond twice the last length. -/
theorem after_two {X t u v s r p : ℕ} (ht : 3≤t) (hu : t<u) (hv : u<v)
    (hx : X%27=9) (hm : MirrorDigits (3*v+1) X)
    (hs : Small t X s) (hw : Small u X r) (hp : Small v X p) : 2*u<v := by
  have he := strict_gap (by omega) hv hx hm hw hp
  by_contra! hn
  have h0 : v<2*u := by omega
  have hc := he.2.2 h0
  obtain ⟨a,q,f⟩ := choose (by omega) he.1 h0 hc
  obtain ⟨_,_,hh⟩ := f.unique hc hx hm hw hp
  obtain ⟨b,_,h⟩ := law ht hx (fun i hi => hm i (by omega)) hs
  exact (Nat.ne_of_lt hu) (f.no_earlier ht hu.le hx hh h)

theorem early_first {L x y t u v s r p : ℕ} (hl : SFAWindow L x y) (ht : 3≤t)
    (hu : t<u) (hv : u<v) (he : 3*v+1≤L) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hs : Small t (x^2) s) (hw : Small u (x^2) r)
    (hp : Small v (x^2) p) (hf : v≤2*u) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*v+1) (x^2) := by
  have hb : ¬MirrorDigits (3*v+1) (x^2) := fun hm =>
    (not_lt.mpr hf) (after_two ht hu hv (Grow.short_tail_square hx hn) hm hs hw hp)
  exact ⟨window_first hl (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.Param.no_earlier
#print axioms HalfRuns.Inverse.after_two
#print axioms HalfRuns.Inverse.early_first
