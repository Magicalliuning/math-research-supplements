import RunGap

namespace HalfRuns
namespace Span
open Cross

theorem parity_chain {A B C D E x y p r s : ℕ}
    (h1 : (A+B+s)%2=x) (h2 : (B+C+s)%2=p)
    (h3 : (D+E+s)%2=y) (h4 : (A+E+r)%2=x) (h5 : (D+C+r)%2=y) :
    s%2=p := by
  omega

theorem Wire.strict {X t u e s r a b l k : ℕ} (h : Wire X t e s a l)
    (g : Wire X u e r b k) (hu : t<u) : 3*t<2*u := by
  have hw := h.weak_gap g hu
  by_contra! hn
  have ht := h.range
  have h0 := h.e2
  have h1 := h.size
  have h2 := g.size
  have h3 := h.side
  have hd := h.spread g hu (by omega)
  let v := u-t
  have hv : 1<v := by unfold v;omega
  have hr : u=v+t := by unfold v;omega
  have hp : ∀ i : ℕ, i≤1 → s%2=after l i := by
    intro i hi
    have m0 := h.matching g hu (show i+u≤2*t by omega) (by omega)
    have m1 := h.front i (by omega)
    have m2 := h.back i (by omega)
    have m3 := h.front (i+v) (by omega)
    have m4 := g.front i (by omega)
    have m5 := g.front (i+v) (by omega)
    have m6 : start a (i+v)=start b (i+v) := by
      by_cases hz : i=0
      · subst i
        exact h.matching g hu (show 0+v+u≤2*t by omega) (by omega)
      have m7 := h.matching g hu (show v+u≤2*t by omega) (by omega)
      have h8 : b≤v+1 := by unfold start at m7;split_ifs at m7<;>omega
      rw [start,if_neg (by omega),start,if_neg (by omega)]
    unfold changeAt at m1 m2 m3 m4 m5
    rw [show i+v+t=i+u by omega,m6] at m3
    rw [show i+v+u=i+t+t by omega] at m5
    rw [m0] at m1
    exact parity_chain m1 m2 m3 m4 m5
  have hs := hp 0 (by decide)
  have hs' := hp 1 (by decide)
  rw [after,if_neg (by omega)] at hs
  rw [after,if_pos (by omega)] at hs'
  omega

/-- No restriction on the valuation other than 2 ≤ e < t, and no
restriction on the two directions. -/
theorem strict {X t u e s r : ℕ} (he : 2≤e) (ht : e<t) (hu : t<u)
    (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X)
    (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hr : Small u X r) :
    3*t<2*u := by
  obtain ⟨a,l,h⟩ := wire he ht hx hn (fun i hi => hm i (by omega)) hs
  obtain ⟨b,k,g⟩ := wire he (ht.trans hu) hx hn hm hr
  exact h.strict g hu

theorem first {L x y t u e s r : ℕ} (hw : SFAWindow L x y) (he : 2≤e)
    (ht : e<t) (hu : t<u) (hl : 3*u+1≤L) (hx : 3^e ∣ x^2) (hn : ¬3^(e+1) ∣ x^2)
    (hs : Small t (x^2) s) (hr : Small u (x^2) r) (hf : 2*u≤3*t) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*u+1) (x^2) := by
  have hb : ¬MirrorDigits (3*u+1) (x^2) := fun hm =>
    not_lt_of_ge hf (strict he ht hu hx hn hm hs hr)
  exact ⟨window_first hw (fun h => hb (fun i hi => h i (by omega))),hb⟩

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.parity_chain
#print axioms HalfRuns.Span.Wire.strict
#print axioms HalfRuns.Span.strict
#print axioms HalfRuns.Span.first
