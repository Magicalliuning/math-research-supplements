import RunLaw

namespace HalfRuns
namespace Span
open Cross

theorem Wire.corner {X t u e s r a b l k i : ℕ} (h : Wire X t e s a l) (g : Wire X u e r b k)
    (hu : t<u) (hi : i+u≤2*t) :
    (changeAt X t s i+changeAt X t s (i+u))%2=
    (changeAt X u r i+changeAt X u r (i+t))%2 := by
  have _ := h.range
  have _ := g.range
  have _ := hu
  have _ := hi
  unfold changeAt
  rw [← Nat.add_mod,← Nat.add_mod,show i+t+u=i+u+t by omega]
  have he : bit X i+bit X (i+t)+s+(bit X (i+u)+bit X (i+u+t)+s)+2*r=
      bit X i+bit X (i+u)+r+(bit X (i+t)+bit X (i+u+t)+r)+2*s := by omega
  have hh := congrArg (fun z => z%2) he
  simp only [Nat.add_mul_mod_self_left] at hh
  exact hh

theorem Wire.spread {X t u e s r a b l k : ℕ} (h : Wire X t e s a l) (g : Wire X u e r b k)
    (hu : t<u) (hr : u≤2*t) : l<u-t := by
  have he := h.range
  have h1 := h.size
  have h2 := g.size
  have hc := h.corner g hu (show 0+u≤2*t by omega)
  rw [zero_add,zero_add,h.front 0 (by omega),g.front 0 (by omega),g.front t hu,
    show changeAt X t s u=after l (u-t) by
      simpa only [Nat.sub_add_cancel hu.le] using h.back (u-t) (by omega)] at hc
  by_contra! hn
  rw [start,if_pos (by omega),start,if_pos (by omega),start,if_neg (by omega),
    after,if_pos (by omega)] at hc
  omega

theorem Wire.relation {X t u e s r a b l k i : ℕ} (h : Wire X t e s a l) (g : Wire X u e r b k)
    (hu : t<u) (hi : i+u≤2*t) : start a i=(start b i+changeAt X u r (i+t))%2 := by
  have hs := h.spread g hu (by omega)
  have hc := h.corner g hu hi
  have hz := h.back (i+u-t) (by omega)
  rw [Nat.sub_add_cancel (by omega : t≤i+u),after,if_neg (by omega)] at hz
  rw [h.front i (by omega),g.front i (by omega),hz,add_zero] at hc
  exact (Nat.mod_eq_of_lt (by unfold start;split<;>omega : start a i<2)).symm.trans hc

theorem Wire.matching {X t u e s r a b l k i : ℕ} (h : Wire X t e s a l) (g : Wire X u e r b k)
    (hu : t<u) (hi : i+u≤2*t) (hj : i≤u-t) : start a i=start b i := by
  have he := h.range
  have he' := g.size
  have hc := h.relation g hu hi
  have hz : changeAt X u r (i+t)=0 := by
    rcases lt_or_eq_of_le (show i+t≤u by omega) with hl|hl
    · rw [g.front _ hl,start,if_neg (by omega)]
    · have hv := g.back 0 (by omega)
      rw [zero_add,after,if_neg (by omega)] at hv
      rwa [hl]
  rw [hz,add_zero,Nat.mod_eq_of_lt (by unfold start;split<;>omega : start b i<2)] at hc
  exact hc

theorem Wire.weak_gap {X t u e s r a b l k : ℕ} (h : Wire X t e s a l) (g : Wire X u e r b k)
    (hu : t<u) : 3*t≤2*u := by
  by_contra! hn
  have hs := h.spread g hu (by omega)
  have h1 := h.size
  have h2 := g.size
  have h3 := h.side
  have hc := h.matching g hu (show u-t+u≤2*t by omega) le_rfl
  have hb : b≤u-t+1 := by
    unfold start at hc
    split_ifs at hc <;> omega
  have hh := h.relation g hu (show u-t+1+u≤2*t by omega)
  rw [show u-t+1+t=1+u by omega,g.back 1 (by omega),after,if_pos (by omega),
    start,if_neg (by omega),start,if_neg (by omega)] at hh
  omega

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.Wire.corner
#print axioms HalfRuns.Span.Wire.spread
#print axioms HalfRuns.Span.Wire.relation
#print axioms HalfRuns.Span.Wire.matching
#print axioms HalfRuns.Span.Wire.weak_gap
