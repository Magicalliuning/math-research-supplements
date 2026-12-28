import TernaryWindow

namespace HalfRuns
namespace Tune

/-- Closed rational range for a prescribed leading block. -/
structure Interior (B q : ℕ) : Prop where
  pos : 0<q
  lo : 37*q≤100*B
  hi : 5*(B+1)≤2*q

/-- The interval between sqrt(B/q) and sqrt((B+1)/q)
contains a grid cell of width 5/(1000q). -/
theorem Interior.grid {B q : ℕ} (h : Interior B q) :
    ∃ u : ℕ, 607*q≤u ∧ u≤634*q ∧ 1000000*B*q<u^2 ∧
      (u+5)^2<1000000*(B+1)*q := by
  have hl := Nat.mul_le_mul_right q h.lo
  have hu := Nat.mul_le_mul_right q h.hi
  have hq := h.pos
  have hex : ∃ u : ℕ, 1000000*B*q<u^2 :=
    ⟨634*q,by nlinarith only [hu,hq,sq_nonneg q]⟩
  let u := Nat.find hex
  have ht : 1000000*B*q<u^2 := Nat.find_spec hex
  have ha : u≤634*q := Nat.find_min' hex (by nlinarith only [hu,hq,sq_nonneg q])
  have hb : 607*q≤u := by
    by_contra! hn
    have hs := Nat.pow_le_pow_left hn.le 2
    nlinarith only [ht,hs,hl,sq_nonneg q]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
  have h1 : m^2≤1000000*B*q := le_of_not_gt
    (Nat.find_min hex (by change m<u;omega : m<Nat.find hex))
  refine ⟨u,hb,ha,ht,?_⟩
  rw [hm,Nat.succ_eq_add_one] at ha ⊢
  nlinarith only [h1,ha,hq]

/-- Bracket the real root of a quadratic using consecutive integers. -/
theorem grid_bracket {q u : ℕ} (hq : 0<q) (hl : 607*q≤u) (hu : u≤634*q) :
    ∃ a : ℕ, 1250*q≤a ∧ a+1≤1300*q ∧
      a^2+8*(u+2)*a<8*(1000*q)^2 ∧
      8*(1000*q)^2≤(a+1)^2+8*(u+2)*(a+1) := by
  have hll := Nat.mul_le_mul_right q hl
  have hu' : u+2≤636*q := by omega
  have huu := Nat.mul_le_mul_right q hu'
  have hend : 8*(1000*q)^2≤(1300*q)^2+8*(u+2)*(1300*q) := by
    nlinarith only [hll,hq,sq_nonneg q]
  have hex : ∃ a : ℕ, 8*(1000*q)^2≤a^2+8*(u+2)*a := ⟨_,hend⟩
  let z := Nat.find hex
  have h1 : z≤1300*q := Nat.find_min' hex hend
  have h2 : 8*(1000*q)^2≤z^2+8*(u+2)*z := Nat.find_spec hex
  have h3 : 1250*q<z := by
    by_contra! hn
    have h4 := Nat.pow_le_pow_left hn 2
    have h5 := Nat.mul_le_mul_left (8*(u+2)) hn
    have h6 : 0<q^2 := by positivity
    nlinarith only [h2,h4,h5,huu,h6]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  have h4 := Nat.find_min hex (by change a<z;omega : a<Nat.find hex)
  rw [ha,Nat.succ_eq_add_one] at h2
  exact ⟨a,by omega,by omega,lt_of_not_ge h4,h2⟩

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.Interior.grid
#print axioms HalfRuns.Tune.grid_bracket
