import PrefixTree
import CoupledBlocks

namespace HalfRuns
namespace Tree

/- Explicit depth certificates. The limiting case uses q congruent to 0
modulo 3^11, with at least 11 trits remaining. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem seven_table :
    possible 49 3 3 4=false ∧ possible 49 3 27 2=false ∧
    possible 49 9 1 2=false ∧ possible 49 9 9 2=false ∧
    possible 49 27 3 12=false ∧ possible 49 81 1 2=false ∧
    possible 49 243 3 22=false ∧ possible 49 729 1 2=false ∧
    possible 49 2187 3 11=false ∧ possible 49 6561 1 2=false ∧
    possible 49 19683 3 11=false ∧ possible 49 59049 1 2=false ∧
    possible 49 0 1 11=false ∧ possible 49 0 3 11=false := by
  decide

theorem seven_stop {q M u y : ℕ} (hu : ∃ t : ℕ,u=t^2)
    (hw : 2*y^2+1=2*q^2*u+q*M) (h1 : 2*q*u<M) (h2 : M≤3*q*u) :
    EndOK q M u := by
  refine ⟨h1,h2,?_,?_⟩
  · obtain ⟨t,rfl⟩ := hu
    intro he
    rcases le_or_gt t 18 with h|h
    · have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    · have := Nat.pow_le_pow_left (show 19≤t by omega) 2
      norm_num at this
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num at hw
    rcases le_or_gt y 42 with h|h
    · have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    · have := Nat.pow_le_pow_left (show 43≤y by omega) 2
      norm_num at this
      omega

theorem truncated {r z t : ℕ} (h : MirrorDigits r z) (ht : t≤r) :
    MirrorDigits t (z%3^t) := by
  intro i hi
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hi)]
  exact h i (by omega)

theorem long_impossible {β q s r u b d k : ℕ} (hk : 0<k) (hr : k≤r)
    (hu : MirrorDigits r u) (hb : MirrorDigits r b) (hd : MirrorDigits r d)
    (h3 : ¬3 ∣ u) (he : Eqns β q s (3^r) u b d)
    (hq : 3^k ∣ q) (hc : possible β 0 s k=false) : False := by
  have h3' : ¬3 ∣ u%3^k := by
    intro hh
    have hz := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.mod_mod_of_dvd u (dvd_pow_self 3 hk.ne')] at hz
    exact h3 (Nat.dvd_of_mod_eq_zero hz)
  exact impossible hk (truncated hu hr) (truncated hb hr) (truncated hd hr) h3'
    (he.reduce (pow_dvd_pow 3 hr) (Nat.modEq_zero_iff_dvd.mpr hq))
    (Nat.mod_lt _ (by positivity)) (fun h => by omega) hc

theorem seven_shift {q s a c : ℕ} (hq : 81≤q) (ha : a<q)
    (h8 : q%8=1 ∨ q%8=3) (hc : c=9 ∨ c=81) (he : 8*a+c=q*s) :
    (q%8=1 ∧ s=1) ∨ (q%8=3 ∧ s=3) := by
  have hl : s≤8 := by
    by_contra! hh
    have := Nat.mul_le_mul_left q (show 9≤s by omega)
    omega
  interval_cases s <;> omega

end Tree
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tree.seven_table
#print axioms HalfRuns.Tree.seven_stop
#print axioms HalfRuns.Tree.truncated
#print axioms HalfRuns.Tree.long_impossible
#print axioms HalfRuns.Tree.seven_shift
