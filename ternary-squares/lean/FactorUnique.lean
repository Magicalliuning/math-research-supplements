import RatioBridge
import FactorCode
import FactorAP

namespace HalfRuns
namespace Factor

/-- Equal low factor digits force equal low square digits, across lengths. -/
theorem factor_to_square {m L x y K z w : ℕ} (hl : m≤L) (hk : m≤K)
    (hL : 0<L) (h1 : SFAWindow L x y) (h2 : SFAWindow K z w)
    (h : (y-x)%3^m=(w-z)%3^m) : x^2 ≡ z^2 [MOD 3^m] := by
  let U := y-x
  let V := w-z
  have hc : U ≡ V [MOD 3^m] := h
  have hu : ¬ 3 ∣ U := (positive_gap hL h1).2.2.2
  have hco : Nat.Coprime 3 (4*U) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun ha =>
      (Nat.prime_three.dvd_mul.mp ha).elim (by decide) hu)
  have ha : 2*U^2+1+4*U*x ≡ 0 [MOD 3^m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show 2*U^2+1+4*U*x=3^L from window_identity h1]
    exact pow_dvd_pow 3 hl
  have hb : 2*V^2+1+4*V*z ≡ 0 [MOD 3^m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show 2*V^2+1+4*V*z=3^K from window_identity h2]
    exact pow_dvd_pow 3 hk
  have hh := (((((hc.pow 2).mul_left 2).add_right 1).add
    ((hc.mul_left 4).mul_right z)).trans hb).trans ha.symm
  have h3 : z ≡ x [MOD 3^m] := by
    rw [Nat.modEq_iff_dvd] at hh ⊢
    rw [Nat.cast_add,Nat.cast_add (2*U^2+1),add_sub_add_left_eq_sub,
      Nat.cast_mul (4*U),Nat.cast_mul (4*U),← mul_sub] at hh
    exact cast_coprime_cancel (hco.pow_left m) hh
  exact h3.symm.pow 2

/-- A single 16-trit prefix is enough, even if the competing window was
not tested. The conclusion includes uniqueness against all arithmetic windows. -/
theorem one_low_six {m L x y z w : ℕ} (hm : 16≤m)
    (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (h1 : SFAWindow L x y) (h2 : SFAWindow L z w)
    (h : (y-x)%3^m=(w-z)%3^m)
    (hx : MirrorDigits 16 (x^2)) : x=z ∧ y=w := by
  apply unique_six hm hl h1 h2 h hx
  intro j hj
  have ht := factor_to_square (by omega : m≤L) (by omega) (by omega) h1 h2 h
  have hv := ht.of_dvd (pow_dvd_pow 3 (by omega : j≤m))
  change x^2%3^j=z^2%3^j at hv
  rw [← hv]
  exact hx j hj

theorem clash_first {m L x y z w : ℕ} (hm : 16≤m)
    (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (h1 : SFAWindow L x y) (h2 : SFAWindow L z w)
    (h : (y-x)%3^m=(w-z)%3^m) (hne : ¬(x=z ∧ y=w)) :
    SFAFirst L (x^2) ∧ SFAFirst L (z^2) ∧
    ¬ MirrorDigits 16 (x^2) ∧ ¬ MirrorDigits 16 (z^2) := by
  have ha : ¬ MirrorDigits 16 (x^2) := fun hh => hne (one_low_six hm hl h1 h2 h hh)
  have hb : ¬ MirrorDigits 16 (z^2) := by
    intro hh
    obtain ⟨h3,h4⟩ := one_low_six hm hl h2 h1 h.symm hh
    exact hne ⟨h3.symm,h4.symm⟩
  exact ⟨window_first h1 (fun hh => ha (fun t ht => hh t (by omega))),
    window_first h2 (fun hh => hb (fun t ht => hh t (by omega))),ha,hb⟩

/-- For fixed length and valuation, a bounded binary integer identifies
the window. Its code need only be evaluated at h-6 factor trits. -/
theorem code_unique {v m L x y z w u r : ℕ} (hm : 16≤m)
    (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (h1 : SFAWindow L x y) (h2 : SFAWindow L z w)
    (hv : 1≤v) (hvl : v+m≤L)
    (hx : x=3^v*u) (hz : z=3^v*r) (hu : ¬3 ∣ u) (hr : ¬3 ∣ r)
    (hX : MirrorDigits L (x^2)) (hZ : MirrorDigits L (z^2))
    (he : code v (y-x) m=code v (w-z) m) : x=z ∧ y=w := by
  have ha := window_path h1 hv hx hu hX (by omega : 0<m) hvl
  have hb := window_path h2 hv hz hr hZ (by omega : 0<m) hvl
  exact one_low_six hm hl h1 h2 (code_injective ha hb he) (fun t ht => hX t (by omega))

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.factor_to_square
#print axioms HalfRuns.Factor.one_low_six
#print axioms HalfRuns.Factor.clash_first
#print axioms HalfRuns.Factor.code_unique
