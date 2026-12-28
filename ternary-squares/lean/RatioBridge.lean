import RatioGeom
import RatioTable

namespace HalfRuns
namespace Factor

/-- A collision at precision m gives a rational slope at precision 16.
The depth is fixed independently of the word length. -/
theorem compare_slope {m L x y z w : ℕ} (hm : 16≤m)
    (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (h1 : SFAWindow L x y) (h2 : SFAWindow L z w)
    (h : (y-x)%3^m=(w-z)%3^m) (hlt : y-x<w-z) (hw : MirrorDigits 16 (z^2)) :
    False := by
  let U := y-x
  let V := w-z
  obtain ⟨hu,hy,_,hu3⟩ := positive_gap (by omega) h1
  obtain ⟨_,hw',hz,_⟩ := positive_gap (by omega) h2
  have hU : 2*x<5*U := (gap_ratio (by omega) h1).1
  have hV : 5*V<3*z := (gap_ratio (by omega) h2).2
  have heq : 2*U^2+1+4*U*x=2*V^2+1+4*V*z :=
    (window_identity h1).trans (window_identity h2).symm
  have hD : 0<V-U := Nat.sub_pos_of_lt hlt
  have hV' : V=U+(V-U) := (Nat.add_sub_of_le hlt.le).symm
  obtain ⟨_,ha,hb⟩ := difference hu hD hy hw' hV' heq
  have hc := diff_ratio hu hD hV' hU hV ha hb
  obtain ⟨s,hms,hs,hs'⟩ := largest_step hlt h
  obtain ⟨d,e,hd,he,hd2,he3,ht⟩ :=
    extract_steps hu3 hz (by omega) hs (gap_parity h1 h2) hlt ha
  let M := 3^s
  have hM : 0<M := by dsimp [M]; positivity
  have hd3 : ¬3 ∣ d := by
    intro h3
    apply hs'
    rw [hd,pow_succ]
    exact mul_dvd_mul_left _ h3
  have hsiz := normalized_size hl h1 h2 hms he
  have hlow : 2*e<5*d := by
    apply lt_of_mul_lt_mul_left _ hM.le
    have h3 := hc.1
    rw [hd,he] at h3
    dsimp [M]
    nlinarith only [h3]
  have hhigh : 5*d<3*e := by
    apply lt_of_mul_lt_mul_left _ hM.le
    have h3 := hc.2
    rw [hd,he] at h3
    dsimp [M]
    nlinarith only [h3]
  have hstep : V=U+M*d := hV'.trans (congrArg (U+·) hd)
  have hh : 2*e*V=2*d*z+M*(d*(d+2*e)) := by
    rw [hstep]
    change 2*U*e=d*(M*d+2*z) at ht
    linear_combination ht
  have hmod : 2*e*V ≡ 2*d*z [MOD 3^16] := by
    have hp : 3^16 ∣ M := pow_dvd_pow 3 (by omega : 16≤s)
    rw [hh]
    have hq : M*(d*(d+2*e)) ≡ 0 [MOD 3^16] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp _)
    simpa using hq.add_left (2*d*z)
  have hn := ratio_no_hit h2 (by omega) hmod hd3 he3 hw
  have hd' := slope_exception hd3 hd2 he3 (by omega) (by omega) hlow hhigh hn
  have hh2 : 2*(U+M*d)*e+d^2*M=2*d*x := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [hd,he] at hb
    rw [← hstep]
    change 2*V*(M*e)+(M*d)^2=2*(M*d)*x at hb
    linear_combination hb
  exact rule_exception hU hsiz hM hh2 hd'

/-- Low h-6 factor trits suffice. No restriction on orders or valuation;
of the square trits only the lowest 16 in each window are used. -/
theorem unique_six {m L x y z w : ℕ} (hm : 16≤m)
    (hl : L=2*(m+6) ∨ L=2*(m+6)+1)
    (h1 : SFAWindow L x y) (h2 : SFAWindow L z w)
    (h : (y-x)%3^m=(w-z)%3^m)
    (hx : MirrorDigits 16 (x^2)) (hz : MirrorDigits 16 (z^2)) :
    x=z ∧ y=w := by
  have he : y-x=w-z := by
    rcases lt_trichotomy (y-x) (w-z) with ha|ha|ha
    · exact False.elim (compare_slope hm hl h1 h2 h ha hz)
    · exact ha
    · exact False.elim (compare_slope hm hl h2 h1 h.symm ha hx)
  have hp := (positive_gap (by omega) h1).1
  have ha := window_identity h1
  have hb := window_identity h2
  rw [← he] at hb
  have hxe := Nat.eq_of_mul_eq_mul_left (by omega : 0<4*(y-x))
    (show 4*(y-x)*x=4*(y-x)*z by omega)
  exact ⟨hxe,by omega⟩

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.compare_slope
#print axioms HalfRuns.Factor.unique_six
