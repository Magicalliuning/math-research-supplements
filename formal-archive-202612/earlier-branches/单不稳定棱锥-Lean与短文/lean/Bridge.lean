import Table
import Transitions
namespace Pyramid.Kernel

theorem knot_sound (l r tl tu e q w dest : ℤ)
    (hl : 0 < l) (hr : 0 < r) (he : 0 < e)
    (hk : knotOK l r tl tu e q w dest = true) :
    divHi ((q:ℝ)/(D:ℝ)^2) ((l/(D:ℝ))^3) ((r/(D:ℝ))^3) +
      mulHi ((w:ℝ)/(D*(e:ℝ))) (tl/(D:ℝ)) (tu/(D:ℝ)) ≤ (dest:ℝ)/D := by
  have hD : (0:ℝ) < D := by norm_num [D]
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hq : (0 ≤ (q:ℝ)/(D:ℝ)^2) ↔ 0 ≤ q := by
    rw [le_div_iff₀ (by positivity), zero_mul]
    norm_cast
  have hw : (0 ≤ (w:ℝ)/(D*(e:ℝ))) ↔ 0 ≤ w := by
    rw [le_div_iff₀ (by positivity), zero_mul]
    norm_cast
  let u := if 0 ≤ q then l else r
  let t := if 0 ≤ w then tu else tl
  have hu : (0:ℝ) < u := by
    have hi : 0 < u := by unfold u; split <;> assumption
    exact_mod_cast hi
  have hu' : (if 0 ≤ q then ((l:ℝ)/D)^3 else ((r:ℝ)/D)^3) = ((u:ℝ)/D)^3 := by
    unfold u; split <;> simp [*]
  have ht' : (if 0 ≤ w then (tu:ℝ)/D else (tl:ℝ)/D) = (t:ℝ)/D := by
    unfold t; split <;> simp [*]
  unfold divHi mulHi
  simp only [hq,hw,hu',ht']
  have k : q*(D*D*D)*e+w*t*(u*u*u) ≤ dest*D*e*(u*u*u) := of_decide_eq_true hk
  have km : (q:ℝ)*(D*D*(D:ℝ))*e+(w:ℝ)*t*(u*u*(u:ℝ)) ≤ (dest:ℝ)*D*e*(u*u*(u:ℝ)) :=
    by exact_mod_cast k
  field_simp
  linarith only [km]

theorem terminal_sound (p q Z S : ℤ) (F : Line) (z s : ℝ)
    (h0 : F.atZ 0 ≤ (p:ℝ)/D) (h1 : F.atZ 1 ≤ (q:ℝ)/D)
    (hz : 0 ≤ z) (hz' : z ≤ (Z:ℝ)/D) (hZ : Z ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ (S:ℝ)/D)
    (hc : 20*((p*(D-Z)+q*Z)*D+3*Z*Z*S) ≤ -cube D) :
    F.atZ z + 3*z^2*s ≤ -(1/20) := by
  have hD : (0:ℝ) < D := by norm_num [D]
  have he : (Z:ℝ)/D ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hZ)
  have hp := chord F 0 1 _ _ ((Z:ℝ)/D) ((Z:ℝ)/D) h0 h1 (hz.trans hz') he (by simp)
  have hm : (20:ℝ)*(((p:ℝ)*(D-(Z:ℝ))+(q:ℝ)*Z)*D+3*(Z:ℝ)*Z*S) ≤ -((D:ℝ)*D*D) := by
    unfold cube at hc; exact_mod_cast hc
  apply (end_step F _ _ _ _ _ hz hz' hs hs' hp).trans
  field_simp
  linarith only [hm]

#print axioms knot_sound
#print axioms terminal_sound
end Pyramid.Kernel
