import PowerCertificate
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Explicit one-sided separation of a binomial power from every rational
with sufficiently small positive denominator. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {p q a b m k L : ℕ}

lemma positive_integer {z : ℤ} (h : 0 < (z:ℝ)) : (1:ℝ) ≤ z := by
  have h' : 0 < z := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ z by omega)

theorem gap (hq : p+1=q) (hk : m<k) (hL : q+1≤L) (hkL : k≤L)
    (hm : Even m) (hb : 0<b)
    (hc : 2*b*(k+m).choose (2*m+1)<q^(m+1))
    (ha : (a:ℝ)/b ≤ ((p:ℝ)/q)^k) :
    1 < 2*b*(((p:ℝ)/q)^k - a/b)*L^(2*m+2) := by
  let l := k-(m+1)
  have he : l+(m+1)=k := by unfold l;omega
  obtain ⟨A,B,R,hB,hR,hC,hr⟩ := odd_form hq hL he hkL hm
  have hq' : 0<q := by omega
  have hf : (2:ℝ)*b*R < (q:ℝ)^k := by
    have h : 2*b*R < q^k := by
      calc
        _ ≤ 2*b*(q^l*(k+m).choose (2*m+1)) := Nat.mul_le_mul_left _ hC
        _ = q^l*(2*b*(k+m).choose (2*m+1)) := by ring
        _ < q^l*q^(m+1) := Nat.mul_lt_mul_of_pos_left hc (pow_pos hq' _)
        _ = q^k := by rw [← pow_add,he]
    exact_mod_cast h
  have hr' : (R:ℝ)=(q:ℝ)^k*A-(p:ℝ)^k*B := by exact_mod_cast hr
  have hi : (R:ℝ)/q^k=(A:ℝ)-((p:ℝ)/q)^k*B := by
    rw [hr',div_pow]
    field_simp
  let z : ℤ := (b:ℤ)*A-a*B
  have hz : (z:ℝ) = b*((R:ℝ)/q^k) + b*(((p:ℝ)/q)^k - a/b)*B := by
    rw [hi]
    unfold z
    push_cast
    field_simp
    ring
  have hz' : (1:ℝ) ≤ z := by
    apply positive_integer
    rw [hz]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) (by positivity))
  have ht : 2*((b:ℝ)*(R/q^k))<1 := by
    rw [← mul_assoc,← mul_div_assoc,div_lt_one (by positivity)]
    exact hf
  have hle : (B:ℝ)≤(L:ℝ)^(2*m+2) := by exact_mod_cast hB
  have hu := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (by positivity : (0:ℝ)≤b) (sub_nonneg.mpr ha))
  linarith only [hz,hz',ht,hu]

theorem half_gap (hq : p+1=q) (hk : m<k) (hL : q+1≤L) (hkL : k≤L)
    (hm : Even m) (hc : 4*(k+m).choose (2*m+1)<q^(m+1))
    (ha : 1/2 ≤ ((p:ℝ)/q)^k) :
    1 < 4*(((p:ℝ)/q)^k - 1/2)*L^(2*m+2) := by
  have h := gap (a:=1) (b:=2) hq hk hL hkL hm (by decide) hc (by simpa using ha)
  norm_num at h
  exact h

#print axioms gap
#print axioms half_gap
end OMA.S_half_connected_spanning_subgraphs.PowerTable
