import CrossTrit
import RunPattern
import SharpWords

namespace HalfRuns
namespace Span
open Sharp Cross

theorem part_bits {Z j v a : ℕ} (hz : 3^(j+1) ∣ Z) (hv : v<3^j) (ha : a≤1) :
    (∀ i<j, bit (Z+v+a*3^j) i=bit v i) ∧ bit (Z+v+a*3^j) j=a ∧
    ∀ i : ℕ, j<i → bit (Z+v+a*3^j) i=bit Z i := by
  obtain ⟨z,hz⟩ := hz
  have hp : 0<3^j := by positivity
  have hr : Z+v+a*3^j=v+3^j*(a+3*z) := by rw [hz,pow_succ];ring
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hr,← low_bit hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  · rw [hr,bit,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hv]
    omega
  · intro i hi
    have hs : v+a*3^j<3^(j+1) := by
      have h1 := Nat.mul_le_mul_right (3^j) ha
      rw [pow_succ]
      omega
    have hd : (Z+v+a*3^j)/3^(j+1)=Z/3^(j+1) := by
      have hq : 0<3^(j+1) := by positivity
      rw [add_assoc,add_comm Z,hz,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hs,
        zero_add,Nat.mul_div_cancel_left _ hq]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    unfold bit
    rw [hk,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hd]

theorem all_one {j i : ℕ} (hi : i<j) : bit (3^j/2) i=1 := by
  have hv := ones_eq j
  have h := complement_bit (J:=ones j) (B:=0) (by omega) (legal_zero j).mirror hi
  have hz : bit 0 i=0 := by simp [bit]
  rw [show 3^j/2=ones j by omega]
  omega

theorem unit_bit (i : ℕ) : bit 1 i=one 0 i := by
  by_cases hi : i=0
  · subst i;rfl
  have h1 : 1<3^i := Nat.one_lt_pow hi (by decide)
  rw [bit,Nat.div_eq_of_lt h1,one,if_neg hi]

def start (a i : ℕ) := if i<a then 1 else 0
def after (l i : ℕ) := if 0<i ∧ i≤l then 1 else 0

theorem edges {e A J C j d Z : ℕ} (_he : 2≤e) (p : Pattern e A J C j d Z) :
    ∀ i : ℕ, (bit A i+bit J i)%2=start (j+d) i ∧
      (bit J i+bit C i)%2=after (j-d) i := by
  have hj := p.pos
  have hd := p.which
  have ht : 1<3^j := Nat.one_lt_pow (by omega) (by decide)
  have h1 := part_bits p.low (by omega : 0<3^j) (by omega : d≤1)
  have h2 := part_bits p.low (by omega : 3^j/2<3^j) (by decide : 0≤1)
  have h3 := part_bits p.low ht (by omega : 1-d≤1)
  rw [add_zero,← p.first] at h1
  rw [zero_mul,add_zero,← p.middle] at h2
  rw [← p.last] at h3
  intro i
  rcases lt_trichotomy i j with hi|hi|hi
  · rw [h1.1 i hi,h2.1 i hi,h3.1 i hi,all_one hi,unit_bit]
    have hz : bit 0 i=0 := by simp [bit]
    rw [hz]
    unfold start after one
    split_ifs <;> omega
  · subst i
    rw [h1.2.1,h2.2.1,h3.2.1]
    unfold start after
    split_ifs <;> omega
  · rw [h1.2.2 i hi,h2.2.2 i hi,h3.2.2 i hi]
    unfold start after
    split_ifs <;> omega

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.part_bits
#print axioms HalfRuns.Span.all_one
#print axioms HalfRuns.Span.unit_bit
#print axioms HalfRuns.Span.edges
