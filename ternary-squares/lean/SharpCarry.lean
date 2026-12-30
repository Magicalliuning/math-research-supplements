import ThreeBlock

namespace HalfRuns
namespace Sharp
open Tail

/-- Both signs lead to a common three-valued carry, with the second
block complemented in the plus case. -/
theorem small_carry {T A B C c q : ℤ} (ht : 1<T)
    (ha : 2≤A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hc : 0≤C) (hc' : 2*C<T)
    (h : c=A+C-2*B+T*q) (hl : 0≤c) (hu : c≤2) :
    q=0 ∧ c=A+C-2*B := by
  have hq : q=0 := by
    rcases lt_trichotomy q 0 with he|he|he
    · have h1 := mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (show 0≤T by omega)
      omega
    · exact he
    · have h1 := mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤T by omega)
      omega
  rw [hq,mul_zero,add_zero] at h
  exact ⟨hq,h⟩

theorem minus_carry {T A B K c : ℤ} (ht : 1<T)
    (ha : 0≤A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hk : 0<K) (hu : K<2*T^2) (he : K=A+T*(B-2*A)+T^2*c) :
    0≤c ∧ c≤2 ∧ (c=0 → A≠B) := by
  have hp : 0≤T := by omega
  have h1 := mul_le_mul_of_nonneg_left ha'.le hp
  have h2 := mul_le_mul_of_nonneg_left hb'.le hp
  have h3 := mul_nonneg hp ha
  have h4 := mul_nonneg hp hb
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    have hx := mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (sq_nonneg T)
    nlinarith only [he,h2,h3,ht,hk,hx,ha']
  · by_contra! hh
    have hx := mul_le_mul_of_nonneg_left (show 3≤c by omega) (sq_nonneg T)
    nlinarith only [he,h1,h4,ha,hu,hx]
  · rintro h rfl
    rw [h] at he
    nlinarith only [he,hk,mul_le_mul_of_nonneg_right ht.le ha]

theorem plus_carry {T A B J K c : ℤ} (ht : 1<T)
    (ha : 0≤A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T) (hj : 2*J+2*B+1=T)
    (hk : 0<K) (hu : K<2*T^2) (he : K=A+T*(B+2*A)+T^2*(c-1)) :
    0≤c ∧ c≤2 ∧ (c=0 → A≠J) := by
  have hp : 0≤T := by omega
  have h1 := mul_le_mul_of_nonneg_left ha'.le hp
  have h2 := mul_le_mul_of_nonneg_left hb'.le hp
  have h3 := mul_nonneg hp ha
  have h4 := mul_nonneg hp hb
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    have hx := mul_le_mul_of_nonneg_left (show c-1≤ -2 by omega) (sq_nonneg T)
    nlinarith only [he,h1,h2,hk,hx,ha',ht]
  · by_contra! hh
    have hx := mul_le_mul_of_nonneg_left (show 2≤c-1 by omega) (sq_nonneg T)
    nlinarith only [he,h4,h3,ha,hu,hx]
  · rintro h hJ
    rw [← hJ] at hj
    rw [h] at he
    have h5 : B+2*A+1≤T := by omega
    nlinarith only [he,hk,ha',ht,mul_le_mul_of_nonneg_left h5 hp]

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.small_carry
#print axioms HalfRuns.Sharp.minus_carry
#print axioms HalfRuns.Sharp.plus_carry
