import JointFrame
import JointShape
import JointExpand

namespace HalfRuns
namespace Joint

def limit (t A : ℕ) :=
  if A≤lead t then A*(3^t+1)^2
  else A*(3^t-1)^2+3^t*(3^t+half t)

def target (t A : ℕ) :=
  if A≤lead t then A
  else A+3^t*half t+(3^t)^2*lead t

theorem limit_lo {t A : ℕ} (ha : A≤lead t) :
    (limit t A:ℤ)=lo (3^t) A := by
  rw [limit,if_pos ha]
  unfold lo
  push_cast
  rfl

theorem limit_hi {t A : ℕ} (ha : lead t<A) :
    (limit t A:ℤ)=hi (3^t) (half t) A := by
  have hp : 1≤3^t := Nat.succ_le_of_lt (by positivity)
  rw [limit,if_neg (not_le_of_gt ha)]
  unfold hi
  rw [Nat.cast_add,Nat.cast_mul A,Nat.cast_pow (3^t-1),Nat.cast_sub hp]
  push_cast
  rfl

theorem zero_min {t X : ℕ} (ht : 2≤t) (ha : X%3^t=0) (h : score t X≤limit t (X%3^t)) :
    limit t (X%3^t)≤score t X ∧ X%3^(3*t)=target t (X%3^t) := by
  rw [ha,limit,if_pos (Nat.zero_le _),zero_mul] at h
  have h1 : minus t X=0 := by unfold score at h;omega
  have ht1 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have ht3 : 3 ∣ 3^t := dvd_pow_self 3 (by omega)
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ 3^t-1)).pow (3*t) 2
  have hd : 3^(3*t) ∣ X := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h1)
  simp only [ha,limit,target,if_pos (Nat.zero_le _),zero_mul]
  exact ⟨Nat.zero_le _,Nat.mod_eq_zero_of_dvd hd⟩

theorem le_lo {t A X : ℕ} (ht : 2≤t) (hh : X≤limit t A) :
    (X:ℤ)≤lo (3^t) A := by
  have hh' : (X:ℤ)≤(limit t A:ℤ) := by exact_mod_cast hh
  rcases le_or_gt A (lead t) with ha|ha
  · rwa [limit_lo ha] at hh'
  · obtain ⟨h1,h2,h3⟩ := scale ht
    rw [limit_hi ha] at hh'
    exact hh'.trans (high_less (T:=(3:ℤ)^t) (m:=(half t:ℤ)) (S:=(lead t:ℤ))
      (A:=(A:ℤ)) (by exact_mod_cast h1) (by omega) (by omega) (by omega)).le

theorem le_hi {t A X : ℕ} (hh : X≤limit t A) (ha : (lead t:ℤ)<A) :
    (X:ℤ)≤hi (3^t) (half t) A := by
  rw [← limit_hi (by omega : lead t<A)]
  exact_mod_cast hh

/-- At fixed low block A, simultaneous small residues force one exact
three-block word. This statement does not use a fourth trit. -/
theorem bound {t X : ℕ} (ht : 2≤t) (hm : MirrorDigits (3*t) X) :
    limit t (X%3^t)≤score t X ∧ (score t X=limit t (X%3^t) → X%3^(3*t)=target t (X%3^t)) := by
  rcases lt_or_ge (limit t (X%3^t)) (score t X) with h|h
  · exact ⟨h.le,by omega⟩
  by_cases ha : X%3^t=0
  · exact ⟨(zero_min ht ha h).1,fun _ => (zero_min ht ha h).2⟩
  have hp : 0<X%3^t := by omega
  obtain ⟨hpx,hpy⟩ := both_pos ht hp
  obtain ⟨A,B,C,he,hA,hB,hC,hw⟩ := three_split hm
  subst A
  obtain ⟨J,f⟩ := make_frame ht hA hB hC hp
  have hj : 2*J+2*B+1=3^t := by
    obtain ⟨h1,_,h2⟩ := scale ht
    have he := f.pair
    omega
  obtain ⟨⟨p,hp'⟩,⟨q,hq'⟩⟩ := frame_values hw hj
  have h1 : minus t X≤limit t (X%3^t) := le_trans (le_max_left _ _) h
  have h2 : plus t X≤limit t (X%3^t) := le_trans (le_max_right _ _) h
  have hh := f.shape (c:=(X%3^t:ℕ)+(C:ℤ)-2*B+3^t*p)
    (d:=(X%3^t:ℕ)+(C:ℤ)-2*J+3^t*q) (p:=p) (q:=q)
    (le_lo ht h1) (le_lo ht h2) (le_hi h1) (le_hi h2) (by omega) (by omega)
    hp' hq' rfl rfl
  rcases hh with ⟨hl,hb,hc,hy⟩|⟨hu,hb,hc,hx⟩
  · have hl' : X%3^t≤lead t := by omega
    rw [← limit_lo hl'] at hy
    refine ⟨le_trans (by omega : limit t (X%3^t)≤plus t X) (le_max_right _ _),?_⟩
    intro _
    rw [hw,show B=0 by omega,show C=0 by omega,target,if_pos hl']
    simp
  · have hu' : lead t<X%3^t := by omega
    rw [← limit_hi hu'] at hx
    refine ⟨le_trans (by omega : limit t (X%3^t)≤minus t X) (le_max_left _ _),?_⟩
    intro _
    rw [hw,show B=half t by omega,show C=lead t by omega,target,if_neg (not_le_of_gt hu')]

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.limit_lo
#print axioms HalfRuns.Joint.limit_hi
#print axioms HalfRuns.Joint.zero_min
#print axioms HalfRuns.Joint.le_lo
#print axioms HalfRuns.Joint.le_hi
#print axioms HalfRuns.Joint.bound
