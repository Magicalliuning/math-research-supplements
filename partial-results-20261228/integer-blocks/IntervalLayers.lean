import Flex

/-!
Balanced decompositions of an entire interval and repetitions with a common divisor.
The reduction of repetitions to a smaller row count is from @lania980.
Written with OpenAI Codex.
-/

namespace DenewadePair

theorem nearInterval (K m c : ℕ) (hm : 0<m) (hl : 2*m ≤ K+1)
    (hw : K*(K+1)=2*(m*c)) : Near m c (stretch 1 K) := by
  induction K using Nat.strong_induction_on generalizing c with
  | h K ih =>
    by_cases h0 : K+1=2*m
    · have he : c=K := by
        apply Nat.eq_of_mul_eq_mul_left hm
        rw [h0] at hw
        nlinarith
      have hb := bigFlex (m:=m) (b:=m-1) (r:=K) (s:=0) (by omega) (by omega)
      rw [nil,zero_add,Nat.sub_zero,show 2*(m-1)+1=c by omega] at hb
      exact hb.equal_load
    let r := K-2*m
    have he : K=2*m+r := by unfold r;omega
    obtain ⟨t,ht,hc⟩ := splitWeight hm he hw
    by_cases h : r<m
    · have hp := Flex.finish (j:=r+1) hm (smallFlex h.le) (blankStep h ht)
      rw [join 1 (r+1) r (2*m) K (by omega) (by omega),
        show 0+2*(r+1)+2*m-1+t=c by omega] at hp
      exact hp
    by_cases h' : r<2*m
    · let s := 2*m-r-1
      let b := r-m
      have hE : r+s+1=2*m := by unfold s;omega
      have hb : r=m+b := by unfold b;omega
      obtain ⟨u,hu,hut⟩ := complement hm hE (by omega) ht
      have hp := Flex.finish (j:=r+1) hm (bigFlex hb (show s+b+1=m by omega))
        (blankStep (by omega) hu)
      rw [join 1 (r+1) r (2*m) K (by omega) (by omega),
        show 2*b+1+2*(r+1)+2*m-1+u=c by omega] at hp
      exact hp
    have hshort := ih r (by omega) t (by omega) ht
    have hlong := (pairs hm (r+1)).near
    have res := hshort.add hlong
    rw [join 1 (r+1) r (2*m) K (by omega) (by omega),
      show t+(2*(r+1)+2*m-1)=c by omega] at res
    exact res

theorem repeats {K m c q g M u t : ℕ} (hM : 0<M)
    (hl : 2*M ≤ K+1) (hw : K*(K+1)=2*(M*t))
    (hm : m = g*M) (hq : q = g*u) (hc : c=u*t) :
    Near m c (q • stretch 1 K) := by
  have h := ((nearInterval K M t hM hl hw).horizontal u).vertical g
  rw [← mul_nsmul, mul_comm u g] at h
  rw [hm,hq,hc]
  exact h

def Divisible (m K q : ℕ) : Prop :=
  2 * (m / Nat.gcd m q) ≤ K+1 ∧ m ∣ q * (K*(K+1)/2)

theorem common {K m q : ℕ} (hm : 0<m) (hd : Divisible m K q) :
    ∃ c : ℕ, Near m c (q • stretch 1 K) := by
  let g := Nat.gcd m q
  let M := m/g
  let u := q/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left q hm
  have h1 : m=g*M := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m q)).symm
  have h2 : q=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)).symm
  have hM : 0<M := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m q)) hg
  have hcop : M.Coprime u := Nat.coprime_div_gcd_div_gcd hg
  have hu : M ∣ u*(K*(K+1)/2) := by
    have hh := hd.2
    rw [h1,h2,mul_assoc] at hh
    exact Nat.dvd_of_mul_dvd_mul_left hg hh
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_left hu
  have hev : 2*(K*(K+1)/2)=K*(K+1) := by
    have h := smallValue K
    omega
  exact ⟨u*t,repeats hM hd.1 (by rw [← ht,hev]) h1 h2 rfl⟩

end DenewadePair
