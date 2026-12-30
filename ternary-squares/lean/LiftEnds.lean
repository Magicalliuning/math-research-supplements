import SignFree
import TowerGrowth

namespace HalfRuns
namespace Grow
theorem root_exact {n D E A B x z : ℕ} (sp : Split (3^n) A B)
    (hx : E=D+2*x) (hz : E*B=D*A+2*z) :
    z ≡ x [MOD 3^n] := by
  let T := (3:ℤ)^n
  have h1 : (A:ℤ) ≡ 1 [ZMOD T] := by
    rw [sp.pval,Nat.cast_pow,Nat.cast_ofNat]
    refine ((p_jet T).of_dvd (dvd_pow_self T (by decide : 3≠0))).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-2-3*T,by ring⟩
  have h2 : (B:ℤ) ≡ 1 [ZMOD T] := by
    rw [sp.qval,Nat.cast_pow,Nat.cast_ofNat]
    refine ((q_jet T).of_dvd (dvd_pow_self T (by decide : 3≠0))).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
  have h3 := (h2.mul_left E).sub (h1.mul_left D)
  have h4 : (E:ℤ)*B=D*A+2*(z:ℤ) := by exact_mod_cast hz
  have h5 : (E:ℤ)*1-(D:ℤ)*1=2*x := by omega
  rw [h4,add_sub_cancel_left,h5] at h3
  have hp : Nat.Coprime (3^n) 2 := (by decide : Nat.Coprime 3 2).pow_left n
  have h6 : z ≡ x [MOD 3^n] := by
    apply Nat.modEq_iff_dvd.mpr
    apply cast_coprime_cancel hp
    push_cast
    rw [mul_sub]
    exact h3.dvd
  exact h6

theorem take_two {a p : ℕ} (hp : 0<p) (h : 27 ∣ p) (ha : a%27=9) :
    (a-2)/p=a/p := by
  have h1 : a%p%27=9 := by rw [Nat.mod_mod_of_dvd _ h,ha]
  have h2 := Nat.mod_add_div a p
  have h3 := Nat.mod_lt a hp
  apply Nat.le_antisymm
  · exact Nat.div_le_div_right (by omega)
  · apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    omega

theorem high_copy {z x n m : ℕ} (hh : m+3≤n)
    (h : z^2/3^(104*n)=x^2-2) (hx : x^2%27=9) :
    z^2/3^(105*n-m)=x^2/3^(n-m) := by
  rw [show 105*n-m=104*n+(n-m) by omega,pow_add,← Nat.div_div_eq_div_mul,h]
  exact take_two (by positivity) (pow_dvd_pow 3 (by omega : 3≤n-m)) hx

/-- An actual even A order pair together with both large full-order signed
denominators. The two internal sites are alternatives, not a count of two. -/
structure Strong (h z w : ℕ) : Prop where
  win : SFAWindow (210*h) z w
  cop : z.Coprime w
  three : 3 ∣ z
  nine : ¬9 ∣ z
  orderD : ExactOrder (210*h) (w-z)
  orderE : ExactOrder (210*h) (w+z)
  sums : UniqueSums (210*h) (z^2)
  signed : ∀ F : ℕ, F=3^(105*h)*z+w ∨ F+w=3^(105*h)*z → SignedStrong h F
  site : z^2/3^(6*h-2)%3=2 ∨ z^2/3^(6*h-1)%3=2
  first : SFAFirst (210*h) (z^2)

/-- Preserve the low root and the leading square digits through a 105-lift.
The signed periods and the new trit violation belong to this same window. -/
theorem lift_ends {h D E x : ℕ} (hh : 3≤h)
    (hs : Seed (2*h) D E) (hx : E=D+2*x) :
    ∃ z w : ℕ, Strong h z w ∧ z ≡ x [MOD 3^(2*h)] ∧
      ∀ m : ℕ, m+3≤2*h → z^2/3^(210*h-m)=x^2/3^(2*h-m) := by
  obtain ⟨A,B,sp⟩ := make_split hs.n2
  have hs2 := hs.next sp
  obtain ⟨z,w,hz,hw,hwin,hc,h3,h9⟩ := hs2.roots
  have hz' : E*B=D*A+2*z := by omega
  have hs9 : x^2%27=9 := by
    have hj := hs.short
    exact short_tail_square (by omega) (by omega)
  have hv : ((w:ℤ)+z)^2 ≡ (E:ℤ)^2*(1-3^(2*h))^2 [ZMOD 3^(3*(2*h))] := by
    have he' : (w:ℤ)+z=(E:ℤ)*B := by exact_mod_cast hw
    rw [he',sp.qval,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_comm 3 (2*h),pow_mul]
    exact ((q_jet (3^(2*h))).pow 2).mul_left _
  have hj := hs.big
  have hl := hs.lo
  have hu := hs.hi
  have hsite := window_embedded (by omega) hs.de (by omega) (by omega) (by omega)
    ⟨x,hx⟩ (by omega) hwin hv
  have ht : 105*(2*h)=210*h := by ring
  have htop := high_exact hs sp hx hz' hs9
  have hlow := root_exact sp hx hz'
  rw [ht] at hs2 hwin hsite
  rw [show 3*(2*h)=6*h by ring] at hsite
  rw [mul_comm 2 h,pow_mul] at sp
  refine ⟨z,w,⟨hwin,hc,h3,h9,?_,?_,no_collision hs2.n2 hwin hc,
    signed_packet hh sp hs2 hz hw,hsite.2.1,hsite.1⟩,hlow,?_⟩
  · rw [show w-z=D*A by omega]
    exact hs2.od
  · rw [hw]
    exact hs2.oe
  · intro m hm
    rw [← ht]
    exact high_copy hm htop hs9

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.root_exact
#print axioms HalfRuns.Grow.take_two
#print axioms HalfRuns.Grow.high_copy
#print axioms HalfRuns.Grow.lift_ends
