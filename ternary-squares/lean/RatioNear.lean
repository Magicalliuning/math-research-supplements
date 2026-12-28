import TernaryWindow
import Mathlib.Data.Fintype.Pigeonhole

namespace HalfRuns
/-!
An elementary approximation lemma for two independent powers.
The only boxes are natural-number quotients.
-/
namespace Tune

theorem same_box {M X Y Z W : ℕ} (hy : 0<Y) (hw : 0<W) (hz : W≤Z)
    (he : M*X/Y=M*Z/W) : M*(X*W)<(M+1)*(Z*Y) := by
  have h1 := (Nat.div_lt_iff_lt_mul hy).mp (by omega : M*X/Y<M*Z/W+1)
  have h2 := Nat.div_mul_le_self (M*Z) W
  have h3 := Nat.mul_lt_mul_of_pos_right h1 hw
  have h4 := Nat.mul_le_mul_right Y h2
  have h5 := Nat.mul_le_mul_right Y hz
  nlinarith only [h3,h4,h5]

theorem near_pair {a b M : ℕ} (ha : 1<a) (hb : 1<b) (hm : 0<M)
    (hc : a.Coprime b) :
    ∃ i j : ℕ, a^i≠b^j ∧ M*a^i<(M+1)*b^j ∧ M*b^j<(M+1)*a^i := by
  let f := fun n : ℕ => Nat.log b (a^n)
  have hlo (n : ℕ) : b^(f n)≤a^n := Nat.pow_log_le_self b (by positivity)
  have hhi (n : ℕ) : a^n<b^(f n)*b := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hb _
  let bucket : ℕ → Fin (M*b) := fun n =>
    ⟨M*a^n/b^(f n),(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      have hh := Nat.mul_lt_mul_of_pos_left (hhi n) hm
      nlinarith only [hh])⟩
  obtain ⟨m,n,hmn,he⟩ : ∃ m n : ℕ, m<n ∧ bucket m=bucket n := by
    obtain ⟨i,j,hneq,he⟩ := Finite.exists_ne_map_eq_of_infinite bucket
    rcases lt_or_gt_of_ne hneq with hj|hj
    · exact ⟨i,j,hj,he⟩
    exact ⟨j,i,hj,he.symm⟩
  have ht : f m≤f n := Nat.log_mono_right (Nat.pow_le_pow_right (by omega : 0<a) hmn.le)
  let i := n-m
  let j := f n-f m
  have hi : a^n=a^m*a^i := by rw [← pow_add,Nat.add_sub_of_le hmn.le]
  have hj : b^(f n)=b^(f m)*b^j := by rw [← pow_add,Nat.add_sub_of_le ht]
  have hh : M*a^m/b^(f m)=M*a^n/b^(f n) := congrArg Fin.val he
  have h1 := same_box (by positivity) (by positivity) (hlo m) hh.symm
  have h2 := same_box (by positivity) (by positivity) (hlo n) hh
  rw [hi,hj] at h1 h2
  refine ⟨i,j,?_,?_,?_⟩
  · intro h
    have h3 := (hc.pow i j).eq_one_of_dvd (show a^i ∣ b^j by rw [h])
    have h4 : 1<a^i := Nat.one_lt_pow (by dsimp [i];omega) ha
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=a^m*b^(f m))
    nlinarith only [h1]
  · apply Nat.lt_of_mul_lt_mul_left (a:=a^m*b^(f m))
    nlinarith only [h2]

theorem growth_linear {P Q : ℕ} (h : Q<P) (n : ℕ) :
    (Q+n)*Q^n≤Q*P^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_right P ih
    have h2 := Nat.mul_le_mul_left ((Q+n)*Q^n) (show Q+1≤P by omega)
    have h3 := Nat.mul_le_mul_right (Q^n) (show Q≤Q+n by omega)
    rw [pow_succ,pow_succ]
    nlinarith only [h1,h2,h3]

theorem crossing {P Q A B L U : ℕ} (hq : 0<Q) (h : Q<P) (ha : 0<A) (hab : A≤B)
    (hs : L*P<U*Q) :
    ∃ k : ℕ, B*Q^k<A*P^k ∧ L*(A*P^k)<U*(B*Q^k) := by
  have hex : ∃ k : ℕ, B*Q^k<A*P^k := by
    let t := Q*B
    have h1 := growth_linear h t
    have h2 := Nat.mul_lt_mul_of_pos_right (show t<Q+t by omega) (show 0<Q^t by positivity)
    have h3 := Nat.mul_le_mul_right (Q*P^t) (show 1≤A by omega)
    refine ⟨t,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    dsimp [t] at *
    nlinarith only [h1,h2,h3]
  have hi := Nat.find_spec hex
  have hn : Nat.find hex≠0 := by
    intro he
    rw [he,pow_zero,pow_zero,mul_one,mul_one] at hi
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have ht := Nat.find_min hex (by omega : k<Nat.find hex)
  have h1 := Nat.mul_le_mul_right (L*P) (le_of_not_gt ht)
  have hb : 0<B := by omega
  have h2 := Nat.mul_lt_mul_of_pos_left hs (show 0<B*Q^k by positivity)
  refine ⟨Nat.find hex,hi,?_⟩
  rw [hk,pow_succ,pow_succ]
  nlinarith only [h1,h2]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.same_box
#print axioms HalfRuns.Tune.near_pair
#print axioms HalfRuns.Tune.growth_linear
#print axioms HalfRuns.Tune.crossing
