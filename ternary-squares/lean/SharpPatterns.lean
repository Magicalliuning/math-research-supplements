import SharpWords

namespace HalfRuns
namespace Sharp

/-- The entire extremal word is specified by the blocks.
The low nonzero trit is at e. -/
structure Extremal (t e A B C D : ℕ) : Prop where
  word : Legal (3*t+1) (pack t A B C D)
  low : pack t A B C D%3^(e+1)=3^e

theorem pattern_minus {t e : ℕ} (he : 2≤e) (ht : e<t) :
    ∃ A B C : ℕ, Extremal t e A B C 1 ∧ 2*A+3^e=3^t ∧
      2*B+3^e+1=2*A ∧ C+3^e=A+1 ∧ 3 ∣ A := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show e+1≤t from ht)
  let U := 3^(e+1)*ones k
  let A := 3^e+U
  let B := ones e+U
  let C := 1+U
  have ha : Legal t A := by
    rw [hk]
    exact (legal_power (by omega : e<e+1)).join (legal_ones k)
  have hb : Legal t B := by
    rw [hk]
    exact ((legal_ones e).pad (by omega : e≤e+1)).join (legal_ones k)
  have hc : Legal t C := by
    rw [hk]
    exact (legal_one (by omega : 0<e+1)).join (legal_ones k)
  have hU : 3^(e+1) ∣ U := dvd_mul_right _ _
  have hA : A%3^(e+1)=3^e := by
    have h1 := Nat.pow_lt_pow_right (by decide : 1<3) (by omega : e<e+1)
    dsimp [A,U]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]
  have h2 : 2*U+3^(e+1)=3^t := by
    rw [hk,pow_add 3 (e+1)]
    dsimp [U]
    have h3 := congrArg (fun z => 3^(e+1)*z) (ones_eq k)
    nlinarith only [h3]
  rw [pow_succ] at h2
  have h3 := ones_eq e
  have h4 := dvd_pow_self 3 (by omega : e≠0)
  refine ⟨A,B,C,⟨legal_pack ha hb hc (by decide),pack_low ht hA⟩,?_,?_,?_,?_⟩
  · dsimp [A];omega
  · dsimp [A,B];omega
  · dsimp [A,C];omega
  · exact dvd_add h4 ((dvd_pow_self _ (by omega : e+1≠0)).trans hU)

theorem pattern_plus {t e : ℕ} (he : 2≤e) (ht : e<t) :
    ∃ A B C : ℕ, Extremal t e A B C 0 ∧ A=3^e ∧
      6*B+7*A=3*3^t ∧ 3*C=4*A+3 ∧ 9 ∣ A := by
  let R := 3^e
  let S := 3^(e-1)
  let J := ones (e-1)+R
  let C := 1+S+R
  have hR : R=S*3 := by unfold R S;rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have ha : Legal t R := legal_power ht
  have hj : Legal t J := by
    have h := ((legal_ones (e-1)).pad (by omega : e-1≤e)).join (legal_one (by decide : 0<1))
    simpa only [mul_one] using h.pad ht
  have hc : Legal t C := by
    have h1 := (legal_one (by omega : 0<e-1)).join (legal_one (by decide : 0<1))
    rw [Nat.sub_add_cancel (by omega : 1≤e),mul_one] at h1
    have h2 := h1.join (legal_one (by decide : 0<1))
    simpa only [mul_one] using h2.pad ht
  let B := ones t-J
  have hj' := hj.small
  have h1 := ones_eq t
  have h2 := ones_eq (e-1)
  have h3 : 2*B+2*J+1=3^t := by dsimp [B];omega
  have hb : Legal t B := ⟨by omega,complement hj.mirror h3⟩
  have h4 : R%3^(e+1)=3^e := Nat.mod_eq_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<3) (by omega : e<e+1))
  refine ⟨R,B,C,⟨legal_pack ha hb hc (by decide),pack_low ht h4⟩,rfl,?_,?_,pow_dvd_pow 3 he⟩
  · change 2*ones (e-1)+1=S at h2
    dsimp [J] at h3
    omega
  · dsimp [C];omega

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.pattern_minus
#print axioms HalfRuns.Sharp.pattern_plus
