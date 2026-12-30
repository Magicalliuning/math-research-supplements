import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite ternary orbits for squares of odd divisors of 3^t + 1.
Liuning Peng (@Magicalliuning), with OpenAI Codex. -/
namespace OddOrbit

def point (M a i : ℕ) := 3^i*a%M

theorem mul_sum {D t : ℕ} (h : D ∣ 3^t+1) (i a : ℕ) :
    D^2 ∣ point (D^2) a i + 2*point (D^2) a (i+t) + point (D^2) a (i+t+t) := by
  let M := D^2
  have hn : point M a i + 2*point M a (i+t) + point M a (i+t+t) ≡
      3^i*a + 2*(3^(i+t)*a) + 3^(i+t+t)*a [MOD M] := by
    exact ((Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left _)).add (Nat.mod_modEq _ _)
  rw [show 3^i*a + 2*(3^(i+t)*a) + 3^(i+t+t)*a = (3^t+1)^2 * (3^i*a) by
    rw [pow_add,pow_add]; ring] at hn
  exact Nat.modEq_zero_iff_dvd.mp (hn.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _)))

theorem stride {D t : ℕ} (h : D ∣ 3^t+1) (a : ℕ) :
    point (D^2) a (0+t+t) ≡ point (D^2) a 0 [MOD D] := by
  have hh : 3^t*3^t ≡ 1 [MOD D] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3^t))
    rw [show 3^t*3^t+3^t=3^t*(3^t+1) by ring,add_comm 1]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)).trans
      (Nat.modEq_zero_iff_dvd.mpr h).symm
  have hd : D ∣ D^2 := dvd_pow_self _ (by decide)
  unfold point
  rw [zero_add,pow_add,pow_zero,one_mul]
  exact ((Nat.mod_modEq _ _).of_dvd hd).trans
    ((by simpa using hh.mul_right a : 3^t*3^t*a ≡ a [MOD D]).trans
      ((Nat.mod_modEq _ _).of_dvd hd).symm)

theorem central {M A B C : ℕ} (ha : M<2*A ∧ A<M) (hb : M<2*B ∧ B<M)
    (hc : M<2*C ∧ C<M) (h : M ∣ A+2*B+C) : A+2*B+C=3*M := by
  obtain ⟨k,hk⟩ := h
  have hl : 2<k := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  have hu : k<4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  rw [hk,show k=3 by omega,mul_comm]

theorem next (M a i : ℕ) : point M a (i+1) = 3*point M a i % M := by
  unfold point
  rw [pow_succ',mul_assoc,Nat.mul_mod_mod]

theorem two_cases {M A B : ℕ} (ha : M<2*A ∧ A<M) (he : B=3*A%M) :
    B+M=3*A ∨ B+2*M=3*A := by
  let k := 3*A/M
  have hk : B+M*k=3*A := by rw [he];exact Nat.mod_add_div _ _
  have hu : k<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr (by omega)
  have hl : 1≤k := (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr (by omega)
  rcases (by omega : k=1 ∨ k=2) with h|h <;> rw [h] at hk <;> omega

/-- Both paired differences are odd. The two ternary steps therefore
subtract the same multiple of the modulus. -/
theorem propagate {M A B C D : ℕ} (hm : M%2=1) (ha : M<2*A ∧ A<M)
    (hb : M<2*B ∧ B<M) (hc : C=3*A%M) (hd : D=3*B%M)
    (h1 : (A+B)%2=1) (h2 : (C+D)%2=1) :
    C + 3*B = D + 3*A := by
  have := two_cases ha hc
  have := two_cases hb hd
  omega

theorem escape {D t r a : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1)
    (hr : D≤2*3^r) (h : ∀ i≤r+t+t, D^2<2*point (D^2) a i) : False := by
  let M := D^2
  let p := point M a
  have hm : M%2=1 := by unfold M;rw [Nat.pow_mod,hd]
  have h0 : 0<D := by omega
  have hh (i : ℕ) (hi : i≤r+t+t) : M<2*p i ∧ p i<M :=
    ⟨h i hi,Nat.mod_lt _ (by unfold M;positivity)⟩
  have ho (i : ℕ) (hi : i≤r) : (p i+p (i+t+t))%2=1 := by
    have hs : p i + 2*p (i+t) + p (i+t+t)=3*M :=
      central (hh i (by omega)) (hh (i+t) (by omega)) (hh (i+t+t) (by omega)) (mul_sum ht i a)
    omega
  have follow (i : ℕ) (hi : i≤r) : p i + 3^i*p (0+t+t) = p (i+t+t)+3^i*p 0 := by
    induction i with
    | zero => simp [add_comm]
    | succ i ih =>
      have hf : p (i+1) + 3*p (i+t+t) = p (i+1+t+t) + 3*p i := by
        apply propagate hm (hh _ (by omega)) (hh _ (by omega)) (next M a i) _ (ho i (by omega)) (ho _ hi)
        rw [show i+1+t+t=i+t+t+1 by omega]
        exact next M a _
      rw [pow_succ]
      linarith only [hf,ih (by omega)]
  have he : p (0+t+t) ≡ p 0 [MOD D] := stride ht a
  have hn := ho 0 (by omega)
  have hf := follow r le_rfl
  have ha := hh r (by omega)
  have hb := hh (r+t+t) le_rfl
  have hg : M ≤ 2*(3^r*D) := by
    unfold M
    linarith only [Nat.mul_le_mul_right D hr]
  have diff (x y : ℕ) (hxy : x<y) (hm : y ≡ x [MOD D]) : x+D ≤ y := by
    have hv : D ∣ y-x := Nat.modEq_iff_dvd' hxy.le |>.mp hm.symm
    have := Nat.le_of_dvd (by omega : 0<y-x) hv
    omega
  rcases lt_trichotomy (p 0) (p (0+t+t)) with hl|hl|hl
  · linarith only [hg,hf,ha.1,hb.2,Nat.mul_le_mul_left (3^r) (diff _ _ hl he)]
  · omega
  · linarith only [hg,hf,hb.1,ha.2,Nat.mul_le_mul_left (3^r) (diff _ _ hl he.symm)]

end OddOrbit
