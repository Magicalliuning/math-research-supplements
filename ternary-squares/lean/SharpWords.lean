import SharpFace
import FreeDigits

namespace HalfRuns
namespace Sharp

def ones (n : ℕ) := 3^n/2

theorem ones_eq (n : ℕ) : 2*ones n+1=3^n := by
  have h : 3^n%2=1 := by rw [Nat.pow_mod];norm_num
  unfold ones
  omega

structure Legal (n x : ℕ) : Prop where
  fit : x<3^n
  mirror : MirrorDigits n x

theorem Legal.small {n x : ℕ} (h : Legal n x) : 2*x<3^n := by
  have hv := h.mirror n le_rfl
  rwa [Nat.mod_eq_of_lt h.fit] at hv

theorem legal_zero (n : ℕ) : Legal n 0 := by
  refine ⟨by positivity,?_⟩
  intro i _
  simp only [Nat.zero_mod,mul_zero]
  positivity

theorem legal_one {n : ℕ} (hn : 0<n) : Legal n 1 := by
  refine ⟨Nat.one_lt_pow hn.ne' (by decide),?_⟩
  intro i _
  by_cases h : i=0
  · subst i;decide
  have hi : 3≤3^i := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤i)
  rw [Nat.mod_eq_of_lt (by omega : 1<3^i)]
  omega

theorem legal_ones (n : ℕ) : Legal n (ones n) := by
  have hh := ones_eq n
  exact ⟨by omega,complement (legal_zero n).mirror (by omega)⟩

theorem Legal.join {m n B C : ℕ} (h : Legal n C) (g : Legal m B) :
    Legal (n+m) (C+3^n*B) := by
  refine ⟨?_,Tune.join_legal g.mirror h.mirror h.fit⟩
  have h1 := Nat.mul_le_mul_left (3^n) (show B+1≤3^m from g.fit)
  have h2 := h.fit
  rw [pow_add]
  rw [mul_add,mul_one] at h1
  omega

theorem Legal.pad {n x m : ℕ} (h : Legal n x) (hm : n≤m) : Legal m x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  simpa only [mul_zero,add_zero] using h.join (legal_zero k)

theorem legal_power {n m : ℕ} (hm : n<m) : Legal m (3^n) := by
  have h0 : Legal (n+1) (3^n) := by
    simpa only [zero_add,mul_one] using (legal_zero n).join (legal_one (by decide : 0<1))
  exact h0.pad hm

def pack (t A B C D : ℕ) := A+3^t*B+(3^t)^2*C+(3^t)^3*D

theorem legal_pack {t A B C D : ℕ} (hA : Legal t A) (hB : Legal t B) (hC : Legal t C)
    (hD : D≤1) : Legal (3*t+1) (pack t A B C D) := by
  have hd : Legal 1 D := by
    rcases show D=0 ∨ D=1 by omega with rfl|rfl
    · exact legal_zero _
    · exact legal_one (by decide)
  have h := ((hA.join hB).join hC).join hd
  rw [show 3*t+1=t+t+t+1 by omega]
  unfold pack
  rw [pow_add 3 (t+t),pow_add 3 t,← pow_two,← pow_succ] at h
  exact h

theorem pack_low {t e A B C D : ℕ} (ht : e+1≤t) (ha : A%3^(e+1)=3^e) :
    pack t A B C D%3^(e+1)=3^e := by
  have hh : 3^(e+1) ∣ 3^t := pow_dvd_pow _ ht
  have h1 : 3^(e+1) ∣ 3^t*B := dvd_mul_of_dvd_left hh _
  have h2 : 3^(e+1) ∣ (3^t)^2*C :=
    dvd_mul_of_dvd_left (hh.trans (dvd_pow_self _ (by decide))) _
  have h3 : 3^(e+1) ∣ (3^t)^3*D :=
    dvd_mul_of_dvd_left (hh.trans (dvd_pow_self _ (by decide))) _
  unfold pack
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h3,add_zero,Nat.mod_mod,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd h2,add_zero,Nat.mod_mod,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd h1,add_zero,Nat.mod_mod,ha]

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.ones_eq
#print axioms HalfRuns.Sharp.Legal.small
#print axioms HalfRuns.Sharp.legal_zero
#print axioms HalfRuns.Sharp.legal_one
#print axioms HalfRuns.Sharp.legal_ones
#print axioms HalfRuns.Sharp.Legal.join
#print axioms HalfRuns.Sharp.Legal.pad
#print axioms HalfRuns.Sharp.legal_power
#print axioms HalfRuns.Sharp.legal_pack
#print axioms HalfRuns.Sharp.pack_low
