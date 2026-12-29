import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
Equal substrings in an even ternary square with a rational half-length expression.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/
namespace HalfRepeat

/-- The two halves of the square use the same denominator. -/
structure Data (n X : ℕ) (D a b : ℤ) : Prop where
  pos : 0<D
  small : 0<b ∧ b<D
  norm : 2*(b^2-a^2)=D^2
  square : D^2*X=(a*3^n+b)^2
  unit : ¬3∣D
  low : 3∣b

def Legal (n X : ℕ) : Prop := ∀ i<n, X/3^i%3≤1
def chunk (X i r : ℕ) := X/3^i%3^r

theorem cancel {Q v : ℤ} {j : ℕ} (h : ¬3∣Q) (hv : Q∣3^j*v) : Q∣v := by
  have hn : ¬3∣Q.natAbs := by
    intro ht
    exact h (Int.natAbs_dvd_natAbs.mp (by simpa using ht))
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right j
  have hr : Q.natAbs ∣ 3^j*v.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hv
  exact Int.natAbs_dvd_natAbs.mp (hc.dvd_of_dvd_mul_left hr)

theorem unit_sq {D : ℤ} (h : ¬3∣D) : ¬3∣D^2 := by
  intro hv
  have hd : 3∣D.natAbs^2 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hv
  exact h (Int.natAbs_dvd_natAbs.mp (by simpa using Nat.prime_three.dvd_of_dvd_pow hd))

theorem pow8 (i : ℕ) : (3:ℤ)^i%8=1 ∨ (3:ℤ)^i%8=3 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ];omega

theorem sq4 (a : ℤ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [sq,Int.mul_emod]
  have := Int.emod_nonneg a (by decide : (4:ℤ)≠0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ)<4)
  interval_cases a%4 <;> decide

theorem sq8 {a : ℤ} (h : ¬2∣a) : a^2%8=1 := by
  rw [sq,Int.mul_emod]
  have : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases this with h1|h1|h1|h1 <;> rw [h1] <;> decide

theorem descend {D a b : ℤ} (hd : 0<D) (hn : 2*(b^2-a^2)=D^2)
    (i : ℕ) (hh : D^2 ∣ (3:ℤ)^i*a^2+b^2) :
    ∃ E u v : ℤ, 0<E ∧ E<D ∧ 2*(v^2-u^2)=E^2 ∧ E^2∣(3:ℤ)^i*u^2+v^2 := by
  have h4 := sq4 D
  have h1 := sq4 a
  have h2 := sq4 b
  have ha : 2∣D := by
    by_contra h
    have := sq8 h
    omega
  obtain ⟨d,rfl⟩ := ha
  have he : b^2-a^2=2*d^2 := by linarith only [hn]
  have he2 : 2∣d := by
    by_contra h
    have := sq8 h
    omega
  obtain ⟨E,hE⟩ := he2
  have hu : 2∣a := by
    by_contra h
    obtain ⟨k,hk⟩ := hh
    have ht : 8 ∣ ((3:ℤ)^i+1)*a^2 := by
      rw [hE] at hk hn
      exact ⟨2*E^2*k-E^2,by linarith only [hk,hn]⟩
    have hmod := Int.emod_eq_zero_of_dvd ht
    rw [Int.mul_emod, sq8 h,mul_one,Int.emod_emod] at hmod
    have := pow8 i
    omega
  have hv : 2∣b := by
    by_contra h
    have hf := sq8 h
    have hg := dvd_pow hu (by decide : 2≠0)
    omega
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨k,hk⟩ := hh
  exact ⟨d,u,v,by omega,by omega,by linarith only [hn],k,by linarith only [hk]⟩

theorem cross_impossible {D a b : ℤ} (hd : 0<D) (hn : 2*(b^2-a^2)=D^2)
    (i : ℕ) (hh : D^2 ∣ (3:ℤ)^i*a^2+b^2) : False := by
  suffices aux : ∀ m : ℕ, ∀ d A B : ℤ, 0<d → d≤m → 2*(B^2-A^2)=d^2 →
      d^2∣(3:ℤ)^i*A^2+B^2 → False by
    exact aux D.toNat D a b hd (by omega) hn hh
  intro m
  induction m with
  | zero => intro d A B hp hh;omega
  | succ m ih =>
    intro d A B hp hle hn hh
    obtain ⟨E,u,v,hE,hlt,h1,h2⟩ := descend hp hn i hh
    exact ih E u v hE (by omega) h1 h2

end HalfRepeat
