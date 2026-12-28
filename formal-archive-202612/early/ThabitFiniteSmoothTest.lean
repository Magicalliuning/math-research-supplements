import ThabitSmoothDescent
import ThabitThirdFactor

/-! Certify the finite divisibility checks from the smooth divisor-sum criterion. -/
namespace ThabitFiniteSmoothTest
open ArithmeticFunction
open ThabitArchivedSieve (pow2Mod)
open ThabitSmoothDivisorSums (Smooth)

/-- The product of small primes serves only to accelerate checks of the candidate's compositeness. -/
private def wheel : ℕ := 10711055152984774145388439204684452218480031098601534685707459780149691727980117192087533457205736705

private def misses (a e d : ℕ) : Bool := (a*pow2Mod d 26 e)%d != 1

def check (a e u t : ℕ) : Bool :=
  let d := u*2^t-1
  decide (wheel<d ∧ ¬d.Coprime wheel) || misses a e d

private theorem misses_sound {a e d : ℕ} (pos : 0<a) (hi : e<2^26) (size : 1<d)
    (h : misses a e d=true) : ¬d∣a*2^e-1 := by
  intro dvd
  have eq := (ThabitThirdFactor.pow2Mod_spec d 26 e hi).mul_left a
  have mod := ((Nat.modEq_iff_dvd' (Nat.mul_pos pos (Nat.two_pow_pos e))).mpr dvd).symm
  have r := eq.trans mod
  change (a*pow2Mod d 26 e)%d=1%d at r
  simp only [misses,bne_iff_ne,ne_eq] at h
  exact h (by rwa [Nat.mod_eq_of_lt size] at r)

private theorem checked {a e u t p : ℕ} (pos : 0<a) (hi : e<2^26) (pr : p.Prime)
    (sh : p+1=u*2^t) (cert : check a e u t=true) : ¬p∣a*2^e-1 := by
  have back : u*2^t-1=p := by omega
  simp only [check,back,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with ⟨small,bad⟩|mis
  · exact False.elim (bad (pr.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt small) (Nat.le_of_dvd (by decide : 0<wheel) d))))
  · exact misses_sound pos hi pr.one_lt mis

private theorem cap {t b c h : ℕ} (lim : b*b>c+h*b) (hb : h≤b) (hit : t^2≤c+h*t) : t<b := by
  by_contra! ge
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ge
  have sm := Nat.mul_le_mul_right s hb
  nlinarith only [lim,hit,sm,Nat.zero_le (s*s),Nat.zero_le (b*s)]

theorem prime_iff {a e b c : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : 0<e) (hi : e<2^26)
    (seven : misses a e 7=true) (b16 : 16≤b) (lim3 : 4*e+16*b < b*b)
    (test3 : ∀ t<b, check a e 3 t=true)
    (nine : a=9 → 20≤c ∧ 8*e+20*c<c*c ∧ ∀ t<c, check a e 9 t=true) :
    (a*2^e-1).Prime ↔ Smooth (sigma 1 (a*2^e-1)) := by
  have ap : 0<a := by rcases form with f|⟨f,_⟩ <;> omega
  constructor
  · intro pr
    rw [ThabitDyadicProducts.sigma_prime pr,Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))]
    rcases form with rfl|⟨rfl,_⟩
    · exact ⟨e,1,by simp [Nat.mul_comm]⟩
    · exact ⟨e,2,by norm_num [Nat.mul_comm]⟩
  · intro s; by_contra hc
    rcases ThabitSmoothDescent.earlier form he hc s with sev|⟨p,u,t,pr,dv,_,coef,sh,sz⟩
    · exact misses_sound ap hi (by decide) seven sev
    rcases coef with rfl|⟨rfl,a9⟩
    · simp only [if_true] at sz
      exact checked ap hi pr sh (test3 t (cap lim3 b16 sz)) dv
    · obtain ⟨c20,lim9,test9⟩ := nine a9
      simp only [show (9:ℕ)≠3 by decide,if_false] at sz
      exact checked ap hi pr sh (test9 t (cap lim9 c20 sz)) dv

#print axioms prime_iff
end ThabitFiniteSmoothTest
