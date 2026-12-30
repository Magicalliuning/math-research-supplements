import OMAReductions.R_oeis_a402459_R3
import Reflection

/-!
Equivalence of the reflected middle obstruction with the zero-carry question.
Liuning Peng (@Magicalliuning) with OpenAI Codex.
The zero-carry formulation is due to mn4wdrvvbk-concorde.
The earlier parity estimates in R3.H2.R1 are due to PythonProgrammer77.
-/

namespace JoinZero
open OMA.R_oeis_a402459_R2_H1_R1_H2_R2_H2_R1

def Clean (n a : ℕ) : Prop := ∀ i<n, a/3^i%3≤1

variable {n a b d h P r x : ℕ}

theorem flip (hc : Clean n a) (he : 2*(a+b)+1=3^n) : Clean n b := by
  induction n generalizing a b with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    have h0 := hc 0 (by omega)
    rw [pow_zero,Nat.div_one] at h0
    rw [pow_succ] at he
    have ht : Clean n (a/3) := by
      intro i hi
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact hc _ (by omega)
    have hh := ih (b:=b/3) ht (by omega)
    intro i hi
    cases i with
    | zero => rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      exact hh _ (by omega)

theorem all_digits (hc : Clean n a) (he : a<3^n) : ∀ i : ℕ, a/3^i%3≤1 := by
  intro i
  by_cases hi : i<n
  · exact hc i hi
  have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show n ≤ i by omega)
  rw [Nat.div_eq_of_lt (he.trans_le h1)]
  decide

theorem append_clean (hd : Clean n d) (hh : Clean n h) (hs : d<3^n) :
    Clean (2*n) (d+3^n*h) := by
  intro i hi
  by_cases hu : i<n
  · have h1 : 3^i*3∣3^n := by rw [←pow_succ];exact pow_dvd_pow _ hu
    have ht := hd i hu
    rw [←Nat.mod_eq_of_lt hs,←Nat.add_mul_mod_self_left d (3^n) h,
      ←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ h1,Nat.mod_mul_right_div_self] at ht
    exact ht
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
  rw [pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hs,zero_add]
  exact hh t (by omega)

theorem identity (hd : 2*d+P=2*r^2+1) (hh : 2*h+4*r=P+1) :
    2*(d+P*h)+4*r*P=P^2+2*r^2+1 := by
  linarith only [hd,congrArg (fun t => P*t) hh]

theorem root_multiple (hp : 3∣P) (hr : 2*x^2+4*r*P=P^2+2*r^2+1) :
    3∣x := by
  have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> rw [h] <;> decide
  have h1 := dvd_pow hp (show 2≠0 by decide)
  have h2 := dvd_mul_of_dvd_right hp (4*r)
  have := sq3 x
  have := sq3 r
  exact Nat.prime_three.dvd_of_dvd_pow (by omega : 3∣x^2)

theorem from_zero (hzero : OMA.R_oeis_a402459_R3.H2) : H1 := by
  intro n r
  dsimp only
  intro hn hl hu hs _ _ hd hh hx
  obtain ⟨x,hx⟩ := hx
  rw [←sq] at hx
  let P := (3:ℕ)^n
  let d := r^2-P/2
  let h := P/2+1-2*r
  change d+P*h=x^2 at hx
  change P≤2*r^2+1 at hl
  change r^2<P at hu
  change 2*r≤P/2+1 at hs
  have ho : P%2=1 := by unfold P;rw [Nat.pow_mod];simp
  have hp : 729≤P := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
  have hr : 0<r := by nlinarith
  have hsm : 10*r<P := by
    by_contra! hh'
    linarith only [Nat.pow_le_pow_left hh' 2,hu,hp,Nat.mul_le_mul_right P hp]
  have hd' : 2*d+P=2*r^2+1 := by unfold d;omega
  have hh' : 2*h+4*r=P+1 := by unfold h;omega
  have he := identity hd' hh'
  rw [hx] at he
  have h3 : 3∣P := dvd_pow_self _ (by omega : n≠0)
  have ha := flip (n:=n) (a:=h) (b:=2*r-1) hh (by change 2*(h+(2*r-1))+1=P;omega)
  have hb := flip (n:=n) (a:=d) (b:=P-1-r^2) hd (by change 2*(d+(P-1-r^2))+1=P;omega)
  exact hzero n r x (by omega) hr hsm (root_multiple h3 he) hu hl
    (all_digits ha (by change 2*r-1<P;omega)) (all_digits hb (by change P-1-r^2<P;omega)) he

theorem small_zero :
    ∀ i : Fin 6, ∀ t : Fin 16,
      2 ≤ i.val → 0<t.val → 10*t.val<3^i.val → t.val^2<3^i.val →
      3^i.val≤2*t.val^2+1 → ∀ v : Fin 243,
      2*v.val^2+4*t.val*3^i.val≠(3^i.val)^2+2*t.val^2+1 := by
  decide +kernel

theorem large (hn : 2≤n) (hp : 0<r) (hs : 10*r<3^n) (hu : r^2<3^n)
    (hl : 3^n≤2*r^2+1) (he : 2*x^2+4*r*3^n=(3^n)^2+2*r^2+1) : 6≤n := by
  by_contra! h
  have hb : (3:ℕ)^n≤243 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show n≤5 by omega)
  have hr : r<16 := by nlinarith
  have hx : x<243 := by nlinarith [Nat.pow_le_pow_left hb 2]
  exact small_zero ⟨n,h⟩ ⟨r,hr⟩ hn hp hs hu hl ⟨x,hx⟩ he

theorem to_zero (hc : H1) : OMA.R_oeis_a402459_R3.H2 := by
  intro n r x hn hp hs _ hu hl ha hb he
  have hn' := large hn hp hs hu hl he
  let P := (3:ℕ)^n
  let d := r^2-P/2
  let h := P/2+1-2*r
  change 2*x^2+4*r*P=P^2+2*r^2+1 at he
  change r^2<P at hu
  change P≤2*r^2+1 at hl
  change 10*r<P at hs
  have ho : P%2=1 := by unfold P;rw [Nat.pow_mod];simp
  have hd' : 2*d+P=2*r^2+1 := by unfold d;omega
  have hh' : 2*h+4*r=P+1 := by unfold h;omega
  have hm := identity hd' hh'
  have hx : d+P*h=x^2 := by omega
  have hh := flip (n:=n) (a:=2*r-1) (b:=h) (fun i _ => ha i)
    (by change 2*(2*r-1+h)+1=P;omega)
  have hd := flip (n:=n) (a:=P-1-r^2) (b:=d) (fun i _ => hb i)
    (by change 2*(P-1-r^2+d)+1=P;omega)
  have hw : Clean (2*n) (x^2) := by
    rw [←hx]
    exact append_clean hd hh (by change d<P;omega)
  have hs' : 2*(P-r)^2+1=2*x^2+3^(2*n) := by
    rw [mul_comm 2 n,pow_mul]
    change 2*(P-r)^2+1=2*x^2+P^2
    have hv := Nat.sub_add_cancel (show r≤P by omega)
    linarith only [he,congrArg (fun t => t^2) hv,congrArg (fun t => t*r) hv]
  have hg := digits hs' hw
  have hmid : 3*d<P → 6*d<P := by
    intro h1
    have ht : P=3^(n-1)*3 := by unfold P;rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
    have hh0 := half (X:=d) (L:=n) hd (show n-1≤n by omega)
    rw [Nat.mod_eq_of_lt (by omega : d<3^(n-1))] at hh0
    omega
  have hh0 := parity hg hmid (by change P-r+r=P;omega) hu hd'.symm (by omega)
  apply hc n r hn' hl hu (by change 2*r≤P/2+1;omega) hh0.1 hh0.2 hd hh
  exact ⟨x,by rw [←sq];exact hx⟩

theorem equivalence : H1 ↔ OMA.R_oeis_a402459_R3.H2 := ⟨to_zero,from_zero⟩

theorem reuse (h : OMA.R_oeis_a402459_R3.H2) (g : H2) :
    OMA.R_oeis_a402459_R2_H1_R1_H2_R2.H2 :=
  OMA.R_oeis_a402459_R2_H1_R1_H2_R2_H2_R1.main (from_zero h) g

end JoinZero

#print axioms JoinZero.Clean
#print axioms JoinZero.flip
#print axioms JoinZero.all_digits
#print axioms JoinZero.append_clean
#print axioms JoinZero.identity
#print axioms JoinZero.root_multiple
#print axioms JoinZero.from_zero
#print axioms JoinZero.small_zero
#print axioms JoinZero.large
#print axioms JoinZero.to_zero
#print axioms JoinZero.equivalence
#print axioms JoinZero.reuse
