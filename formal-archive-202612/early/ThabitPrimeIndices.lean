import ThabitShiftedPrimePeriod
import ThabitRoughComposite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction

/-! Prime exponent progressions on which every term is composite and has only large prime divisors. -/
namespace ThabitPrimeIndices
open ThabitShiftedPrimePeriod (period)
open ThabitRoughComposite (tripleAt)
private def c (i : Fin 3) : ℕ := ![3,6,18] i
private def b (i : Fin 3) : ℕ := ![1,1,2] i
private def f (i : Fin 3) (x : ℕ) := c i*x^(b i)-1

private theorem coeff (i : Fin 3) : 3≤c i ∧ c i≤18 := by fin_cases i <;> decide
private theorem deg (i : Fin 3) : 0<b i := by fin_cases i <;> decide

private theorem shape {n : ℕ} (hn : 1≤n) (i : Fin 3) : tripleAt n i=f i (2^(n-1)) := by
  fin_cases i
  · simp [tripleAt,f,c,b,ThabitNumber.thabitNumber]
  · change 3*2^n-1=6*(2^(n-1))^1-1
    rw [pow_one]; congr 1
    conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    ring
  · change 9*2^(2*n-1)-1=18*(2^(n-1))^2-1
    congr 1; rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]; ring

private theorem congr_f {d x y : ℕ} (hx : 0<x) (hy : 0<y) (h : x≡y [MOD d]) (i : Fin 3) : f i x≡f i y [MOD d] := by
  apply Nat.ModEq.add_right_cancel' 1
  have pos := (coeff i).1
  simp only [f,Nat.sub_add_cancel (Nat.mul_pos (by omega : 0<c i) (Nat.pow_pos hx)),
    Nat.sub_add_cancel (Nat.mul_pos (by omega : 0<c i) (Nat.pow_pos hy))]
  exact (h.pow (b i)).mul_left (c i)

private theorem pick_prime {x p : ℕ} (hx : 0<x) (different : ¬ x≡1 [MOD p]) :
    ∃ d, d.Prime ∧ d ∣ x ∧ ¬ d≡1 [MOD p] := by
  by_contra! all
  apply different
  clear different
  induction x using induction_on_primes with
  | zero => omega
  | one => rfl
  | prime_mul q y hq ih =>
    have hy : 0<y := Nat.pos_of_mul_pos_left hx
    have hq1 := all q hq (dvd_mul_right ..)
    have hy1 := ih hy (fun d hd h => all d hd (dvd_mul_of_dvd_right h q))
    simpa using hq1.mul hy1

private theorem cop_two {p : ℕ} (hp : p.Prime) (ne : p≠2) : Nat.Coprime 2 p :=
  (hp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))).symm

/-- The three prime-exponent residues are respectively 2, 5 and 17. -/
theorem seed_residues {p : ℕ} (hp : p.Prime) (large : 17<p) (i : Fin 3) :
    tripleAt p i ≡ (![2,5,17] i : ℕ) [MOD p] := by
  have h := Nat.ModEq.pow_totient (cop_two hp (by omega))
  rw [Nat.totient_prime hp] at h
  rw [shape (by omega)]
  have h1 := congr_f (Nat.two_pow_pos _) (by decide) h i
  convert h1 using 1; fin_cases i <;> decide

private theorem product_dvd {n d : ℕ} (i : Fin 3) (hd : d ∣ tripleAt n i) : d ∣ ThabitLogarithmicEscape.product n := by
  fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

private theorem advance {n m d : ℕ} (hn : 7<n) (hm : n < m) (hd : d.Prime) (hd2 : d≠2)
    (hper : m≡n [MOD d-1]) (i : Fin 3) : tripleAt m i ≡ tripleAt n i [MOD d] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hm.le).mp hper.symm
  have exp : m-1=(d-1)*t+(n-1) := by omega
  have power := (Nat.ModEq.pow_totient (cop_two hd hd2)).pow t
  rw [Nat.totient_prime hd,one_pow,←pow_mul] at power
  rw [shape (by omega),shape (by omega)]
  apply congr_f (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [exp,pow_add]; simpa using power.mul_right (2^(n-1))

/-- For every cutoff, an arbitrarily large prime exponent has all three entries composite,
while every prime divisor of every entry is above the cutoff. -/
theorem rough_composite_prime_index (B N : ℕ) : ∃ m>N, m.Prime ∧ 7 < m ∧
    (∀ i : Fin 3, ¬ (tripleAt m i).Prime) ∧
    (∀ i : Fin 3, ∀ d, d.Prime → d ∣ tripleAt m i → B < d) := by
  let k := max B 18
  let L := period k
  have Lpos : 0<L := ThabitShiftedPrimePeriod.period_pos k
  let _ : NeZero L := ⟨Lpos.ne'⟩
  obtain ⟨p,hpSize,hp,heq⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q:=L) (a:=-1) (by simp) (L+N+18)
  have hL : L ∣ p+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [heq]; ring)
  have hcp : p.Coprime L := hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd Lpos hd; omega)
  have pickup (i : Fin 3) : ∃ d, d.Prime ∧ d ∣ tripleAt p i ∧ ¬d≡1 [MOD p] := by
    have val := seed_residues hp (by omega) i
    have lim : 1<(![2,5,17] i : ℕ) ∧ (![2,5,17] i : ℕ)≤17 := by fin_cases i <;> decide
    have diff : ¬ tripleAt p i≡1 [MOD p] := by
      intro one; have := (val.symm.trans one).eq_of_lt_of_lt (by omega) (by omega); omega
    have pos : 0<tripleAt p i := by
      rw [shape (by omega)]; unfold f
      have mag := Nat.le_mul_of_pos_right (c i) (Nat.pow_pos (Nat.two_pow_pos (p-1)) (n:=b i))
      have := (coeff i).1; omega
    exact pick_prime pos diff
  choose d prime divides diff using pickup
  let D := L * ((d 0-1)*(d 1-1)*(d 2-1))
  have dpi (i : Fin 3) : p.Coprime (d i-1) := hp.coprime_iff_not_dvd.mpr
    (fun h => diff i (((Nat.modEq_iff_dvd' (prime i).pos).mpr h).symm))
  have cop : p.Coprime D := hcp.mul_right ((dpi 0).mul_right (dpi 1) |>.mul_right (dpi 2))
  have each (i : Fin 3) : 0 < d i-1 := Nat.sub_pos_of_lt (prime i).one_lt
  have posD : 0<D := Nat.mul_pos Lpos (Nat.mul_pos (Nat.mul_pos (each 0) (each 1)) (each 2))
  obtain ⟨m,hm,mp,con⟩ := Nat.forall_exists_prime_gt_and_modEq (p+d 0+d 1+d 2+N) posD.ne' cop
  have perL := con.of_dvd (show L ∣ D from dvd_mul_right ..)
  have hLm := ((perL.add_right 1).dvd_iff dvd_rfl).mpr hL
  refine ⟨m,by omega,mp,by omega,fun i => ?_,fun i t ht hd => ?_⟩
  · have divD : d i-1 ∣ D := by
      apply dvd_mul_of_dvd_right _ L; fin_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
      · exact dvd_mul_left ..
    have big := ThabitShiftedPrimePeriod.rough_on_class (k:=k) (by omega) hL (prime i) (product_dvd i (divides i))
    have B18 : 18≤k := le_max_right ..
    have step := advance (by omega : 7<p) (by omega : p < m) (prime i) (by omega) (con.of_dvd divD) i
    have dv := (step.dvd_iff dvd_rfl).mpr (divides i)
    have dm : d i < m := by
      fin_cases i
      · change d 0 < m; omega
      · change d 1 < m; omega
      · change d 2 < m; omega
    have large : m ≤ tripleAt m i := by
      rw [shape (by omega)]; unfold f
      have power : m ≤ 2^(m-1) := by have := Nat.lt_two_pow_self (n:=m-1); omega
      have powb := Nat.pow_le_pow_right (by have := Nat.two_pow_pos (m-1); omega : 0<2^(m-1)) (deg i)
      rw [pow_one] at powb
      have mag := Nat.mul_le_mul_right ((2^(m-1))^(b i)) (coeff i).1
      omega
    exact Nat.not_prime_of_dvd_of_lt dv (prime i).one_lt (dm.trans_le large)
  · exact (le_max_left B 18).trans_lt (ThabitShiftedPrimePeriod.rough_on_class (by omega) hLm ht (product_dvd i hd))

#print axioms seed_residues
#print axioms rough_composite_prime_index
end ThabitPrimeIndices
