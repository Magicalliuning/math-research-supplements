import ThabitSmoothRoughAbundance
import ThabitFrontierPowerGap
import ThabitWindowSmoothSieve

/-! The fixed 65-prime test reaches exponents 42500000 using the uniform
reciprocal tail for smooth successors and certified power comparisons. -/
namespace ThabitFrontierSmoothSieve
open ArithmeticFunction Finset
open ThabitSmoothDivisorSums (Smooth)
open ThabitLogarithmicEscape (product)
open ThabitSmallSmoothFactors (small)
open ThabitWindowSmoothSieve (Avoid)
open ThabitIntervalSieve (Triple)

private theorem bound_height {v e V E : ℕ} (three : (3:ℕ)^v ≤ 2^e) (idx : e ≤ E)
    (sep : (2:ℕ)^E < 3^V) : v < V := by
  by_contra! high
  have upper := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) idx
  have lower := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) high
  exact (not_lt_of_ge (lower.trans (three.trans upper))) sep

private theorem strict {x : ℕ} (big : 1<x) (comp : ¬x.Prime) : x+1<sigma 1 x := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have one : 1 ≤ ∑ b ∈ x.properDivisors,b := Finset.single_le_sum (f:=id) (fun b _ => Nat.zero_le b) (Nat.one_mem_properDivisors_iff_one_lt.mpr big)
  have ne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp comp
  omega

theorem single {c e : ℕ} (coef : c=3 ∨ c=9) (lo : 5 ≤ e) (hi : e ≤ 85000000)
    (rough : ∀ d, d.Prime → d∣c*2^e-1 → 2^33<d) : (c*2^e-1).Prime ↔ Smooth (sigma 1 (c*2^e-1)) := by
  let x := c*2^e-1
  let j := if c=3 then 1 else 2
  have cj : c=3^j := by rcases coef with rfl|rfl <;> norm_num [j]
  have pos := Nat.two_pow_pos e
  have magnitude := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lo
  have plus : x+1=c*2^e := by dsimp [x]; rcases coef with rfl|rfl <;> omega
  have big : 1<x := by rcases coef with rfl|rfl <;> omega
  have bound : x<2^(e+4) := by rw [pow_add]; rcases coef with rfl|rfl <;> omega
  constructor
  · intro hp; rw [ThabitDyadicProducts.sigma_prime hp]; change Smooth (x+1); rw [plus,cj]; exact ⟨e,j,by rw [Nat.mul_comm]⟩
  · intro sm; by_contra no
    have above := strict big no
    have ev := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) c
    have odd : Odd x := Nat.odd_iff.mpr (by dsimp [x]; omega)
    have mass := ThabitSmoothRoughAbundance.abundance odd sm (B:=2^33) (by decide) 21 (by decide) (fun p pr dv => (rough p pr dv).le.trans (Nat.le_succ _))
    have closeQ : (8589934547:ℚ)*sigma 1 x ≤ 8589934592*x := by norm_num at mass; exact mass
    have close : 8589934547 * sigma 1 x ≤ 8589934592 * x := by exact_mod_cast closeQ
    have gap : 100000000*sigma 1 x < 100000001*(x+1) := by omega
    obtain ⟨u,v,h⟩ := ThabitRoughSmoothWindow.shape (x:=sigma 1 x) (by omega) sm
    have u_lt : u<e := by
      by_contra! ge
      exact no ((ThabitDyadicPrimality.prime_iff coef lo).mpr (show 2^e∣sigma 1 x from (Nat.pow_dvd_pow 2 ge).trans (h ▸ dvd_mul_right ..)))
    have vcap : v < 53715833 := by
      have ds : 3^v ≤ sigma 1 x := by rw [h]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have sx : sigma 1 x ≤ 2^(e+5) := by rw [show e+5=(e+4)+1 by omega,pow_succ]; omega
      exact bound_height (ds.trans sx) (show e+5 ≤ 85000005 by omega) ThabitFrontierPowerGap.height
    have jle : j ≤ v := by
      by_contra! less
      have wrong := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) u_lt.le) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) less.le)
      rw [plus,cj,h] at above; rw [Nat.mul_comm (3^j) _] at above; omega
    let a := e-u; let b := v-j; let f := 2^u*3^j
    have fpos : 0<f := by dsimp [f]; positivity
    have xp : x+1=f*2^a := by rw [plus,cj,show e=u+a by dsimp [a]; omega,pow_add]; dsimp [f]; ring
    have sp : sigma 1 x=f*3^b := by rw [h,show v=j+b by dsimp [b]; omega,pow_add]; dsimp [f]; ring
    rw [xp,sp] at above gap
    have d := ThabitFrontierPowerGap.frontier (b:=b) (by dsimp [b]; omega) (Nat.lt_of_mul_lt_mul_left above)
    have reject := Nat.mul_le_mul_left f d
    nlinarith only [reject,gap]

private theorem one {c e : ℕ} (coef : c=3 ∨ c=9) (lo : 5 ≤ e) (hi : e ≤ 85000000)
    (avoid : ∀ p∈small, ¬p∣c*2^e-1) : (c*2^e-1).Prime ↔ Smooth (sigma 1 (c*2^e-1)) := by
  constructor
  · intro pr; rw [ThabitDyadicProducts.sigma_prime pr,Nat.sub_add_cancel (Nat.mul_pos (by omega : 0<c) (Nat.two_pow_pos _))]
    rcases coef with rfl|rfl
    · exact ⟨e,1,by simp [Nat.mul_comm]⟩
    · exact ⟨e,2,by norm_num [Nat.mul_comm]⟩
  · intro sm
    apply (single coef lo hi ?_).mpr sm
    have ev := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) c
    have pos := Nat.mul_pos (by omega : 0<c) (Nat.two_pow_pos e)
    have odd : Odd (c*2^e-1) := Nat.odd_iff.mpr (by omega)
    intro p pr dv; by_contra! bound
    exact avoid p (ThabitSmallSmoothFactors.covers pr bound ((ThabitSmoothDivisorSums.factors odd sm).2 p pr dv)) dv

theorem pointwise {n : ℕ} (lo : 7<n) (hi : n ≤ 42500000) (ok : Avoid n) : Triple n ↔ Smooth (sigma 1 (product n)) := by
  have lift {x : ℕ} (dvd : x∣product n) : ∀ p∈small, ¬p∣x := fun p mem h => ok p mem (h.trans dvd)
  apply ThabitProductSmooth.at_exponents lo rfl rfl
  · exact one (Or.inl rfl) (by omega) (by omega) (lift (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  · exact one (Or.inl rfl) (by omega) (by omega) (lift (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  · exact one (Or.inr rfl) (by omega) (by omega) (lift (dvd_mul_left ..))

theorem criterion {n : ℕ} (lo : 35 ≤ n) (hi : n ≤ 42500000) : Triple n ↔ Avoid n ∧ Smooth (sigma 1 (product n)) := by
  constructor
  · intro triple
    have large (c e : ℕ) (ce : 3 ≤ c) (he : 33 ≤ e) : 2^33<c*2^e-1 := by
      have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he
      have m := Nat.mul_le_mul_right (2^e) ce
      omega
    have ok : Avoid n := by
      intro d mem hit
      have sd := ThabitSmallSmoothFactors.sizes mem
      have pr := Nat.minFac_prime (show d≠1 by omega)
      have dv := (Nat.minFac_dvd d).trans hit
      have bound := (Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)).trans sd.2
      change d.minFac∣((3*2^(n-1)-1)*(3*2^n-1))*(9*2^(2*n-1)-1) at dv
      rcases pr.dvd_mul.mp dv with h|h
      · rcases pr.dvd_mul.mp h with a|a
        · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.1).mp a
          change d.minFac=3*2^(n-1)-1 at eq
          have := large 3 (n-1) (by decide) (by omega); omega
        · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.2.1).mp a
          change d.minFac=3*2^n-1 at eq
          have := large 3 n (by decide) (by omega); omega
      · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.2.2).mp h
        have := large 9 (2*n-1) (by decide) (by omega); omega
    exact ⟨ok,(pointwise (by omega) hi ok).mp triple⟩
  · rintro ⟨ok,sm⟩; exact (pointwise (by omega) hi ok).mpr sm

#print axioms single
#print axioms criterion
end ThabitFrontierSmoothSieve
