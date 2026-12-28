import ThabitSmoothPowerGap
import ThabitProductSmooth

/-! In a finite exponent window the spacing of smooth numbers is larger than
the possible excess of the divisor sum of a rough composite. -/
namespace ThabitRoughSmoothWindow
open ArithmeticFunction Finset
open ThabitSmoothDivisorSums (Smooth)

theorem shape {x : ℕ} (pos : 0<x) (h : Smooth x) : ∃ u v : ℕ, x=2^u*3^v := by
  obtain ⟨u,m,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  obtain ⟨a,b,dv⟩ := h
  have d := (show m∣x from by rw [eq]; exact dvd_mul_left ..).trans dv
  have odd := Nat.odd_iff.mpr (show m%2=1 by omega)
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ((odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left d)
  exact ⟨u,v,eq⟩

private theorem size {x e : ℕ} (xp : 0<x) (bound : x<2^(e+4)) (hi : e ≤ 800000)
    (rough : ∀ d, d.Prime → d∣x → 2^33<d) : 300000*sigma 1 x < 300001*(x+1) := by
  have prod : ((2:ℕ)^33)^x.primeFactors.card ≤ x := calc
    _ = ∏ _p ∈ x.primeFactors, 2^33 := by simp
    _ ≤ ∏ p ∈ x.primeFactors, p := by apply prod_le_prod'; intro p mem; exact (rough p (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)).le
    _ ≤ x := Nat.le_of_dvd xp (Nat.prod_primeFactors_dvd _)
  rw [←pow_mul] at prod
  have ord := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (prod.trans_lt bound)
  have count : x.primeFactors.card ≤ 25000 := by omega
  have ab := ThabitRoughSigmaGap.abundance xp rough (by omega)
  have slack : 8589909593 ≤ 2^33+1-x.primeFactors.card := by omega
  have fixed := (Nat.mul_le_mul_right (sigma 1 x) slack).trans ab
  norm_num only [Nat.reducePow,Nat.reduceAdd] at fixed
  omega

private theorem strict {x : ℕ} (big : 1<x) (comp : ¬x.Prime) : x+1<sigma 1 x := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have one : 1 ≤ ∑ b ∈ x.properDivisors,b := Finset.single_le_sum (f:=id) (fun b _ => Nat.zero_le b) (Nat.one_mem_properDivisors_iff_one_lt.mpr big)
  have ne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp comp
  omega

theorem single {c e : ℕ} (coef : c=3 ∨ c=9) (lo : 5 ≤ e) (hi : e ≤ 800000)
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
    have gap := size (by omega : 0<x) bound hi rough
    obtain ⟨u,v,h⟩ := shape (x:=sigma 1 x) (by omega) sm
    have u_lt : u<e := by
      by_contra! ge
      exact no ((ThabitDyadicPrimality.prime_iff coef lo).mpr (show 2^e∣sigma 1 x from (Nat.pow_dvd_pow 2 ge).trans (h ▸ dvd_mul_right ..)))
    have vcap : v ≤ 1000000 := by
      have ds : 3^v ≤ sigma 1 x := by rw [h]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have d2 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) v
      have sx : sigma 1 x ≤ 2^(e+5) := by rw [show e+5=(e+4)+1 by omega,pow_succ]; omega
      have vlim := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (d2.trans (ds.trans sx)); omega
    have jle : j ≤ v := by
      by_contra! less
      have wrong := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) u_lt.le) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) less.le)
      rw [plus,cj,h] at above; rw [Nat.mul_comm (3^j) _] at above; omega
    let a := e-u; let b := v-j; let f := 2^u*3^j
    have fpos : 0<f := by dsimp [f]; positivity
    have xp : x+1=f*2^a := by rw [plus,cj,show e=u+a by dsimp [a]; omega,pow_add]; dsimp [f]; ring
    have sp : sigma 1 x=f*3^b := by rw [h,show v=j+b by dsimp [b]; omega,pow_add]; dsimp [f]; ring
    rw [xp,sp] at above gap
    have d := ThabitSmoothPowerGap.million (b:=b) (by dsimp [b]; omega) (Nat.lt_of_mul_lt_mul_left above)
    have reject := Nat.mul_le_mul_left f d
    nlinarith only [reject,gap]

#print axioms single
end ThabitRoughSmoothWindow
