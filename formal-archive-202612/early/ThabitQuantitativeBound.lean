import ThabitQuantitativeCost

/-! An explicit finite bound for composite entries when the near-maximal dyadic valuation
bounds the number of distinct factors and preserves a fixed fraction of the entry. -/
namespace ThabitQuantitativeBound
open ArithmeticFunction
open ThabitDyadicSigma (sigmaPart)
open ThabitDyadicProducts (Allowed)

def scale (C W : ℕ) := max ((C*2^W+1)*W) (ThabitQuantitativeCost.repeatedLimit C)+1

/-- Extract one full prime power at a time. The upper bounds depend only on the
prescribed cofactor and factor count, independently of `x` and `d`. -/
theorem finite_bound {x c d C W : ℕ} (big : 1 < x) (no : ¬x.Prime) (shape : x+1=c*d)
    (hit : d∣sigma 1 x) (near : x < c*sigmaPart x) (oddX : Odd x)
    (ctl : ∀ y, 0 < y → y∣x → sigmaPart y ≤ 2*y)
    (limit : c ≤ C) (count : x.primeFactors.card ≤ W) : x ≤ (scale C W)^(2^W) := by
  let A := scale C W
  have positive : 0 < A := Nat.succ_pos _
  have induction_step (j : ℕ) (jle : j ≤ W) : ∀ s t : ℕ, 0 < s → 0 < t →
      x=s*t → s.Coprime t → t.primeFactors.card ≤ j → x ≤ (A*s)^(2^j) := by
    induction j with
    | zero =>
      intro s t hs ht eq cop ct
      have t1 : t=1 := by
        by_contra no1
        have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < t by omega)); omega
      rw [eq,t1,mul_one,pow_zero,pow_one]; exact Nat.le_mul_of_pos_left _ positive
    | succ j ih =>
      intro s t hs ht eq cop ct
      by_cases one : t=1
      · rw [eq,one,mul_one]; exact (Nat.le_mul_of_pos_left _ positive).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
      have tpos : 1 < t := by omega
      let L := (C*2^W+1)*W*s
      have wle : t.primeFactors.card ≤ W := ct.trans jle
      have sdv : s∣x := eq ▸ dvd_mul_right s t
      have scard : s.primeFactors.card ≤ W := (Finset.card_le_card (Nat.primeFactors_mono sdv (by omega : x≠0))).trans count
      have su := (ThabitQuantitativeCost.sigma_bound hs).trans (Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) scard))
      have pbound : ∃ p, p.Prime ∧ p∣t ∧ p ≤ L := by
        by_cases s1 : s=1
        · have xt : x=t := by simpa [s1] using eq
          have fail := mt (ThabitRoughSigmaGap.prime_of_common_divisor big shape hit) no
          push Not at fail
          obtain ⟨p,pp,dv,hp⟩ := fail
          refine ⟨p,pp,xt ▸ dv,hp.trans ?_⟩
          have v := Nat.mul_le_mul (Nat.add_le_add_right (limit.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos W))) 1) count
          exact v.trans (Nat.le_mul_of_pos_right _ hs)
        · obtain ⟨p,pp,dv,hp⟩ := ThabitCofactorGap.tail_factor (by omega : 1 < s) tpos cop (eq ▸ shape) (eq ▸ hit)
          have m := Nat.mul_le_mul limit su
          have linear : c*sigma 1 s+1 ≤ (C*2^W+1)*s := by nlinarith only [m,hs]
          refine ⟨p,pp,dv,hp.trans ?_⟩
          simpa only [L,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul linear wle
      obtain ⟨p,pp,dv,hp⟩ := pbound
      obtain ⟨k,r,nod,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' p pp.ne_one
      have kp : 0 < k := by by_contra! nk; simp [show k=0 by omega] at fac; exact nod (fac ▸ dv)
      have rp : 0 < r := by by_contra! nr; simp [show r=0 by omega] at fac; omega
      have pc : p.Coprime r := pp.coprime_iff_not_dvd.mpr nod
      have sc : p.Coprime s := cop.symm.of_dvd_left dv
      have rc : s.Coprime r := cop.of_dvd_right (fac ▸ dvd_mul_left ..)
      have xf : x=p^k*(s*r) := by rw [eq,fac]; ring
      have ar := ctl (s*r) (Nat.mul_pos hs rp) (xf ▸ dvd_mul_left ..)
      have odd := pp.odd_of_ne_two (fun h => oddX.not_two_dvd_nat (h ▸ dv.trans (eq ▸ dvd_mul_left ..)))
      have pk := ThabitQuantitativeCost.prime_power pp odd kp (Nat.mul_pos hs rp) ((sc.mul_right pc).pow_left k) xf ar near limit
      have pl : p^k ≤ A*s := by
        apply pk.trans; apply max_le
        · apply hp.trans; exact Nat.mul_le_mul_right s ((le_max_left ..).trans (Nat.le_succ _))
        · exact ((le_max_right ..).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ hs)
      have card : t.primeFactors.card=1+r.primeFactors.card := by
        rw [fac,(pc.pow_left k).primeFactors_mul,Finset.card_union_of_disjoint (pc.pow_left k).disjoint_primeFactors,
          Nat.primeFactors_pow p kp.ne',pp.primeFactors,Finset.card_singleton]
      have result := ih (by omega) (s*p^k) r (Nat.mul_pos hs (pow_pos pp.pos _)) rp
        (show x=s*p^k*r by rw [eq,fac,Nat.mul_assoc]) (rc.mul_left (pc.pow_left k)) (by omega)
      have m := Nat.mul_le_mul_left (A*s) pl
      have le : A*(s*p^k) ≤ (A*s)^2 := by simpa only [mul_assoc,pow_two] using m
      have up := Nat.pow_le_pow_left le (2^j)
      rw [←pow_mul,show 2*2^j=2^(j+1) by rw [pow_succ,Nat.mul_comm]] at up
      exact result.trans up
  simpa only [mul_one] using induction_step W le_rfl 1 x (by decide) (by omega) (one_mul x).symm (Nat.coprime_one_left _) count

#print axioms finite_bound
end ThabitQuantitativeBound
