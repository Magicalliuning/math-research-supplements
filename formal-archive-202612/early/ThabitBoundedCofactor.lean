import ThabitCofactorGap

/-! An explicit finite bound for composite entries when the near-maximal dyadic valuation
bounds the number of distinct factors and preserves a fixed fraction of the entry. -/
namespace ThabitBoundedCofactor
open ArithmeticFunction
open ThabitDyadicSigma (sigmaPart)
open ThabitDyadicProducts (Allowed)

def nextPrime (C W b : ℕ) := (C*b^2+1)*W

def bound (C W : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | j+1, b => let L := nextPrime C W b
              max b (bound C W j (b*L^(4*C*(L+1))))

private theorem base_le (C W j b : ℕ) : b ≤ bound C W j b := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left ..

/-- Extract one full prime power at a time. The upper bounds depend only on the
prescribed cofactor and factor count, independently of `x` and `d`. -/
theorem finite_bound {x c d C W : ℕ} (big : 1 < x) (no : ¬x.Prime) (shape : x+1=c*d)
    (hit : d∣sigma 1 x) (near : x < c*sigmaPart x) (oddX : Odd x)
    (ctl : ∀ y, 0 < y → y∣x → sigmaPart y ≤ 2*y)
    (limit : c ≤ C) (count : x.primeFactors.card ≤ W) : x ≤ bound C W W 1 := by
  have induction_step (j : ℕ) (jle : j ≤ W) : ∀ s t b : ℕ, 0 < s → 0 < t → s ≤ b →
      x=s*t → s.Coprime t → t.primeFactors.card ≤ j → x ≤ bound C W j b := by
    induction j with
    | zero =>
      intro s t b hs ht sb eq cop ct
      have t1 : t=1 := by
        by_contra no1
        have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < t by omega)); omega
      rw [eq,t1,mul_one]; exact sb
    | succ j ih =>
      intro s t b hs ht sb eq cop ct
      by_cases one : t=1
      · rw [eq,one,mul_one]; exact sb.trans (base_le ..)
      have tpos : 1 < t := by omega
      let L := nextPrime C W b
      have wle : t.primeFactors.card ≤ W := ct.trans jle
      have pbound : ∃ p, p.Prime ∧ p∣t ∧ p ≤ L := by
        by_cases s1 : s=1
        · have xt : x=t := by simpa [s1] using eq
          have fail := mt (ThabitRoughSigmaGap.prime_of_common_divisor big shape hit) no
          push Not at fail
          obtain ⟨p,pp,dv,hp⟩ := fail
          refine ⟨p,pp,xt ▸ dv,hp.trans ?_⟩
          apply Nat.mul_le_mul _ (by simpa only [xt] using wle : x.primeFactors.card ≤ W)
          have bb : 1 ≤ b^2 := pow_pos (by omega : 0 < b) _
          exact Nat.add_le_add_right (limit.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < b^2))) 1
        · obtain ⟨p,pp,dv,hp⟩ := ThabitCofactorGap.tail_factor (by omega : 1 < s) tpos cop (eq ▸ shape) (eq ▸ hit)
          refine ⟨p,pp,dv,hp.trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul limit ?_) 1) wle)⟩
          exact (sigma_le_pow_succ 1 s).trans (Nat.pow_le_pow_left sb 2)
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
      have kb := ThabitCofactorGap.exponent_bound pp odd kp (Nat.mul_pos hs rp) ((sc.mul_right pc).pow_left k) xf ar near
      have up : k ≤ 4*C*(L+1) := kb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 limit) (by omega))
      have Lpos : 0 < L := pp.pos.trans_le hp
      have sb' := Nat.mul_le_mul sb ((Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right Lpos up))
      have card : t.primeFactors.card=1+r.primeFactors.card := by
        rw [fac,(pc.pow_left k).primeFactors_mul,Finset.card_union_of_disjoint (pc.pow_left k).disjoint_primeFactors,
          Nat.primeFactors_pow p kp.ne',pp.primeFactors,Finset.card_singleton]
      apply le_trans _ (le_max_right ..)
      apply ih (by omega) (s*p^k) r _ (Nat.mul_pos hs (pow_pos pp.pos _)) rp sb' _ (rc.mul_left (pc.pow_left k)) (by omega)
      rw [eq,fac,Nat.mul_assoc]
  exact induction_step W le_rfl 1 x 1 (by decide) (by omega) le_rfl (one_mul x).symm (Nat.coprime_one_left _) count

#print axioms finite_bound
end ThabitBoundedCofactor
