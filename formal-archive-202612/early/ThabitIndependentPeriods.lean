import ThabitReflectedCounts
import ThabitPeriodicCounting

/-! Combine finite Thābit sieves with coprime periods without enumerating their product. -/
namespace ThabitIndependentPeriods
open Finset
open ThabitIntervalSieve (Triple)
open ThabitNumber (thabitNumber)

def Bound (L C : ℕ) : Prop := ∃ R : Finset ℕ, R.card≤C ∧ ∀ n, 7<n → Triple n → (n-1)%L∈R

theorem combine {L M A B : ℕ} (hl : 0 < L) (hm : 0 < M) (cop : L.Coprime M)
    (first : Bound L A) (second : Bound M B) : Bound (L*M) (A*B) := by
  obtain ⟨R,ra,r⟩ := first; obtain ⟨S,sb,s⟩ := second
  let T := (range (L*M)).filter (fun x => x%L∈R ∧ x%M∈S)
  refine ⟨T,?_,?_⟩
  · have hc : T.card≤(R ×ˢ S).card := by
      apply card_le_card_of_injOn (fun x : ℕ => (x%L,x%M))
      · intro x hx; exact mem_product.mpr (mem_filter.mp hx).2
      · intro x hx y hy h
        have he : x ≡ y [MOD L*M] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
        exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
    rw [card_product] at hc; exact hc.trans (Nat.mul_le_mul ra sb)
  · intro n hn hp; apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hl hm)),?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right L M),Nat.mod_mod_of_dvd _ (dvd_mul_left M L)]
    exact ⟨r n hn hp,s n hn hp⟩

theorem interval {L C start : ℕ} (bound : Bound L C) (inds : Finset ℕ)
    (range : ∀ n∈inds, start≤n ∧ n<start+L) (prime : ∀ n∈inds, 7<n ∧ Triple n) : inds.card≤C := by
  obtain ⟨R,card,accept⟩ := bound
  apply le_trans _ card
  apply card_le_card_of_injOn (fun n : ℕ => (n-1)%L)
  · intro n h; exact accept n (prime n h).1 (prime n h).2
  · intro n hn m hm eq
    have a := range n hn; have b := range m hm; have c := (prime n hn).1; have d := (prime m hm).1
    change (n-1)%L=(m-1)%L at eq
    have h : n-1 ≡ m-1 [MOD L] := eq
    have e := h.add_right 1
    have nm : n≡m [MOD L] := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ m)] using e
    obtain ⟨i,ni⟩ := Nat.exists_eq_add_of_le a.1; obtain ⟨j,mj⟩ := Nat.exists_eq_add_of_le b.1
    rw [ni,mj] at nm; have ij := nm.add_left_cancel' start
    have := ij.eq_of_lt_of_lt (by omega) (by omega); omega

def localResidues (L d : ℕ) := (Finset.range L).filter (fun j => ThabitReflectedCounts.reflected d (2*L-1-j)=(1,1,1))

theorem from_period {L d c : ℕ} (len : 3 ≤ L) (pos : 0 < d) (width : d≤65536)
    (period : 2^L ≡ 1 [MOD d]) (count : (localResidues L d).card=c) : Bound L c := by
  refine ⟨localResidues L d,count.le,?_⟩
  intro n hn hp
  have low := ThabitPrefix66346.witness_gt_66346 hn hp
  have size (e : ℕ) (he : 17 ≤ e) : 65536<2^e := lt_of_lt_of_le (by decide : 65536<2^17) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he)
  have cop {p : ℕ} (pp : p.Prime) (big : d<p) : d.gcd p=1 := Nat.gcd_comm p d ▸ pp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt big) (Nat.le_of_dvd pos h))
  have a := size (n-1) (by omega); have b := size n (by omega); have z := size (2*n-1) (by omega)
  have h1 := cop hp.1 (by unfold thabitNumber; omega)
  have h2 := cop hp.2.1 (by unfold thabitNumber; omega)
  have h3 := cop hp.2.2 (by omega)
  let j := (n-1)%L
  let m := 2*L-1-j
  have hj : j<L := Nat.mod_lt _ (by omega)
  have rep := Nat.div_add_mod (n-1) L
  have sum : n+m=L*((n-1)/L+2) := by dsimp [m,j]; rw [Nat.mul_add]; omega
  have per : 2^(n+m) ≡ 1 [MOD d] := by rw [sum,pow_mul]; simpa only [one_pow] using period.pow ((n-1)/L+2)
  obtain ⟨x,y,w⟩ := ThabitReflectedSieve.triple (by omega : 0 < n) (by dsimp [m]; omega : 2 ≤ m) per
  apply mem_filter.mpr; refine ⟨mem_range.mpr hj,?_⟩
  change ThabitReflectedCounts.reflected d m=(1,1,1)
  unfold ThabitReflectedCounts.reflected
  exact Prod.ext (x.symm.trans h1) (Prod.ext (y.symm.trans h2) (w.symm.trans h3))

theorem prefix_bound {L C : ℕ} (bound : Bound L C) (X : ℕ) (inds : Finset ℕ)
    (inside : ∀ n∈inds, n≤X) (prime : ∀ n∈inds, 7<n ∧ Triple n) : inds.card≤(X/L+1)*C := by
  obtain ⟨R,card,accept⟩ := bound
  have hc : inds.card≤((Finset.range (X/L+1)) ×ˢ R).card := by
    apply card_le_card_of_injOn (fun n : ℕ => ((n-1)/L,(n-1)%L))
    · intro n hn; have bx := inside n hn
      have hq : (n-1)/L≤X/L := Nat.div_le_div_right (by omega)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq),accept n (prime n hn).1 (prime n hn).2⟩
    · intro n hn m hm equal
      have a : (n-1)/L=(m-1)/L := congrArg Prod.fst equal
      have b : (n-1)%L=(m-1)%L := congrArg Prod.snd equal
      have one := Nat.div_add_mod (n-1) L
      have two := Nat.div_add_mod (m-1) L
      have np := (prime n hn).1; have mp := (prime m hm).1
      rw [a,b] at one; omega
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_left _ card)

#print axioms prefix_bound
#print axioms combine
#print axioms interval
#print axioms from_period
end ThabitIndependentPeriods
