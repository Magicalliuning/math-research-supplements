import ThabitPositive35AData
import ThabitLogarithmicEscape

/-! Exact divisibility classes of the five third-term factors, including the
two remote linear classes for the unique odd period in the table. -/
namespace ThabitPositive35A
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)

theorem at_seed {m d t : ℕ} (mem : (m,d,t)∈rows) : d∣third m ∧ ¬Triple m := by
  obtain ⟨⟨lo,hi,div⟩,_⟩ := facts mem
  exact ⟨div,fun prime => Nat.not_prime_of_dvd_of_lt div lo hi prime.2.2⟩

theorem quadratic {m d t n : ℕ} (mem : (m,d,t)∈rows) (hn : 0 < n) :
    d∣third n ↔ n ≡ m [MOD t] := by
  obtain ⟨h,ord,hm,ht,_⟩ := facts mem
  exact ThabitThirdResidueClass.exact_class hm hn h.2.2 ord ht

theorem even_period {m d t n : ℕ} (mem : (m,d,t)∈rows) (even : 2∣t) (hn : 0 < n) :
    d∣product n ↔ n ≡ m [MOD t] := by
  obtain ⟨h,ord,hm,ht,pr⟩ := facts mem
  have no (e : ℕ) : ¬d∣thabitNumber e := by
    intro lin
    let u := orderOf (2:ZMod d)
    have ret : (2:ZMod d)^(2*t)=1 := by rw [pow_mul,show (2:ZMod d)^2=4 by ring,←ord]; exact pow_orderOf_eq_one _
    have pos : 0 < u := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2*t,by omega,ret⟩).orderOf_pos
    have du : t∣u := by rw [←ord,show (4:ZMod d)=(2:ZMod d)^2 by ring]; exact orderOf_pow_dvd 2
    have c := ((ThabitTransferClasses.third_from_linear (n:=m) lin (t:=u) rfl pos).mp h.2.2).of_dvd (even.trans du)
    change (2*m-1)%2=(2*e)%2 at c
    omega
  change d∣(thabitNumber (n-1)*thabitNumber n)*third n ↔ _
  simp only [pr.dvd_mul,no, false_or,quadratic mem hn]

private abbrev D := 17473744753
private abbrev T := 364036349
private abbrev L := 208365870
private theorem mem_first : (26347696,D,T)∈rows := by decide

private theorem order_two : orderOf (2:ZMod D)=T := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · change (2:ZMod 17473744753)^364036349=1; reduce_mod_char
  · intro q hp dv
    have mem := (Nat.mem_primeFactorsList (by decide : T≠0)).mpr ⟨hp,dv⟩
    rw [show T.primeFactorsList=[61,5967809] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> change (2:ZMod 17473744753)^(364036349/_)≠1 <;> reduce_mod_char <;> decide

private theorem linear {e : ℕ} : D∣thabitNumber e ↔ e ≡ L [MOD T] := by
  rw [ThabitTransferClasses.linear_from_third (by decide) (at_seed mem_first).1 order_two (by decide)]
  have three : (3:ZMod D)^T=1 := by change (3:ZMod 17473744753)^364036349=1; reduce_mod_char
  have offset : 2*L ≡ 2*26347696-1 [MOD T] := by decide
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime (by decide : T.gcd 2=1) (h.2.trans offset.symm),
    fun h => ⟨three,(h.mul_left 2).trans offset⟩⟩

theorem three_classes {n : ℕ} (hn : 0 < n) : D∣product n ↔
    n ≡ 208365871 [MOD T] ∨ n ≡ 208365870 [MOD T] ∨ n ≡ 26347696 [MOD T] := by
  have pr := (facts mem_first).2.2.2.2
  have shift : n-1 ≡ L [MOD T] ↔ n ≡ L+1 [MOD T] := by
    constructor
    · intro h; simpa only [show n-1+1=n by omega] using h.add_right 1
    · intro h; apply Nat.ModEq.add_right_cancel' 1; rwa [show n-1+1=n by omega]
  change D∣(thabitNumber (n-1)*thabitNumber n)*third n ↔ _
  rw [pr.dvd_mul,pr.dvd_mul,linear,linear,quadratic mem_first hn,shift,or_assoc]

theorem no_triple_of_product {m d t n : ℕ} (mem : (m,d,t)∈rows) (hn : 37≤n)
    (hit : d∣product n) : ¬Triple n := by
  obtain ⟨proper,_,_,_,pr⟩ := facts mem
  have bound : rows.all (fun r => decide (r.2.1 < 2^35)) = true := by decide
  have small : d < 2^35 := of_decide_eq_true (List.all_eq_true.mp bound (m,d,t) mem)
  have linear_bound (e : ℕ) (he : 35≤e) : d < thabitNumber e := by
    have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
    change d < 3*2^e-1
    norm_num at z small; omega
  have third_bound : d < third n := by
    have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 35≤2*n-1 by omega)
    change d < 9*2^(2*n-1)-1
    norm_num at z small; omega
  intro prime
  change d∣(thabitNumber (n-1)*thabitNumber n)*third n at hit
  rcases pr.dvd_mul.mp hit with pair|last
  · rcases pr.dvd_mul.mp pair with left|right
    · exact Nat.not_prime_of_dvd_of_lt left proper.1 (linear_bound _ (by omega)) prime.1
    · exact Nat.not_prime_of_dvd_of_lt right proper.1 (linear_bound _ (by omega)) prime.2.1
  · exact Nat.not_prime_of_dvd_of_lt last proper.1 third_bound prime.2.2

/-- The same divisor eliminates two adjacent exponents far outside the input sieve. -/
theorem adjacent : ¬Triple 208365870 ∧ ¬Triple 208365871 := by
  constructor
  · apply no_triple_of_product mem_first (by decide)
    exact (three_classes (by decide)).mpr (Or.inr (Or.inl (Nat.ModEq.refl _)))
  · apply no_triple_of_product mem_first (by decide)
    exact (three_classes (by decide)).mpr (Or.inl (Nat.ModEq.refl _))

#print axioms no_triple_of_product
#print axioms adjacent
#print axioms at_seed
#print axioms quadratic
#print axioms even_period
#print axioms three_classes
end ThabitPositive35A
