import ThabitOrderRelation

/-! Every short order yields one of two binomial divisors from a rectangle.
The rectangle is independent of the three target exponents. -/
namespace ThabitOrderGrid
open ThabitLogarithmicEscape (product)
open ThabitMersenneOrderGap (collision)

private theorem difference {j e L : ℕ} {x y : Fin (L+1) × Fin (L+1)} (ne : x≠y)
    (hc : x.1.val+e*x.2.val ≡ y.1.val+e*y.2.val [MOD j]) (h : x.1.val ≤ y.1.val) :
    ∃ t ≤ L, ∃ v ≤ L, 0 < t+v ∧ (t≡e*v [MOD j] ∨ t+e*v≡0 [MOD j]) := by
  let t := y.1.val-x.1.val
  have et : y.1.val=x.1.val+t := by dsimp [t]; omega
  have ht : t ≤ L := by dsimp [t]; have := y.1.isLt; omega
  by_cases less : x.2.val ≤ y.2.val
  · let v := y.2.val-x.2.val
    have ev : y.2.val=x.2.val+v := by dsimp [v]; omega
    refine ⟨t,ht,v,by dsimp [v]; have := y.2.isLt; omega,?_,Or.inr ?_⟩
    · by_contra! z; apply ne; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · apply Nat.ModEq.add_left_cancel' (x.1.val+e*x.2.val)
      rw [et,ev] at hc
      convert hc.symm using 1 <;> ring
  · let v := x.2.val-y.2.val
    have ev : x.2.val=y.2.val+v := by dsimp [v]; omega
    refine ⟨t,ht,v,by dsimp [v]; have := x.2.isLt; omega,by dsimp [v]; omega,Or.inl ?_⟩
    apply Nat.ModEq.add_left_cancel' (x.1.val+e*y.2.val)
    rw [et,ev] at hc
    convert hc.symm using 1 <;> ring

private theorem relation {j e L : ℕ} (pos : 0 < j) (small : j < (L+1)^2) :
    ∃ t ≤ L, ∃ v ≤ L, 0 < t+v ∧ (t≡e*v [MOD j] ∨ t+e*v≡0 [MOD j]) := by
  let f (x : Fin (L+1) × Fin (L+1)) : Fin j := ⟨(x.1.val+e*x.2.val)%j,Nat.mod_lt _ pos⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [pow_two] using small)
  have h : x.1.val+e*x.2.val≡y.1.val+e*y.2.val [MOD j] := congrArg Fin.val eq
  rcases le_total x.1.val y.1.val with le|le
  · exact difference ne h le
  · exact difference ne.symm h.symm le

private theorem nine {p n : ℕ} (prime : p.Prime) (hit : p ∣ product n) : ∃ e, p ∣ 9*2^e-1 := by
  have square {e : ℕ} (h : p∣3*2^e-1) : p∣9*2^(2*e)-1 := by
    have one : 3*2^e≡1 [MOD p] := ((Nat.modEq_iff_dvd' (Nat.mul_pos (by decide) (Nat.two_pow_pos e))).mpr h).symm
    have eq : 9*2^(2*e)=(3*2^e)^2 := by rw [Nat.mul_comm 2 e,pow_mul,mul_pow]; norm_num
    rw [eq]; exact (show (3*2^e)^2≡1 [MOD p] by simpa using one.pow 2).symm.dvd'
  change p∣(ThabitNumber.thabitNumber (n-1)*ThabitNumber.thabitNumber n)*ThabitPrimeSieve.third n at hit
  rcases prime.dvd_mul.mp hit with h|h
  · rcases prime.dvd_mul.mp h with h|h
    · exact ⟨_,square h⟩
    · exact ⟨_,square h⟩
  · exact ⟨2*n-1,h⟩

def spread (a b : ℕ) := (a-b)+(b-a)

def Free (n L : ℕ) : Prop := ∀ t ≤ L, ∀ v ≤ L, 0 < t+v →
  (product n).Coprime (2^t*9^v-1) ∧ (product n).Coprime (spread (2^t) (9^v))

theorem no_short {n L j : ℕ} (free : Free n L) (pos : 0 < j) (small : j < (L+1)^2) : ¬collision n j := by
  rintro ⟨p,prime,div,ret⟩
  obtain ⟨e,hit⟩ := nine prime div
  obtain ⟨t,ht,v,hv,nonzero,rel⟩ := relation (e:=e) pos small
  have cop := free t ht v hv nonzero
  have reject {x : ℕ} (h : (product n).Coprime x) (d : p ∣ x) : False :=
    prime.not_dvd_one (h ▸ Nat.dvd_gcd div d)
  rcases rel with h|h
  · exact reject cop.1 (ThabitOrderRelation.positive (by decide) hit ret h)
  · have eq := ThabitOrderRelation.negative (by decide) hit ret h
    exact reject cop.2 (dvd_add eq.symm.dvd' eq.dvd')

#print axioms no_short
end ThabitOrderGrid
