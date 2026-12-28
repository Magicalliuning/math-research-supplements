import ThabitSmoothReciprocalTail

/-! For an odd integer with a smooth divisor sum, the excess of the divisor sum
over the integer is uniformly small when its prime divisors are all large. -/
namespace ThabitSmoothRoughAbundance
open Finset ArithmeticFunction ThabitSmoothReciprocalTail
open ThabitSmoothDivisorSums (Smooth)

private theorem loss (s : Finset ℕ) :
    1-(∑ p ∈ s, 1/((p:ℚ)+1)) ≤ ∏ p ∈ s, (p:ℚ)/(p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s fresh ih =>
    rw [sum_insert fresh,prod_insert fresh]
    let t : ℚ := 1/((p:ℚ)+1)
    have tp : 0 ≤ t := by dsimp [t]; positivity
    have upper : (∏ q ∈ s, (q:ℚ)/(q+1)) ≤ 1 := by
      apply Finset.prod_le_one
      · intro i _; positivity
      · intro i _; exact (div_le_one (by positivity)).mpr (by linarith)
    have cost := mul_le_mul_of_nonneg_left upper tp
    have eq : (p:ℚ)/(p+1)=1-t := by dsimp [t]; field_simp; ring
    rw [eq]; change 1-(t+_) ≤ _
    nlinarith only [ih,cost]

private theorem prime_sum {s : Finset ℕ} {B : ℕ} (bp : 0 < B) (h : ℕ) (cut : B ≤ 3^h)
    (form : ∀ p ∈ s, ∃ z : ℕ × ℕ, p+1=3^z.1*2^z.2) (rough : ∀ p ∈ s, B ≤ p+1) :
    (∑ p ∈ s, 1/((p:ℚ)+1)) ≤ (2*h+3)/(B:ℚ) := by
  classical
  let repr (p : ℕ) : ℕ × ℕ := if f : ∃ z : ℕ × ℕ, p+1=3^z.1*2^z.2 then f.choose else (0,0)
  have sh (p : ℕ) (mem : p ∈ s) : p+1=3^(repr p).1*2^(repr p).2 := by
    unfold repr; rw [dif_pos (form p mem)]; exact (form p mem).choose_spec
  let V := s.sup (fun p => (repr p).1)+1
  let U := s.sup (fun p => (repr p).2)+1
  let term (z : ℕ × ℕ) := weight B ((3:ℚ)^z.1*2^z.2)
  have same (p : ℕ) (mem : p ∈ s) : term (repr p) = 1/((p:ℚ)+1) := by
    have cast : (p:ℚ)+1=3^(repr p).1*2^(repr p).2 := by exact_mod_cast sh p mem
    dsimp [term]; rw [←cast,weight,if_pos (by exact_mod_cast rough p mem)]
  have inj : Set.InjOn repr s := by
    intro a ha b hb eq; have la := sh a ha; have lb := sh b hb; rw [eq] at la; omega
  have sub : s.image repr ⊆ (range V) ×ˢ (range U) := by
    intro z mem; obtain ⟨p,mp,rfl⟩ := mem_image.mp mem
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun p => (repr p).1) mp)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun p => (repr p).2) mp))⟩
  calc (∑ p ∈ s, 1/((p:ℚ)+1)) = ∑ z ∈ s.image repr, term z := by rw [sum_image inj]; apply sum_congr rfl; intro p mp; exact (same p mp).symm
       _ ≤ ∑ z ∈ (range V) ×ˢ (range U), term z := by
          apply sum_le_sum_of_subset_of_nonneg sub; intro z _ _; dsimp [term,weight]; split <;> positivity
       _ = rectangle B 1 U V := by simp [rectangle,row,term,Finset.sum_product]
       _ ≤ _ := tail (by exact_mod_cast bp) (by decide) h U V (by simpa using (show (B:ℚ) ≤ 3^h by exact_mod_cast cut))

theorem abundance {x B : ℕ} (odd : Odd x) (smooth : Smooth (sigma 1 x)) (bp : 0 < B)
    (h : ℕ) (cut : B ≤ 3^h) (rough : ∀ p, p.Prime → p ∣ x → B ≤ p+1) :
    ((B:ℚ)-(2*h+3))*(sigma 1 x:ℕ) ≤ B*x := by
  obtain ⟨sq,factors⟩ := ThabitSmoothDivisorSums.factors odd smooth
  have cap := prime_sum (s:=x.primeFactors) bp h cut (fun p mem => by
    obtain ⟨u,v,eq⟩ := ThabitRoughSmoothWindow.shape (Nat.succ_pos p) (factors p (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem))
    exact ⟨(v,u),eq.trans (Nat.mul_comm ..)⟩) (fun p m => rough p (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m))
  have sig : ∏ p ∈ x.primeFactors, (p+1) = sigma 1 x := by
    rw [← isMultiplicative_sigma.prod_primeFactors sq]; apply prod_congr rfl; intro p mp
    exact (ThabitDyadicProducts.sigma_prime (Nat.prime_of_mem_primeFactors mp)).symm
  have sx : 0 < sigma 1 x := by rw [←sig]; exact Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have l := loss x.primeFactors
  rw [Finset.prod_div_distrib] at l
  have prod1 : (∏ p ∈ x.primeFactors, (p:ℚ))=x := by
    simpa only [Nat.cast_prod] using congrArg (fun z : ℕ => (z:ℚ)) (Nat.prod_primeFactors_of_squarefree sq)
  have prod2 : (∏ p ∈ x.primeFactors, ((p:ℚ)+1))=sigma 1 x := by exact_mod_cast sig
  rw [prod1,prod2] at l
  have combined : 1-(2*(h:ℚ)+3)/B ≤ (x:ℚ)/sigma 1 x := (sub_le_sub_left cap 1).trans l
  have bq : (0:ℚ)<B := by exact_mod_cast bp
  have sqpos : (0:ℚ)<sigma 1 x := by exact_mod_cast sx
  field_simp [bq.ne',sqpos.ne'] at combined
  linarith only [combined]

#print axioms abundance
end ThabitSmoothRoughAbundance
