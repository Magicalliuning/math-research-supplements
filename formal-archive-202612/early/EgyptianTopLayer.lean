import EgyptianPrimePowers

/-! Schoenfield's top prime-power test (OEIS A092671) and Egyptian fractions
with largest denominator four times a prime power. The exclusion mechanism
is Martin's prime-layer cancellation (Denser Egyptian fractions, Lemma 9). -/
namespace EgyptianTopLayer
open Finset Erdos292

/-- Numerators in lowest terms for subsets of the first m reciprocals
that contain the last reciprocal. -/
def spectrum (m : ℕ) : Finset ℤ :=
  (Ico 1 m).powerset.image fun (T : Finset ℕ) => (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num

theorem mem_spectrum {m : ℕ} {z : ℤ} : z ∈ spectrum m ↔
    ∃ T ⊆ Ico 1 m, (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num=z := by
  simp only [spectrum,mem_image,mem_powerset]

/-- For every finite Egyptian partition with maximum m*p^k, the subset of
multipliers used by denominators divisible by p^k actually realizes the test. -/
theorem necessary {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (member : m*p^k ∈ A) :
    ∃ z ∈ spectrum m, (p:ℤ) ∣ z := by
  classical
  let q := p^k
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨S,hs,hm,hsum⟩ := member
  let B := S.filter fun d => q ∣ d
  let T := B.image (fun d => d/q)
  have hmB : m*q ∈ B := mem_filter.mpr ⟨hm, dvd_mul_left _ _⟩
  have hmT : m ∈ T := by simpa [T,Nat.mul_div_cancel _ hq] using mem_image_of_mem (fun d => d/q) hmB
  have bound {x} (hx : x ∈ T) : 1 ≤ x ∧ x ≤ m := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hdS,hdq⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hs hdS)
    have eq := Nat.div_mul_cancel hdq
    exact ⟨Nat.div_pos (Nat.le_of_dvd lo hdq) hq,
      Nat.le_of_mul_le_mul_right (by rwa [eq]) hq⟩
  let r : ℚ := ∑ t ∈ T, 1/(t:ℚ)
  have rpos : 0 ≤ r := Finset.sum_nonneg fun _ _ => by positivity
  have eqr : (∑ d ∈ B, 1/(d:ℚ)) * (q:ℚ) = r := by
    change _ = ∑ t ∈ B.image (fun d => d/q), 1/(t:ℚ)
    rw [sum_image, sum_mul]
    · apply sum_congr rfl
      intro d hd
      have eq := Nat.div_mul_cancel (mem_filter.mp hd).2
      have lo := (mem_Icc.mp (hs (mem_filter.mp hd).1)).1
      have lt : 0 < d/q := Nat.div_pos (Nat.le_of_dvd lo (mem_filter.mp hd).2) hq
      have hrat : (d/q : ℕ) * (q:ℚ) = (d:ℚ) := by exact_mod_cast eq
      rw [←hrat]
      field_simp
    · intro i hi j hj eq
      simpa only [Nat.div_mul_cancel (mem_filter.mp hi).2,
        Nat.div_mul_cancel (mem_filter.mp hj).2] using congrArg (·*q) eq
  have hn : (r.num.natAbs : ℚ) = r.num := by
    have n : 0 ≤ r.num := Rat.num_nonneg.mpr rpos
    have hi : (r.num.natAbs:ℤ) = r.num := Int.natAbs_of_nonneg n
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hi
  have H : p ∣ r.num.natAbs := EgyptianPrimePowers.layer_dvd hp hk S B hs hsum
      (fun d hd => ⟨fun h => mem_filter.mpr ⟨hd,h⟩, fun h => (mem_filter.mp h).2⟩)
      r.num.natAbs r.den (by
        change (∑ d ∈ B, if d ∈ S then (1:ℚ)/d else 0) * ((r.den*q:ℕ):ℚ) = _
        rw [sum_congr rfl (fun d hd => if_pos (mem_filter.mp hd).1), Nat.cast_mul,
          mul_comm (r.den:ℚ) (q:ℚ), ←mul_assoc, eqr, Rat.mul_den_eq_num, hn])
  refine ⟨r.num, mem_spectrum.mpr ⟨T.erase m, ?_, ?_⟩, ?_⟩
  · intro d hd
    have ha := mem_erase.mp hd
    obtain ⟨lo,hi⟩ := bound ha.2
    exact mem_Ico.mpr ⟨lo, lt_of_le_of_ne hi ha.1⟩
  · dsimp [r]
    rw [add_comm, sum_erase_add _ _ hmT]
  · rw [← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr rpos)]
    exact Int.natCast_dvd_natCast.mpr H

theorem spectrum_four : spectrum 4 = {1,3,5,7,13,19,25} := by decide +kernel

private lemma four_allowed {p : ℕ} (hp : p.Prime) (test : ∃ z ∈ spectrum 4, (p:ℤ) ∣ z) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=19 := by
  obtain ⟨z,hz,hd⟩ := test
  rw [spectrum_four] at hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_cast at hd <;> have := Nat.le_of_dvd (by decide) hd <;>
    interval_cases p <;> norm_num at *

/-- A finite unit-fraction expansion of 1/a, using only denominators larger
than a, transfers any existing maximum a*q to b*q. -/
def Expansion (a b : ℕ) : Prop := ∃ T : Finset ℕ, T ⊆ Ioc a b ∧ b ∈ T ∧
    ∑ d ∈ T, (1:ℚ)/d = 1/a

theorem expand {a b q : ℕ} (ex : Expansion a b) (hq : 0 < q) (mem : a*q ∈ A) : b*q ∈ A := by
  obtain ⟨T,ht,hb,eqT⟩ := ex
  obtain ⟨S,hs,hn,eqS⟩ := mem
  let V := T.image (·*q)
  have memV : b*q ∈ V := mem_image_of_mem _ hb
  have bounds (d) (hd : d ∈ V) : a*q < d ∧ d ≤ b*q := by
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hd
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (ht ht')
    exact ⟨Nat.mul_lt_mul_of_pos_right lo hq, Nat.mul_le_mul_right _ hi⟩
  have total : ∑ d ∈ V, (1:ℚ)/d = 1/(a*q : ℕ) := by
    rw [show V = T.image (·*q) from rfl, sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_right hq eq)]
    simp only [Nat.cast_mul,one_div,mul_inv_rev]
    rw [←mul_sum]
    simpa only [one_div] using congrArg ((q:ℚ)⁻¹ * ·) eqT
  refine ⟨S.erase (a*q) ∪ V, union_subset ?_ ?_, mem_union_right _ memV, ?_⟩
  · exact (erase_subset _ _).trans (hs.trans (Icc_subset_Icc_right (bounds _ memV).1.le))
  · exact fun d hd => mem_Icc.mpr ⟨by have := (bounds d hd).1; omega, (bounds d hd).2⟩
  · rw [sum_union (disjoint_left.mpr fun d hd hv =>
        (bounds _ hv).1.not_ge (mem_Icc.mp (hs (mem_of_mem_erase hd))).2),
      total, sum_erase_add _ _ hn, eqS]

private lemma twelve : 12 ∈ A := by
  exact ⟨{2,4,6,12},by decide,by decide,by decide +kernel⟩

private lemma twenty : 20 ∈ A := by
  exact ⟨{2,4,5,20},by decide,by decide,by decide +kernel⟩

private lemma iterate {a p q : ℕ} (hp : 0 < p) (hq : 0 < q) (base : a*q ∈ A)
    (step : Expansion a (a*p)) (k : ℕ) : a*(q*p^k) ∈ A := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have h := expand step (Nat.mul_pos hq (pow_pos hp k)) ih
    convert h using 1
    rw [pow_succ]
    ring

private lemma ladder {p : ℕ} (hp : 0 < p) (keep : Expansion 12 (12*p))
    (finish : Expansion 12 (4*p)) (k : ℕ) : 4*p^(k+1) ∈ A := by
  have h : 12*(1*p^k) ∈ A := iterate hp (by decide : 0<1) (by simpa using twelve) keep k
  have out := expand finish (pow_pos hp k) (by simpa using h)
  convert out using 1
  rw [pow_succ]
  ring

theorem four_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    4*p^k ∈ A ↔ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=19 := by
  refine ⟨fun h => four_allowed hp (necessary hp hk h), ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rintro (rfl|rfl|rfl|rfl|rfl)
  · have h := iterate (a:=4) (p:=3) (q:=3) (by decide) (by decide) twelve
        ⟨{6,12},by decide,by decide,by decide +kernel⟩ k
    simpa only [pow_succ',Nat.succ_eq_add_one] using h
  · have h := iterate (a:=4) (p:=5) (q:=5) (by decide) (by decide) twenty
        ⟨{5,20},by decide,by decide,by decide +kernel⟩ k
    simpa only [pow_succ',Nat.succ_eq_add_one] using h
  · exact ladder (by decide) ⟨{14,84},by decide,by decide,by decide +kernel⟩
      ⟨{21,28},by decide,by decide,by decide +kernel⟩ k
  · exact ladder (by decide) ⟨{13,156},by decide,by decide,by decide +kernel⟩
      ⟨{26,39,52},by decide,by decide,by decide +kernel⟩ k
  · exact ladder (by decide) ⟨{19,38,228},by decide,by decide,by decide +kernel⟩
      ⟨{19,57,76},by decide,by decide,by decide +kernel⟩ k


theorem test_iff_witness {m p : ℕ} : (∃ z ∈ spectrum m, (p:ℤ) ∣ z) ↔
    ∃ T ⊆ Ico 1 m, (p:ℤ) ∣ (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨T,hT,rfl⟩ := mem_spectrum.mp hz
    exact ⟨T,hT,hd⟩
  · rintro ⟨T,hT,hd⟩
    exact ⟨_,mem_spectrum.mpr ⟨T,hT,rfl⟩,hd⟩

/-- The forward direction of the upstream statement for any positive power dividing n. -/
theorem schoenfield_necessary {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : p^k ∣ n)
    (member : OMA.S_oeis_a092671.InA092671 n) :
    ∃ T ⊆ Ico 1 (n / p^k), (p:ℤ) ∣ (1/((n / p^k : ℕ):ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  change p^k*m ∈ A at member
  rw [Nat.mul_comm] at member
  exact test_iff_witness.mp (necessary hp hk member)

/-- The full biconditional in the project's statement with quotient at most four. -/
theorem schoenfield_le_four {p k n : ℕ} (hn : 1 < n) (hp : p.Prime) (hk : 0 < k)
    (hd : p^k ∣ n) (hm : n / p^k ≤ 4) : OMA.S_oeis_a092671.InA092671 n ↔
    ∃ T ⊆ Ico 1 (n / p^k), (p:ℤ) ∣ (1/((n / p^k : ℕ):ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  by_cases h : n / p^k ≤ 3
  · exact EgyptianPrimePowers.schoenfield_small hn hp hk hd h
  refine ⟨schoenfield_necessary hp hk hd, ?_⟩
  obtain ⟨m,rfl⟩ := hd
  simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at h hm ⊢
  have eq : m = 4 := by omega
  subst m
  intro witness
  change p^k * 4 ∈ A
  rw [Nat.mul_comm]
  exact (four_iff hp hk).mpr (four_allowed hp (test_iff_witness.mpr witness))


/-- A computable whitelist depending only on m, valid for every positive exponent. -/
def primeCandidates (m : ℕ) : Finset ℕ :=
  (spectrum m).biUnion fun z => z.natAbs.primeFactors

theorem candidate_necessary {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (member : m*p^k ∈ A) : p ∈ primeCandidates m := by
  obtain ⟨z,hz,hd⟩ := necessary hp hk member
  have hm : 0 < m := by
    obtain ⟨S,hs,hmem,_⟩ := member
    exact Nat.pos_of_mul_pos_right (mem_Icc.mp (hs hmem)).1
  have positive : 0 < z := by
    obtain ⟨T,_,rfl⟩ := mem_spectrum.mp hz
    apply Rat.num_pos.mpr
    positivity
  apply mem_biUnion.mpr
  refine ⟨z,hz,Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩⟩
  · apply Int.natCast_dvd_natCast.mp
    rwa [Int.natAbs_of_nonneg positive.le]
  · exact Int.natAbs_ne_zero.mpr positive.ne'

theorem candidates_four : primeCandidates 4 = {3,5,7,13,19} := by decide +kernel

end EgyptianTopLayer

#print axioms EgyptianTopLayer.necessary
#print axioms EgyptianTopLayer.expand
#print axioms EgyptianTopLayer.spectrum_four
#print axioms EgyptianTopLayer.four_iff

#print axioms EgyptianTopLayer.schoenfield_necessary
#print axioms EgyptianTopLayer.schoenfield_le_four

#print axioms EgyptianTopLayer.candidate_necessary
#print axioms EgyptianTopLayer.candidates_four

