import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Data.Finset.Card
open Finset
namespace StrictDescent

variable {F ι : Type*} [Field F] [Fintype ι]

theorem pole (K : Subring F) (x : F) (ht : ¬ IsIntegral K x) :
    ∃ V : ValuationSubring F, K ≤ V.toSubring ∧ 1 < V.valuation x := by
  by_contra! h
  apply ht
  change x ∈ (integralClosure K F).toSubring
  have hi := iInf_valuationSubring_superset (s := (K : Set F))
  rw [Subring.closure_eq] at hi
  rw [← hi,Subring.mem_iInf]
  exact fun V => (V.1.valuation_le_one_iff x).mp (h V.1 V.2)

theorem hyperplane (K : Subring F) (z : ι → F) (l : F) (i : ι)
    (ht : ¬ IsIntegral K (z i / l)) :
    ∃ (V : ValuationSubring F) (j : ι) (w : ι → V) (a : V),
      K ≤ V.toSubring ∧ z j ≠ 0 ∧ (∀ k, (w k : F) = z k / z j) ∧
      (a : F) = l / z j ∧ IsLocalRing.residue V (w j) = 1 ∧
      IsLocalRing.residue V a = 0 := by
  classical
  obtain ⟨V,hV,hi⟩ := pole K (z i / l) ht
  let v := V.valuation
  have hl : 0 < v l := by
    apply pos_of_ne_zero
    rw [v.ne_zero_iff]
    intro h
    simp [h] at hi
  have hi' : v l < v (z i) := by
    change 1 < v (z i / l) at hi
    rwa [v.map_div,lt_div_iff₀ hl,one_mul] at hi
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun k => v (z k)) ⟨i,mem_univ _⟩
  have ha := lt_of_lt_of_le hi' (hj i (mem_univ _))
  have hp : 0 < v (z j) := hl.trans ha
  have hz := v.ne_zero_iff.mp hp.ne'
  have hw (k : ι) : z k / z j ∈ V := by
    rw [← V.valuation_le_one_iff, V.valuation.map_div,div_le_one₀ hp]
    exact hj k (mem_univ _)
  have ha' : v (l / z j) < 1 := by rwa [v.map_div,div_lt_one₀ hp]
  let w : ι → V := fun k => ⟨_,hw k⟩
  let a : V := ⟨l / z j,(V.valuation_le_one_iff _).mp ha'.le⟩
  refine ⟨V,j,w,a,hV,hz,fun _ => rfl,rfl,?_,?_⟩
  · have he : w j = 1 := Subtype.ext (div_self hz)
    rw [he,map_one]
  · by_contra hn
    exact ha'.ne ((V.valuation_eq_one_iff a).mp
      ((IsLocalRing.residue_ne_zero_iff_isUnit a).mp hn))

omit [Fintype ι] in
theorem someRatio (K : Subring F) (z : ι → F) (l : F) (i b : ι)
    (hl : l ≠ 0) (hb : z b = 1) (hi : ¬ IsAlgebraic K (z i)) :
    ∃ j, ¬ IsIntegral K (z j / l) := by
  by_contra! h
  have ha := (h i).isAlgebraic.mul (h b).isAlgebraic.inv
  rw [← div_eq_mul_inv,div_div_div_cancel_right₀ hl,hb,div_one] at ha
  exact hi ha

theorem lostMark [DecidableEq F] (z : ι → F) (i : ι) (hi : z i = 0) :
    (insert (0 : F) (univ.image z)).card ≤ Fintype.card ι := by
  have h : (0 : F) ∈ univ.image z := mem_image.mpr ⟨i,mem_univ _,hi⟩
  rw [insert_eq_of_mem h]
  exact card_image_le

theorem lostSupport (S : Finset ℕ) (c : ℕ → F) [DecidableEq F]
    (f : ℕ) (hf : f ∈ S) (hc : c f = 0) : (S.filter (fun i => c i ≠ 0)).card < S.card :=
  card_lt_card (filter_ssubset.mpr ⟨f,hf,not_not.mpr hc⟩)

theorem zeroRow {κ : Type*} (S : Finset κ) (c : F) (a : κ → F) (e : κ → ℕ)
    (he : ∀ i ∈ S, 0 < e i) (h : c + ∑ i ∈ S, a i * (0 : F)^e i = 0) : c = 0 := by
  have hh : ∑ i ∈ S, a i * (0 : F)^e i = 0 := sum_eq_zero (fun i hi => by
    rw [zero_pow (he i hi).ne',mul_zero])
  simpa [hh] using h

theorem powers (t : F) (g i j : ℕ) (h : i ≤ j) :
    t^(g*j) = t^(g*i) * (t^g)^(j-i) := by
  rw [← pow_mul,← pow_add,← Nat.mul_add,Nat.add_sub_of_le h]

theorem mustUseZero [DecidableEq F] (S : Finset F) (orders : F → Finset ℕ)
    (k : ℕ) (hs : S.card ≤ k+1)
    (hc : ∀ x ∈ S, x ≠ 0 → (orders x).card < k)
    (hn : k*k < (S.biUnion orders).card) : (0 : F) ∈ S := by
  by_contra hz
  have hh : (S.biUnion orders).card ≤ S.card*(k-1) := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s := S) (g := fun _ => k-1) (f := fun x => (orders x).card)
      (fun x hx => by
        have hw := hc x hx (by intro e; exact hz (e ▸ hx))
        omega)
    simpa using h
  have h1 := Nat.mul_le_mul_right (k-1) hs
  have hp : (k+1)*(k-1) ≤ k*k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one]
      rw [Nat.add_mul,Nat.mul_add (k+1),Nat.one_mul,Nat.mul_one]
      omega
  exact (not_le_of_gt hn) (hh.trans (h1.trans hp))

theorem smallGenerator {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (x z : F) (p : ℕ) (h : x^p = z)
    (hz : v z < 1) : v x < 1 := by
  by_contra! hx
  rw [← h,map_pow] at hz
  exact hz.not_ge (one_le_pow₀ hx)

end StrictDescent
#print axioms StrictDescent.pole
#print axioms StrictDescent.hyperplane
#print axioms StrictDescent.someRatio
#print axioms StrictDescent.lostMark
#print axioms StrictDescent.lostSupport
#print axioms StrictDescent.zeroRow
#print axioms StrictDescent.powers
#print axioms StrictDescent.mustUseZero
#print axioms StrictDescent.smallGenerator
