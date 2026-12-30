import PivotResidues

/-!
# The extra layer in the prime-field calculation

Suppose all member sizes have image r in the field, 0 ≤ r < d.
The moments of order r must be recorded separately. The d-moment
vector itself has all its moments of order r equal to zero.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {r d s : ℕ} {S : Finset α}

def Level (K : Type*) [Field K] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, (A.card : K) = (r : K)

def GoodScalars (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ a b : ℕ, a < b → b ≤ d → (a : K) ≠ (b : K)

theorem prime_scalars {p : ℕ} [Fact p.Prime] (hp : d < p) : GoodScalars (ZMod p) d := by
  intro a b hab hbd
  rw [Ne,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show a < p by omega),
    Nat.mod_eq_of_lt (show b < p by omega)]
  exact hab.ne

omit [DecidableEq α] in
theorem level_iff {p : ℕ} [Fact p.Prime] (hr : r < p) :
    Level (ZMod p) r F ↔ ∀ A ∈ F, A.card % p = r := by
  simp only [Level,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr]

theorem uniform_level (K : Type*) [Field K] (F : Finset (Finset α)) (d : ℕ) :
    Level K d (shadow d F) := fun _ h => congrArg Nat.cast (mem_shadow.mp h).1

variable [Fintype α]

theorem Level.step (h : Level K r F) (μ : F → K) (S : Finset α) :
    ((r : K) - S.card) * moment μ S =
      ∑ i ∈ univ \ S, moment μ (insert i S) := by
  unfold moment
  rw [sum_comm (s := univ \ S),mul_sum]
  refine sum_congr rfl ?_
  intro A _
  by_cases hs : S ⊆ A.val
  · rw [if_pos hs]
    have hsub : A.val \ S ⊆ univ \ S :=
      fun _ hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    rw [← sum_subset hsub (f := fun i => if insert i S ⊆ A.val then μ A else 0) (by
      intro i hi hn
      exact if_neg (fun hia => hn (mem_sdiff.mpr ⟨(insert_subset_iff.mp hia).1,(mem_sdiff.mp hi).2⟩)))]
    have hsum : (∑ i ∈ A.val \ S, if insert i S ⊆ A.val then μ A else 0) =
        ∑ _i ∈ A.val \ S, μ A := sum_congr rfl fun _ hi =>
          if_pos (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1,hs⟩)
    rw [hsum,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs),h A.val A.property]
  simp [insert_subset_iff,hs]

theorem Level.through (h : Level K r F) (hsc : GoodScalars K d) (μ : F → K)
    (hrs : r < s) (hs : s ≤ d) :
    ∃ c : K, c ≠ 0 ∧ ∀ S : Finset α, S.card = s →
      moment (incidence K d F μ) S = c * moment μ S := by
  generalize hn : d - s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases hs.eq_or_lt with he | hlt
    · subst s
      refine ⟨1,one_ne_zero,?_⟩
      intro T ht
      rw [one_mul]
      by_cases hT : T ∈ shadow d F
      · exact moment_member (incidence K d F μ) (shadow_ac _ _) ⟨T,hT⟩
      rw [absent_zero μ ht hT]
      refine sum_eq_zero ?_
      intro B _
      exact if_neg fun hb => hT ((eq_of_subset_of_card_le hb
        ((mem_shadow.mp B.property).1.trans ht.symm).le).symm ▸ B.property)
    obtain ⟨c,hc,hnext⟩ := ih (d-(s+1)) (by omega) (by omega : r < s+1) (by omega) rfl
    have h1 : (d : K) - s ≠ 0 := sub_ne_zero.mpr (hsc s d hlt le_rfl).symm
    have h2 : (r : K) - s ≠ 0 := sub_ne_zero.mpr (hsc r s hrs hs)
    refine ⟨(c * ((r : K)-s)) / ((d : K)-s),div_ne_zero (mul_ne_zero hc h2) h1,?_⟩
    intro T ht
    have hx := (uniform_level K F d).step (incidence K d F μ) T
    have hy := h.step μ T
    rw [ht] at hx hy
    have hh (i : α) (hi : i ∈ univ \ T) := hnext (insert i T)
      ((card_insert_of_notMem (mem_sdiff.mp hi).2).trans (congrArg (·+1) ht))
    rw [sum_congr rfl hh,← mul_sum,← hy] at hx
    apply mul_left_cancel₀ h1
    rw [hx,← mul_assoc ((d : K) - s),mul_div_cancel₀ _ h1,mul_assoc]

theorem Level.annihilates (h : Level K r F) (hsc : GoodScalars K d)
    (hr : r < d) (μ : F → K) (hs : S.card = r) :
    moment (incidence K d F μ) S = 0 := by
  obtain ⟨c,_,hnext⟩ := h.through hsc μ (Nat.lt_succ_self r) hr
  have hx := (uniform_level K F d).step (incidence K d F μ) S
  have hy := h.step μ S
  have hh (i : α) (hi : i ∈ univ \ S) := hnext (insert i S)
    ((card_insert_of_notMem (mem_sdiff.mp hi).2).trans (congrArg (·+1) hs))
  rw [sum_congr rfl hh,← mul_sum,← hy,hs,sub_self,zero_mul,mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left
    (sub_ne_zero.mpr (hsc r d hr le_rfl).symm)

theorem Level.lower_zero (h : Level K r F) (hsc : GoodScalars K d) (hr : r ≤ d)
    {μ : F → K} (hz : incidence K r F μ = 0) (hs : S.card ≤ r) :
    moment μ S = 0 := by
  generalize hn : r - S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases hs.eq_or_lt with he | hlt
    · exact exact_moments_zero hz S he
    have he := h.step μ S
    have hzero : ∑ i ∈ univ \ S, moment μ (insert i S) = 0 := by
      refine sum_eq_zero ?_
      intro i hi
      have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
      exact ih (r-(insert i S).card) (by omega) (by omega) rfl
    exact (mul_eq_zero.mp (he.trans hzero)).resolve_left
      (sub_ne_zero.mpr (hsc _ _ hlt hr).symm)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Level.through
#print axioms VCShadow.FieldProof.Level.annihilates
#print axioms VCShadow.FieldProof.Level.lower_zero
