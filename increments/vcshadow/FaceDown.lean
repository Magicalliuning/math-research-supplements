import ResonantStep

/-!
# Splitting the inclusion map between two actual shadows

The interval indicator of [P,X] on rank r can be lifted from rank d
when d + |P| ≤ |X| ≤ d + r. Taking P of size r gives unit vectors.
Only the characteristic through d matters.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {d r n k : ℕ} {P X : Finset α}

theorem GoodScalars.factorial_ne (h : GoodScalars K d) (hn : n ≤ d) :
    (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (h 0 (n+1) (Nat.succ_pos _) hn).symm
    rw [Nat.cast_zero] at hh
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero hh (ih (by omega))

theorem GoodScalars.choose_ne (h : GoodScalars K d) (hk : k ≤ n) (hn : n ≤ d) :
    (n.choose k : K) ≠ 0 := by
  have hh := h.factorial_ne hn
  rw [← Nat.choose_mul_factorial_mul_factorial hk,Nat.cast_mul,Nat.cast_mul] at hh
  intro he
  simp [he] at hh

def down (K : Type*) [Field K] (d r : ℕ) (F : Finset (Finset α)) :
    (shadow d F → K) →ₗ[K] (shadow r F → K) where
  toFun μ T := moment μ T.val
  map_add' μ ν := by
    funext T
    simp only [moment,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl (fun A _ => by split <;> simp)
  map_smul' c μ := by
    funext T
    simp only [moment,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun A _ => by split <;> simp)

theorem down_row (h : GoodScalars K d) (hr : r ≤ d) (hx : InHull F X)
    (hlo : d ≤ X.card) (hhi : X.card ≤ d + r) :
    (fun T : shadow r F => if T.val ⊆ X then (1 : K) else 0) ∈
      LinearMap.range (down K d r F) := by
  let c : K := 1 / ((X.card - r).choose (d - r) : K)
  refine ⟨fun U => if U.val ⊆ X then c else 0,?_⟩
  funext T
  change moment _ T.val = _
  unfold moment
  have ht := (mem_shadow.mp T.property).1
  by_cases hs : T.val ⊆ X
  · rw [if_pos hs]
    have hi (U : shadow d F) :
        (if T.val ⊆ U.val then if U.val ⊆ X then c else 0 else 0) =
        (if T.val ⊆ U.val ∧ U.val ⊆ X then c else 0) := by
      by_cases hh : T.val ⊆ U.val <;> simp [hh]
    simp_rw [hi]
    rw [← sum_filter,sum_const,nsmul_eq_mul,fibre_card hx hs d (by omega),ht]
    exact mul_div_cancel₀ _ (h.choose_ne (by omega) (by omega))
  rw [if_neg hs]
  refine sum_eq_zero ?_
  intro U _
  by_cases ht' : T.val ⊆ U.val
  · simp [ht',show ¬ U.val ⊆ X from fun hu => hs (ht'.trans hu)]
  simp [ht']

theorem down_interval (h : GoodScalars K d) (hr : r ≤ d) (hx : InHull F X)
    (hpx : P ⊆ X) (hlo : d + P.card ≤ X.card) (hhi : X.card ≤ d + r) :
    (fun T : shadow r F => if P ⊆ T.val ∧ T.val ⊆ X then (1 : K) else 0) ∈
      LinearMap.range (down K d r F) := by
  induction P using Finset.induction_on generalizing X with
  | empty => simpa using down_row h hr hx (by omega) hhi
  | @insert i P hi ih =>
    obtain ⟨hix,hsub⟩ := insert_subset_iff.mp hpx
    rw [card_insert_of_notMem hi] at hlo
    have hx' : InHull F (X.erase i) := by
      obtain ⟨A,ha,hxa⟩ := hx
      exact ⟨A,ha,(erase_subset _ _).trans hxa⟩
    have hc := card_erase_of_mem hix
    have hmem := (LinearMap.range (down K d r F)).sub_mem
      (ih hx hsub (by omega) hhi)
      (ih hx' (subset_erase.mpr ⟨hsub,hi⟩) (by omega) (by omega))
    refine Eq.mp (congrArg (· ∈ LinearMap.range (down K d r F)) ?_) hmem
    funext T
    simp only [Pi.sub_apply,insert_subset_iff,subset_erase]
    by_cases hiT : i ∈ T.val <;> simp [hiT]

theorem down_unit (h : GoodScalars K d) (hr : r ≤ d)
    (hl : ∀ A ∈ F, d + r ≤ A.card) (R : shadow r F) :
    (fun T : shadow r F => if R = T then (1 : K) else 0) ∈
      LinearMap.range (down K d r F) := by
  obtain ⟨hc,A,ha,hra⟩ := mem_shadow.mp R.property
  obtain ⟨X,hx,hxa,hxc⟩ := exists_subsuperset_card_eq hra (by omega) (hl A ha)
  have hm := down_interval h hr (show InHull F X from ⟨A,ha,hxa⟩) hx (by omega) hxc.le
  refine Eq.mp (congrArg (· ∈ LinearMap.range (down K d r F)) ?_) hm
  funext T
  have he : (R.val ⊆ T.val ∧ T.val ⊆ X) ↔ R = T :=
    ⟨fun hh => Subtype.ext (eq_of_subset_of_card_le hh.1
      ((mem_shadow.mp T.property).1.trans hc.symm).le),fun he => he ▸ ⟨Subset.rfl,hx⟩⟩
  simp only [he]

theorem down_surjective (h : GoodScalars K d) (hr : r ≤ d)
    (hl : ∀ A ∈ F, d + r ≤ A.card) :
    Function.Surjective (down K d r F) := by
  intro v
  change v ∈ LinearMap.range (down K d r F)
  have he : v = ∑ R : shadow r F, v R •
      (fun T : shadow r F => if R = T then (1 : K) else 0) := by
    funext T
    simp [sum_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun R _ => Submodule.smul_mem _ _ (down_unit h hr hl R))

theorem down_split (h : GoodScalars K d) (hr : r ≤ d)
    (hl : ∀ A ∈ F, d + r ≤ A.card) :
    ∃ f : (shadow r F → K) →ₗ[K] (shadow d F → K),
      (down K d r F).comp f = LinearMap.id :=
  (down K d r F).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (down_surjective h hr hl))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.down_interval
#print axioms VCShadow.FieldProof.down_split
