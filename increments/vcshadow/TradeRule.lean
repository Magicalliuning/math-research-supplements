import FieldMoments
import Mathlib.Tactic.Abel

/-!
# Signed differences on disjoint pairs

The linear rules here adapt ShadowPairs in this repository to a field
and a fixed core. The tests are upper inclusion moments.
-/
namespace VCShadow.FieldProof
open Finset

variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]

abbrev Rule (K α : Type*) [Field K] := (Finset α → K) →ₗ[K] K

def test (K : Type*) [Field K] (S X : Finset α) : K :=
  if S ⊆ X then 1 else 0

def supported (l : Rule K α) (Q : Finset α) (d : ℕ) : Prop :=
  ∀ f : Finset α → K, (∀ X ⊆ Q, X.card = d → f X = 0) → l f = 0

def diff (l : Rule K α) (a b : α) : Rule K α where
  toFun f := l fun X => f (insert a X) - f (insert b X)
  map_add' f g := by
    rw [← map_add]
    apply congrArg l
    funext X
    simp only [Pi.add_apply]
    abel
  map_smul' c f := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg l
    funext X
    simp only [Pi.smul_apply,smul_sub]

variable {l : Rule K α} {Q T S R Y : Finset α} {d : ℕ} {a b : α}

omit [DecidableEq α] in
theorem supported.congr (h : supported l Q d) {f g : Finset α → K}
    (he : ∀ X ⊆ Q, X.card = d → f X = g X) : l f = l g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h _ (fun X hx hc => sub_eq_zero.mpr (he X hx hc))

theorem supported.subset (h : supported l Q d) (hs : l (test K S) ≠ 0) :
    S ⊆ Q := by
  by_contra hn
  exact hs (h _ (fun _ hx _ => if_neg (fun hi => hn (hi.trans hx))))

theorem supported.diff_support (h : supported l Q d) (ha : a ∉ Q) (hb : b ∉ Q) :
    supported (diff l a b) (insert a (insert b Q)) (d+1) := by
  intro f hf
  apply h
  intro X hx hc
  have hsub : X ⊆ insert a (insert b Q) :=
    hx.trans ((subset_insert _ _).trans (subset_insert _ _))
  rw [hf (insert a X) (insert_subset_iff.mpr ⟨mem_insert_self _ _,hsub⟩)
    (by rw [card_insert_of_notMem (fun hh => ha (hx hh)),hc]),
    hf (insert b X) (insert_subset_iff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hsub⟩)
      (by rw [card_insert_of_notMem (fun hh => hb (hx hh)),hc]),sub_zero]

theorem supported.eval_diff (h : supported l Q d) (ha : a ∉ Q) (hb : b ∉ Q)
    (hab : a ≠ b) (S : Finset α) :
    diff l a b (test K S) =
    if a ∈ S then
      if b ∈ S then 0 else l (test K (S.erase a))
    else
      if b ∈ S then -l (test K (S.erase b)) else 0 := by
  change l (fun X => test K S (insert a X) - test K S (insert b X)) = _
  have hpos (i : α) (X : Finset α) :
      S ⊆ insert i X ↔ S.erase i ⊆ X := by
    constructor
    · intro hh j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      exact (mem_insert.mp (hh hj')).resolve_left hne
    intro hh j hj
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun hn => hh (mem_erase.mpr ⟨hn,hj⟩)))
  have hna (X : Finset α) (hx : X ⊆ Q) (hsa : a ∈ S) : ¬ S ⊆ insert b X :=
    fun hh => ha (hx ((mem_insert.mp (hh hsa)).resolve_left hab))
  have hnb (X : Finset α) (hx : X ⊆ Q) (hsb : b ∈ S) : ¬ S ⊆ insert a X :=
    fun hh => hb (hx ((mem_insert.mp (hh hsb)).resolve_left hab.symm))
  by_cases hsa : a ∈ S
  · rw [if_pos hsa]
    by_cases hsb : b ∈ S
    · rw [if_pos hsb]
      exact h _ (fun X hx _ => by simp [test,hna X hx hsa,hnb X hx hsb])
    rw [if_neg hsb]
    exact h.congr fun X hx _ => by simp [test,hna X hx hsa,hpos a X]
  rw [if_neg hsa]
  by_cases hsb : b ∈ S
  · rw [if_pos hsb,← map_neg]
    exact h.congr fun X hx _ => by simp [test,hnb X hx hsb,hpos b X]
  rw [if_neg hsb]
  exact h _ (fun X _ _ => by simp [test,hpos a X,hpos b X,erase_eq_of_notMem hsa,
    erase_eq_of_notMem hsb])

theorem supported.hits_one (h : supported l Q d) (ha : a ∉ Q) (hb : b ∉ Q)
    (hab : a ≠ b) (hs : diff l a b (test K S) ≠ 0) :
    (a ∈ S ∧ b ∉ S ∧ l (test K (S.erase a)) ≠ 0) ∨
    (b ∈ S ∧ a ∉ S ∧ l (test K (S.erase b)) ≠ 0) := by
  rw [h.eval_diff ha hb hab S] at hs
  by_cases hx : a ∈ S <;> by_cases hy : b ∈ S <;> simp_all

def coord (K : Type*) [Field K] (U X : Finset α) : K :=
  if U = X then 1 else 0

theorem supported.realize {F : Finset (Finset α)} (h : supported l Q d)
    (hq : InHull F Q) :
    ∃ v : shadow d F → K, ∀ S : Finset α, moment v S = l (test K S) := by
  refine ⟨fun U => l (coord K U.val),?_⟩
  intro S
  have he (U : shadow d F) :
      (if S ⊆ U.val then l (coord K U.val) else 0) =
      l (if S ⊆ U.val then coord K U.val else 0) := by split <;> simp
  unfold moment
  simp_rw [he]
  rw [← map_sum]
  apply h.congr
  intro X hx hc
  obtain ⟨A,ha,hqa⟩ := hq
  let U : shadow d F := ⟨X,mem_shadow.mpr ⟨hc,A,ha,hx.trans hqa⟩⟩
  rw [sum_apply,sum_eq_single U]
  · by_cases hs : S ⊆ X <;> simp [U,test,coord,hs]
  · intro V _ hv
    have hn : V.val ≠ X := fun heq => hv (Subtype.ext heq)
    by_cases hs : S ⊆ V.val <;> simp [hs,coord,hn]
  · intro hn
    exact (hn (mem_univ _)).elim

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.supported.hits_one
#print axioms VCShadow.FieldProof.supported.realize
