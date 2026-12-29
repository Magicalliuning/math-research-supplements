import ProjectionReduction

/-!
# A negative control for unrestricted pair projection, in every d ≥ 3

It is not a counterexample to Zhao–Ge. The original shadow inequality
is strict in this family. Two special points encode four consecutive
complement sizes in the ordinary part.
-/
namespace VCShadow.Sections.Control
open Finset

variable {α : Type*} [DecidableEq α] {Q T S : Finset α} {x y : α} {k : ℕ}

def label (x y : α) (j : ℕ) : Finset α :=
  if j = 0 then ∅ else if j = 1 then {y} else if j = 2 then {x} else {x,y}

def band (k : ℕ) (Q : Finset α) :=
  Q.powerset.filter fun T => k ≤ T.card ∧ T.card ≤ k+3

def word (k : ℕ) (Q : Finset α) (x y : α) (T : Finset α) :=
  (Q \ T) ∪ label x y (T.card-k)

def family (k : ℕ) (Q : Finset α) (x y : α) :=
  (band k Q).image (word k Q x y)

omit [DecidableEq α] in
theorem band_iff : T ∈ band k Q ↔ T ⊆ Q ∧ k ≤ T.card ∧ T.card ≤ k+3 := by
  simp [band]

theorem label_sub (j : ℕ) : label x y j ⊆ {x,y} := by
  unfold label
  split_ifs <;> simp

theorem label_order (hne : x ≠ y) {i j : ℕ} (hi : i ≤ 3) (hj : j < i) :
    ¬ label x y i ⊆ label x y j := by
  have h : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [label,hne]
  intro h
  have he := congrArg card h
  rw [card_pair hne,card_singleton] at he
  omega

theorem not_base (hx : x ∉ Q) (hy : y ∉ Q) {i : α} {j : ℕ}
    (h : i ∈ label x y j) : i ∉ Q := by
  rcases mem_insert.mp (label_sub _ h) with rfl | h'
  · exact hx
  · exact (mem_singleton.mp h').symm ▸ hy

theorem control_ac (hx : x ∉ Q) (hy : y ∉ Q) (hne : x ≠ y) :
    IsAC (family k Q x y) := by
  intro A ha B hb hs
  obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨S,hs',rfl⟩ := mem_image.mp hb
  obtain ⟨htq,ht1,ht2⟩ := band_iff.mp ht
  obtain ⟨hsq,hs1,hs2⟩ := band_iff.mp hs'
  have hst : S ⊆ T := by
    intro i hi
    by_contra hin
    rcases mem_union.mp (hs (mem_union_left _ (mem_sdiff.mpr ⟨hsq hi,hin⟩))) with hum | hum
    · exact (mem_sdiff.mp hum).2 hi
    · exact not_base hx hy hum (hsq hi)
  have hlabel : label x y (T.card-k) ⊆ label x y (S.card-k) := by
    intro i hi
    exact (mem_union.mp (hs (mem_union_right _ hi))).resolve_left
      fun hh => not_base hx hy hi (mem_sdiff.mp hh).1
  have hc : T.card ≤ S.card := by
    by_contra! h
    exact label_order hne (by omega : T.card-k ≤ 3) (by omega : S.card-k < T.card-k) hlabel
  rw [eq_of_subset_of_card_le hst hc]

theorem word_bounds (hx : x ∉ Q) (hy : y ∉ Q) (hne : x ≠ y)
    (ht : T ∈ band k Q) :
    (word k Q x y T).card + k + 1 ≥ Q.card ∧ (word k Q x y T).card + k ≤ Q.card := by
  obtain ⟨hs,h1,h2⟩ := band_iff.mp ht
  have hd : Disjoint (Q \ T) (label x y (T.card-k)) :=
    disjoint_left.mpr fun _ hi hj => not_base hx hy hj (mem_sdiff.mp hi).1
  rw [word,card_union_of_disjoint hd,card_sdiff_of_subset hs]
  have h : T.card-k = 0 ∨ T.card-k = 1 ∨ T.card-k = 2 ∨ T.card-k = 3 := by omega
  have := card_le_card hs
  rcases h with h|h|h|h <;> rw [h] <;> simp [label,card_pair hne] <;> omega

theorem word_sub (k : ℕ) (T : Finset α) :
    word k Q x y T ⊆ insert x (insert y Q) := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp h).1)
  · rcases mem_insert.mp (label_sub _ h) with e | e
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp e)))

theorem erase_word (hx : x ∉ Q) (hy : y ∉ Q) (k : ℕ) (T : Finset α) :
    ((word k Q x y T).erase x).erase y = Q \ T := by
  ext i
  by_cases hix : i = x
  · subst i; simp [hx]
  by_cases hiy : i = y
  · subst i; simp [hy]
  have hn : i ∉ label x y (T.card-k) := fun hi =>
    (show i ∉ ({x,y} : Finset α) by simp [hix,hiy]) (label_sub _ hi)
  simp [word,hix,hiy,hn]

theorem cut_base (hx : x ∉ Q) (hy : y ∉ Q) :
    cut x y (family k Q x y) = (band k Q).image (fun T => Q \ T) := by
  ext R
  rw [in_cut,family,exists_mem_image,mem_image]
  simp only [erase_word hx hy]

theorem cmp_cut (h : ∀ R ∈ cut x y (shadow (k+3) (family k Q x y)),
      R ⊆ Q ∧ k < R.card ∧ R.card ≤ k+3)
    (hx : x ∉ Q) (hy : y ∉ Q) (hq : 2*k+5 ≤ Q.card) :
    (cut x y (shadow (k+3) (family k Q x y))).card < (cut x y (family k Q x y)).card := by
  rw [cut_base hx hy]
  have hinj : Set.InjOn (fun T => Q \ T) (band k Q) := by
    intro T ht S hs he
    change Q \ T = Q \ S at he
    ext i
    have hi := Finset.ext_iff.mp he i
    have h1 : i ∈ T → i ∈ Q := fun h => (band_iff.mp ht).1 h
    have h2 : i ∈ S → i ∈ Q := fun h => (band_iff.mp hs).1 h
    simp only [mem_sdiff] at hi
    tauto
  rw [card_image_of_injOn hinj]
  apply card_lt_card
  refine ⟨fun R hr => band_iff.mpr ⟨(h R hr).1,(h R hr).2.1.le,(h R hr).2.2⟩,?_⟩
  intro hs
  obtain ⟨T,_,ht,hc⟩ := exists_subsuperset_card_eq (n := k) (empty_subset Q) (by simp) (by omega)
  have := (h T (hs (band_iff.mpr ⟨ht,hc.ge,by omega⟩))).2.1
  omega

end VCShadow.Sections.Control
