import ShadowComplementRule

/-!
# Low-degree tests on a slice

It is convenient to state the low-degree property by annihilation:
a linear form supported on the slice and killing all inclusion
monomials through degree d also kills the test. We only need this
direction, and construct the tests explicitly by finite differences.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {Q E P N Y X S : Finset α}
variable {F : Finset (Finset α)} {d r : ℕ}
variable {l : SumRule α} {f g : Finset α → ℚ}

def incFn (S X : Finset α) : ℚ := if S ⊆ X then 1 else 0
def region (P N X : Finset α) : ℚ := if P ⊆ X ∧ Disjoint N X then 1 else 0
def NullThrough (d : ℕ) (l : SumRule α) : Prop :=
  ∀ S : Finset α, S.card ≤ d → l (incFn S) = 0
def Degree (d r : ℕ) (Q : Finset α) (f : Finset α → ℚ) : Prop :=
  ∀ l : SumRule α, OnLayer Q r l → NullThrough d l → l f = 0
def Depends (Y : Finset α) (f : Finset α → ℚ) : Prop :=
  ∀ A B : Finset α, Y ∩ A = Y ∩ B → f A = f B

theorem Degree.zero (d r : ℕ) (Q : Finset α) : Degree d r Q 0 :=
  fun l _ _ => map_zero l

theorem Degree.sub (hf : Degree d r Q f) (hg : Degree d r Q g) : Degree d r Q (f-g) := by
  intro L hl hz
  rw [map_sub,hf L hl hz,hg L hl hz,sub_zero]

theorem Degree.smul (hf : Degree d r Q f) (c : ℚ) : Degree d r Q (c • f) := by
  intro L hl hz
  rw [map_smul,hf L hl hz,smul_zero]

theorem Depends.zero (Y : Finset α) : Depends Y 0 := fun _ _ _ => rfl

theorem Depends.sub (hf : Depends Y f) (hg : Depends Y g) : Depends Y (f-g) := by
  intro A B he
  rw [Pi.sub_apply, Pi.sub_apply,hf A B he,hg A B he]

theorem Depends.smul (hf : Depends Y f) (c : ℚ) : Depends Y (c • f) := by
  intro A B he
  rw [Pi.smul_apply, Pi.smul_apply,hf A B he]

theorem Depends.mono (hf : Depends S f) (hsy : S ⊆ Y) : Depends Y f := by
  intro A B he
  apply hf
  ext i
  have hh := Finset.ext_iff.mp he i
  simp only [mem_inter] at hh ⊢
  have hi : i ∈ S → i ∈ Y := fun h => hsy h
  tauto

theorem depends_inc (S : Finset α) : Depends S (incFn S) := by
  intro A B he
  unfold incFn
  simp only [← inter_eq_left, he]

theorem region_insert (P N : Finset α) (i : α) :
    region P (insert i N) = region P N - region (insert i P) N := by
  funext X
  by_cases hi : i ∈ X <;> simp [region,insert_subset_iff,disjoint_insert_left,hi]

theorem region_degree (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d) :
    Degree d r Q (region P N) := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    rw [union_empty] at hc
    have he : region P ∅ = incFn P := by ext; simp [region,incFn]
    rw [he]
    exact fun _ _ hz => hz P hc
  | @insert i N hi ih =>
    obtain ⟨_,hd'⟩ := disjoint_insert_right.mp hd
    rw [region_insert]
    exact (ih hd' ((card_le_card (union_subset subset_union_left
        ((subset_insert _ _).trans subset_union_right))).trans hc)).sub
      (ih (disjoint_insert_left.mpr ⟨hi,hd'⟩) (by rw [insert_union, ← union_insert];exact hc))

theorem below_degree {B : Finset α} (hb : (Q \ B).card ≤ d) :
    Degree d r Q (belowFn B) := by
  intro L hl hz
  refine (hl.congr (g := region ∅ (Q \ B)) ?_).trans
    (region_degree (by simp) (by rwa [empty_union]) L hl hz)
  intro X hx _
  have he : X ⊆ B ↔ Disjoint (Q \ B) X := by
    constructor
    · exact fun h => disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (h hj)
    · intro hd i hi
      by_contra hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hx hi,hn⟩) hi
  simp [belowFn,region,he]

def Models (d r : ℕ) (Q : Finset α) (F : Finset (Finset α)) (Y : Finset α)
    (g : Finset α → ℚ) : Prop :=
  ∃ f : Finset α → ℚ, Degree d r Q f ∧ Depends Y f ∧ ∀ A ∈ F, f A = g A

theorem Models.mono (h : Models d r Q F S g) (hs : S ⊆ Y) :
    Models d r Q F Y g := by
  obtain ⟨f,h1,h2,h3⟩ := h
  exact ⟨f,h1,h2.mono hs,h3⟩

theorem Models.sub (h : Models d r Q F Y f) (h' : Models d r Q F Y g) :
    Models d r Q F Y (f-g) := by
  obtain ⟨f',hf,hf',hef⟩ := h
  obtain ⟨g',hg,hg',heg⟩ := h'
  refine ⟨f'-g',hf.sub hg,hf'.sub hg',?_⟩
  intro A ha
  rw [Pi.sub_apply, Pi.sub_apply, hef _ ha, heg _ ha]

theorem Models.on_family (h : Models d r Q F Y f) (he : ∀ A ∈ F, f A = g A) :
    Models d r Q F Y g := by
  obtain ⟨u,h1,h2,h3⟩ := h
  exact ⟨u,h1,h2,fun A ha => (h3 A ha).trans (he A ha)⟩

theorem models_region (hh : ∀ U ⊆ P ∪ N, Models d r Q F Y (incFn U)) :
    Models d r Q F Y (region P N) := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    refine (hh P subset_union_left).on_family ?_
    intro A _
    simp [incFn,region]
  | @insert i N _ ih =>
    rw [region_insert]
    exact (ih (P := P) fun U hu => hh U (hu.trans
      (union_subset subset_union_left ((subset_insert _ _).trans subset_union_right)))).sub
      (ih (P := insert i P) (by rw [insert_union, ← union_insert];exact hh))

theorem models_raise (hd : Disjoint P N)
    (hm : Models d r Q F Y (region P N))
    (hlow : ∀ U ⊂ P ∪ N, Models d r Q F Y (incFn U)) :
    Models d r Q F Y (incFn (P ∪ N)) := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    rw [union_empty]
    refine hm.on_family ?_
    intro A _
    simp [incFn,region]
  | @insert i N hi ih =>
    obtain ⟨hip,hd'⟩ := disjoint_insert_right.mp hd
    have hless : P ∪ N ⊂ P ∪ insert i N := by
      rw [union_insert]
      exact ssubset_insert (by simp [hi,hip])
    have hsmall : Models d r Q F Y (region P N) :=
      models_region fun U hu => hlow U ⟨hu.trans hless.1, fun hn => hless.2 (hn.trans hu)⟩
    have heq : insert i P ∪ N = P ∪ insert i N := by rw [union_insert,insert_union]
    rw [← heq]
    apply ih (disjoint_insert_left.mpr ⟨hi,hd'⟩)
    · refine (hsmall.sub hm).on_family ?_
      intro A _
      rw [region_insert, sub_sub_cancel]
    · rw [heq]
      exact hlow

theorem vc_models (hvc : F.vcDim ≤ d) (r : ℕ) (Q S : Finset α) :
    Models d r Q F S (incFn S) := by
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hl : S.card ≤ d
    · exact ⟨incFn S,fun _ _ hz => hz S hl,depends_inc _,fun _ _ => rfl⟩
    have hsh : ¬F.Shatters S := fun hs => hl (hs.card_le_vcDim.trans hvc)
    unfold Shatters at hsh
    push Not at hsh
    obtain ⟨P,hp,hn⟩ := hsh
    have hm : Models d r Q F S (region P (S \ P)) := by
      refine ⟨0,Degree.zero _ _ _,Depends.zero _,?_⟩
      intro A ha
      exact (if_neg (fun h => hn A ha ((cond_for_pattern hp A).mp h))).symm
    have hh := models_raise (P := P) (N := S \ P) disjoint_sdiff hm (by
      rw [union_sdiff_of_subset hp]
      intro U hu
      exact (ih U.card (by have := card_lt_card hu; omega) U rfl).mono hu.1)
    rwa [union_sdiff_of_subset hp] at hh

end VCShadow
