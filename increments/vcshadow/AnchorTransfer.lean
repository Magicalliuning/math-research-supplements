import Anchor
import TransferRigidity

/-!
# Editing one fixed coordinate before transferring weights

The auxiliary family need not be an antichain or satisfy a VC bound.
Only its projection off x, its d-shadow, and the original members
avoiding x are used.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F G : Finset (Finset α)} {c : Finset α → K} {d k : ℕ} {x : α}

structure Auxiliary (d : ℕ) (F G : Finset (Finset α)) (x : α) : Prop where
  same : project x F = project x G
  shadow_sub : shadow d G ⊆ shadow d F
  keep : ∀ A ∈ F, x ∉ A → A ∈ G

theorem auxiliary_image (d : ℕ) (x : α) (f : Finset α → Finset α)
    (hf : ∀ A ∈ F, f A = A ∨ f A = A.erase x) :
    Auxiliary d F (F.image f) x := by
  constructor
  · unfold project
    rw [image_image]
    apply image_congr
    intro A ha
    rcases hf A ha with hh | hh <;> simp [Function.comp_apply,hh]
  · intro T ht
    obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    have hs : f A ⊆ A := by
      rcases hf A ha with hh | hh
      · exact hh.subset
      rw [hh]
      exact erase_subset _ _
    exact mem_shadow.mpr ⟨hc,A,ha,htb.trans hs⟩
  intro A ha hn
  exact mem_image.mpr ⟨A,ha,(hf A ha).elim id fun hh => hh.trans (erase_eq_of_notMem hn)⟩

variable [Fintype α]

theorem Auxiliary.trace_bound (h : Auxiliary d F G x) (hg : Coherent d G c)
    (hv : F.vcDim ≤ d) (y : α) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card := by
  have hcut : cut x y F = cut x y G := by unfold cut;rw [h.same]
  have hvc : (cut x y G).vcDim ≤ d := hcut ▸ project_vc (project_vc hv x) y
  have hs : cut x y (shadow d G) ⊆ cut x y (shadow d F) :=
    image_subset_image (image_subset_image h.shadow_sub)
  rw [hcut]
  refine le_trans ?_ (card_le_card hs)
  rw [cut_as_trace] at hvc
  rw [cut_as_trace,cut_as_trace]
  exact (hg.transfer.restrict _).bound hvc

theorem Auxiliary.bound (h : Auxiliary d F G x) (hg : Coherent d G c)
    (hac : IsAC F) (hv : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card := by
  have he (H : Finset (Finset α)) (ha : IsAC H) : (cut x x H).card = H.card := by
    have hd : twins x x H = ∅ := eq_empty_of_forall_notMem fun _ ht =>
      ((twins_iff ha).mp ht).2.2.2.2 rfl
    simpa [hd] using cut_identity ha x x
  have hh := h.trace_bound hg hv x
  rwa [he F hac,he _ (shadow_ac _ _)] at hh

theorem Auxiliary.classify (h : Auxiliary d F G x) (hg : Coherent d G c)
    (hd : 1 ≤ d) (hx : x ∈ usedPoints F) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨h.bound hg hac hv,?_,layer_eq_card⟩
  intro he
  cases d with
  | zero => omega
  | succ k =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨A,hA,_⟩ := mem_used.mp hx
      refine (noGap_shadow (by decide : 1 ≤ 1) ⟨A,hA⟩ hac hv hl ?_).2.mp he
      intro S μ hgap
      have := card_pos.mpr hgap.1
      have := hgap.2.1
      omega
    have hk' : 1 ≤ k := by omega
    have hall : ExactAt k F x := by
      intro y hy
      have hc : Coherent k (twins x y F) (fun S => c (insert y S)) := by
        apply hg.strip
        intro A ha
        obtain ⟨hxa,hya,_,hay,hxy⟩ := (twins_iff hac).mp ha
        exact ⟨hya,h.keep _ hay (by simp [hxy,hxa])⟩
      have ha := twins_ac hac x y
      have hv' := double_vc (project_vc hv x) y
      have hl' := twins_rank hac hl x y
      have h1 := cut_identity hac x y
      have h2 := cut_identity (shadow_ac (k+1) F) x y
      have h3 := h.trace_bound hg hv y
      have h4 := hc.transfer.bound hv'
      have hs := shadow_twins (k := k) hac x y
      have h5 := card_le_card hs
      have heq := eq_of_subset_of_card_le hs (by omega)
      obtain ⟨hxy,A,hA,hxa,hya⟩ := mem_nbr.mp hy
      obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hh => by
        have := (hl _ hA).trans ((card_le_card hh).trans card_le_two)
        omega)
      obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
      simp only [mem_insert,mem_singleton,not_or] at hzn
      have hu := shadow_twins_support hk' hl hxy.symm hA hxa hya hza hzn.1 hzn.2
      rw [← heq] at hu
      obtain ⟨T,ht,_⟩ := mem_used.mp hu
      obtain ⟨_,B,hb,_⟩ := mem_shadow.mp ht
      exact ⟨hy,hc.rigidity hk' ⟨B,hb⟩ ha hv' hl' (by omega),heq⟩
    exact hall.layer hk' hx hac hv hl

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Auxiliary.trace_bound
#print axioms VCShadow.FieldProof.Auxiliary.classify
