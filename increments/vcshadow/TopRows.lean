import UniformPivot

/-!
# Ordered truncation and independent d-shadow rows

Retain the m largest points of each set in a common order. Distinct output
rows are independent. A priority set can be put before all other points.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d m : ℕ} {F G : Finset (Finset α)}
    {A B X Y : Finset α}

def TopRow (w : α → ℕ) (m : ℕ) (A X : Finset α) : Prop :=
  X ⊆ A ∧ X.card = m ∧ ∀ i ∈ X, ∀ j ∈ A, j ∉ X → w j < w i

theorem top_exists {w : α → ℕ} (hw : Function.Injective w) (h : m ≤ A.card) :
    ∃ X, TopRow w m A X := by
  obtain ⟨X,hx,hmax⟩ := (A.powersetCard m).exists_max_image
    (fun T => ∑ i ∈ T, w i) (by
      obtain ⟨X,_,hx,hc⟩ := exists_subsuperset_card_eq (empty_subset A) (by simp) h
      exact ⟨X,mem_powersetCard.mpr ⟨hx,hc⟩⟩)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  refine ⟨X,hs,hc,?_⟩
  intro i hi j hj hn
  have hj' : j ∉ X.erase i := fun he => hn (mem_of_mem_erase he)
  have hmem : insert j (X.erase i) ∈ A.powersetCard m := by
    refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hj,(erase_subset i X).trans hs⟩,?_⟩
    rw [card_insert_of_notMem hj',card_erase_add_one hi,hc]
  have hle := hmax _ hmem
  rw [sum_insert hj',← add_sum_erase _ w hi] at hle
  have hne : w j ≠ w i := fun he => hn (hw he ▸ hi)
  exact lt_of_le_of_ne (Nat.le_of_add_le_add_right hle) hne

theorem TopRow.retains {w : α → ℕ} (h : TopRow w m A X)
    (hw : ∀ i ∈ B, ∀ j : α, j ∉ B → w j < w i) (hc : (B ∩ A).card ≤ m) :
    B ∩ A = B ∩ X := by
  refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl h.1)
  intro i hi
  obtain ⟨hib,hia⟩ := mem_inter.mp hi
  refine mem_inter.mpr ⟨hib,?_⟩
  by_contra hn
  have hsub : X ⊆ B := by
    intro j hj
    by_contra hn'
    exact (h.2.2 j hj i hia hn).not_ge (hw i hib j hn').le
  have he := eq_of_subset_of_card_le (subset_inter hsub h.1) (hc.trans h.2.1.ge)
  exact hn (he.symm ▸ hi)

theorem top_independent [Fintype α] {w : α → ℕ} (hv : F.vcDim ≤ d) (hdm : d ≤ m)
    (hm : 0 < m) (hg : G ⊆ F) (f : Finset α → Finset α)
    (hf : ∀ A ∈ G, TopRow w m A (f A)) :
    Function.Injective (incidence d (G.image f)) := by
  classical
  let score := fun T : Finset α => if ht : T.Nonempty then T.inf' ht w else 0
  have hpos (A : Finset α) (ha : A ∈ G) : (f A).Nonempty :=
    card_pos.mp (by rw [(hf A ha).2.1]; exact hm)
  refine ordered_independent hdm ?_ hv score ?_
  · intro R hr
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hr
    exact (hf A ha).2.1
  intro X hx Y hy he
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hy
  simp only [score,dif_pos (hpos A ha),dif_pos (hpos C hc)] at he
  refine ⟨C,hg hc,Subset.antisymm ?_ (inter_subset_inter Subset.rfl (hf C hc).1)⟩
  intro i hi
  obtain ⟨hiA,hiC⟩ := mem_inter.mp hi
  refine mem_inter.mpr ⟨hiA,?_⟩
  by_contra hn
  have hle := he.trans (inf'_le w hiA)
  have hlt : w i < (f C).inf' (hpos C hc) w :=
    show w i + 1 ≤ _ from le_inf' _ w (fun j hj => (hf C hc).2.2 j hj i hiC hn)
  exact hlt.not_ge hle

def ThinAt (m : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card < m

theorem ThinAt.unique (h : ThinAt m F) (ha : A ∈ F) (hb : B ∈ F)
    (hxc : X.card = m) (hxa : X ⊆ A) (hxb : X ⊆ B) : A = B := by
  by_contra hn
  have := card_le_card (subset_inter hxa hxb)
  have := h _ ha _ hb hn
  omega

variable [Fintype α]

theorem priority_weight (B : Finset α) :
    ∃ w : α → ℕ, Function.Injective w ∧ ∀ i ∈ B, ∀ j : α, j ∉ B → w j < w i := by
  let e := Fintype.equivFin α
  let w := fun i => (e i).val + if i ∈ B then Fintype.card α else 0
  have hlt (i : α) (hi : i ∈ B) (j : α) (hj : j ∉ B) : w j < w i := by
    simp only [w, if_pos hi, if_neg hj]
    have := (e j).isLt
    omega
  refine ⟨w,?_,hlt⟩
  intro i j he
  apply e.injective
  apply Fin.ext
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · simpa [w,hi,hj] using he
  · exact ((hlt i hi j hj).ne he.symm).elim
  · exact ((hlt j hj i hi).ne he).elim
  · simpa [w,hi,hj] using he

theorem ThinAt.background (h : ThinAt m F) (hv : F.vcDim ≤ d) (hdm : d ≤ m)
    (hm : 0 < m) (hl : ∀ A ∈ F, m ≤ A.card) (hb : B ∈ F) :
    ∃ H : Finset (Finset α), H.card + 1 = F.card ∧ (∀ R ∈ H, R.card = m) ∧
      (∀ R ∈ H, ∃ A ∈ F, A ≠ B ∧ R ⊆ A ∧ B ∩ A = B ∩ R) ∧
      Function.Injective (incidence d H) := by
  classical
  obtain ⟨w,hw,hb'⟩ := priority_weight B
  choose! f hf using show ∀ A ∈ F, ∃ X, TopRow w m A X from
    fun A ha => top_exists hw (hl A ha)
  have hinj : Set.InjOn f (F.erase B) := by
    intro A ha C hc he
    obtain ⟨_,ha'⟩ := mem_erase.mp ha
    obtain ⟨_,hc'⟩ := mem_erase.mp hc
    exact h.unique ha' hc' (hf _ ha').2.1 (hf _ ha').1 (he.symm ▸ (hf _ hc').1)
  refine ⟨(F.erase B).image f,by rw [card_image_of_injOn hinj,card_erase_add_one hb],?_,?_,
    top_independent hv hdm hm (erase_subset _ _) f (fun A ha => hf _ (mem_erase.mp ha).2)⟩
  · intro R hr
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hr
    exact (hf A (mem_erase.mp ha).2).2.1
  · intro R hr
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨hn,hA⟩ := mem_erase.mp ha
    exact ⟨A,hA,hn,(hf _ hA).1,(hf _ hA).retains hb' (h B hb A hA hn.symm).le⟩

end VCShadow
#print axioms VCShadow.top_independent
#print axioms VCShadow.ThinAt.background
