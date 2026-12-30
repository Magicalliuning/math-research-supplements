import Representatives

/-!
# The actual-shadow inequality and equality for sparse larger ranks
Liuning Peng with AI assistance. See README for scope and provenance.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F G U : Finset (Finset α)}
    {A B C Y Z Q : Finset α} {d : ℕ}

theorem Tests.not_inside (t : Tests d F U) (h : t.good A Y) (hc : C ∈ U)
    (hs : Y ⊆ C) : A = C := by
  by_contra hn
  obtain ⟨i,hi⟩ := (h ⟨C,hc⟩ hn).1
  exact disjoint_left.mp (t.block ⟨C,hc⟩).2.1 (mem_inter.mp hi).1 (hs (mem_inter.mp hi).2)

theorem Tests.unique (t : Tests d F (exceptions d F B)) (hac : IsAC F)
    (ha : A ∈ F) (hc : C ∈ F)
    (hA : t.good A Y) (hC : t.good C Y) (hy : Y.card = d+1)
    (hya : Y ⊆ A) (hyc : Y ⊆ C) : A = C := by
  rcases le_or_gt A.card (d+1) with h | h
  · exact hac A ha C hc ((eq_of_subset_of_card_le hya (by omega)) ▸ hyc)
  rcases le_or_gt C.card (d+1) with h' | h'
  · exact hac C hc A ha ((eq_of_subset_of_card_le hyc (by omega)) ▸ hya) |>.symm
  by_cases hn : C = B
  · by_cases he : A = B
    · exact he.trans hn.symm
    · exact (t.not_inside hC (mem_filter.mpr ⟨ha,h,he⟩) hya).symm
  · exact t.not_inside hA (mem_filter.mpr ⟨hc,h',hn⟩) hyc

variable [Fintype α]

theorem Tests.extra (t : Tests d F (exceptions d F B)) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hb : B ∈ F)
    (f : Finset α → Finset α) (hf : ∀ A ∈ F, f A ⊆ A ∧ (f A).card = d+1 ∧ t.good A (f A))
    (hz : Z ⊆ B) (hzc : Z.card = d+1) (hzg : t.good B Z) (hne : f B ≠ Z)
    (hmatch : ∃ A ∈ F, f B ∩ A = f B ∩ Z ∧ Z ∩ A = Z ∩ f B) :
    F.card < (shadow d F).card := by
  let J := insert Z (F.image f)
  have hinj : Set.InjOn f F := by
    intro A ha C hc he
    obtain ⟨has,har,hag⟩ := hf A ha
    obtain ⟨hcs,_,hcg⟩ := hf C hc
    rw [← he] at hcs hcg
    exact t.unique hac ha hc hag hcg har has hcs
  have hznot : Z ∉ F.image f := by
    intro h
    obtain ⟨A,ha,he⟩ := mem_image.mp h
    obtain ⟨has,har,hag⟩ := hf A ha
    rw [he] at has hag
    have hab := t.unique hac ha hb hag hzg hzc has hz
    exact hne (hab ▸ he)
  have hj : J.card = F.card+1 := by
    unfold J; rw [card_insert_of_notMem hznot,card_image_of_injOn hinj]
  have hr (R : Finset α) (hR : R ∈ J) : R.card = d+1 := by
    rcases mem_insert.mp hR with rfl | hi
    · exact hzc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact (hf A ha).2.1
  have hle : shadow d J ⊆ shadow d F := by
    intro S hs
    obtain ⟨hsc,R,hR,hsr⟩ := mem_shadow.mp hs
    rcases mem_insert.mp hR with rfl | hi
    · exact mem_shadow.mpr ⟨hsc,B,hb,hsr.trans hz⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact mem_shadow.mpr ⟨hsc,A,ha,hsr.trans (hf A ha).1⟩
  have hpass (C : exceptions d F B) (R : Finset α) (hR : R ∈ J) :
      R = f C.val ∨ Pass d (t.E C) (t.P C) R := by
    rcases mem_insert.mp hR with rfl | hi
    · exact Or.inr (hzg C (mem_filter.mp C.property).2.2.symm)
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    by_cases he : A = C.val
    · exact Or.inl (congrArg f he)
    · exact Or.inr ((hf A ha).2.2 C he)
  have hind : Function.Injective (incidence d J) := by
    apply pair_injective hv hb (hf B hb).1 hz hmatch hr
    intro H hh h R hR
    rcases mem_insert.mp (show R ∈ insert Z (F.image f) from hh hR) with he | hi
    · exact Or.inr (Or.inr he)
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    by_cases he : A = B
    · exact Or.inr (Or.inl (congrArg f he))
    by_cases hlt : d+1 < A.card
    · let C : exceptions d F B := ⟨A,mem_filter.mpr ⟨ha,hlt,he⟩⟩
      exact (t.exclude C ha (hf A ha).1 (hpass C) h hh (fun R hr' => hr R (hh hr')) hR).elim
    · have heq := eq_of_subset_of_card_le (hf A ha).1
        ((le_of_not_gt hlt).trans (hf A ha).2.1.ge)
      exact Or.inl (heq.symm ▸ ha)
  have := (card_le_shadow_of_injective hind).trans (card_le_card hle)
  omega

theorem Tests.not_tight (t : Tests d F (exceptions d F B))
    (hu : (exceptions d F B).card ≤ d) (hd : 1 ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hb : B ∈ F) (hbig : d+1 < B.card) (ht : Tight d F) : False := by
  classical
  obtain ⟨W,hw,hc,hg⟩ := t.core hu hb (by omega)
  obtain ⟨A,ha,hA⟩ := t.another hd ht hl hac hb hw hc (hg W Subset.rfl hw)
  obtain ⟨Y,Z,hwy,hyb,hy,hwz,hzb,hz,hne,hyz⟩ := two_faces hw hc hbig
  have hchoice : ∀ C ∈ F, ∃ X : Finset α, X ⊆ C ∧ X.card = d+1 ∧ t.good C X ∧
      (C = B → X = Y) := by
    intro C hC
    by_cases hn : C = B
    · subst C
      exact ⟨Y,hyb,hy,hg Y hwy hyb,fun _ => rfl⟩
    obtain ⟨V,hvC,hvc,hvg⟩ := t.core hu hC (hl _ hC)
    obtain ⟨X,hvx,hxc,hx⟩ := exists_subsuperset_card_eq hvC (by omega) (hl _ hC)
    exact ⟨X,hxc,hx,hvg X hvx hxc,fun he => (hn he).elim⟩
  choose! f hf using hchoice
  have hfb := (hf B hb).2.2.2 rfl
  refine (t.extra hac hv hb f (fun C hC =>
    ⟨(hf C hC).1,(hf C hC).2.1,(hf C hC).2.2.1⟩)
    hzb hz (hg Z hwz hzb) (hfb.symm ▸ hne) ?_).ne ht.equal
  have aux (X : Finset α) (hx : W ⊆ X) (hxb : X ⊆ B) : X ∩ A = W := by
    have hwA : W ⊆ A := by rw [← hA]; exact inter_subset_right
    exact Subset.antisymm ((inter_subset_inter hxb Subset.rfl).trans (le_of_eq hA))
      (subset_inter hx hwA)
  rw [hfb]
  exact ⟨A,ha,(aux _ hwy hyb).trans hyz.symm,
    (aux _ hwz hzb).trans (by rw [inter_comm,hyz])⟩
end VCShadow
