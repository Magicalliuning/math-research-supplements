import PeelTerminal

/-!
# Projection while retaining the successive deletion coordinates

A test on a shattered set after projection was already shattered before
projection. No test on an unshattered set is needed.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α γ K : Type*} [DecidableEq α] [Field K]
    {F G : Finset (Finset α)} {Q R : Finset α}
    {r : Finset α → γ} {c : γ → Finset α → K} {v : F → G → K}

theorem Peel.project (h : Peel F Q r) (hr : ∀ i : α, i ∉ Q → i ∈ R)
    (f : Finset α → Finset α) (hf : ∀ X ∈ traces R F, f X ∈ F ∧ R ∩ f X = X) :
    Peel (traces R F) Q (r ∘ f) := by
  intro H hh
  have hs : H.image f ⊆ F := by
    intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact (hf X (hh hx)).1
  rcases h _ hs with hsolid | ⟨x,hx,hxq,t,ht⟩
  · exact Or.inl fun A ha B hb => hsolid _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  obtain ⟨U,hu,hxu⟩ := mem_used.mp hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  refine Or.inr ⟨x,in_used ha ((hf A (hh ha)).2.subset
    (mem_inter.mpr ⟨hr _ hxq,hxu⟩)),hxq,t,?_⟩
  intro X hx hxx
  exact ht _ (mem_image_of_mem f hx) (mem_inter.mp ((hf X (hh hx)).2.symm.subset hxx)).2

theorem shat_before {S : Finset α} (h : (traces R F).Shatters S) :
    S ⊆ R ∧ F.Shatters S := by
  obtain ⟨U,hu,hsu⟩ := h.exists_superset
  obtain ⟨A,_,rfl⟩ := mem_image.mp hu
  have hs := hsu.trans inter_subset_left
  refine ⟨hs,?_⟩
  intro T ht
  obtain ⟨V,hV,he⟩ := h ht
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
  rw [← inter_assoc,inter_eq_left.mpr hs] at he
  exact ⟨B,hB,he⟩

variable [Fintype α]

theorem Peel.independent (h : Peel F Q r) (hn : TestNZ F r c)
    (hv : ∀ A : F, ∀ S : Finset α, F.Shatters S →
      moment (v A) S = if S ⊆ A.val then c (r A.val) S else 0) :
    LinearIndependent K v := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro μ he
  have hz : μ = 0 := by
    apply h.injective hn
    intro S hs
    have heval := congrArg (evalMoment K G S) he
    rw [map_sum,map_zero] at heval
    refine Eq.trans ?_ heval
    unfold moment scaled
    refine sum_congr rfl ?_
    intro A _
    rw [map_smul,smul_eq_mul]
    change _ = μ A * moment (v A) S
    rw [hv A S hs]
    by_cases hsa : S ⊆ A.val <;> simp [hsa]
  exact fun A => congrFun hz A

theorem Peel.traces_le (h : Peel F Q r) (hn : TestNZ F r c)
    (hv : ∀ A : F, ∀ S : Finset α, F.Shatters S →
      moment (v A) S = if S ⊆ A.val then c (r A.val) S else 0)
    (hr : ∀ i : α, i ∉ Q → i ∈ R) :
    (traces R F).card ≤ (traces R G).card := by
  classical
  have hpre (X : Finset α) (hx : X ∈ traces R F) : ∃ A ∈ F, R ∩ A = X := mem_image.mp hx
  choose! f hf he using hpre
  have hh := h.project hr f (fun X hx => ⟨hf _ hx,he _ hx⟩)
  have hn' : TestNZ (traces R F) (r ∘ f) c :=
    fun _ ha S hs => hn _ (hf _ ha) S (shat_before hs).2
  let w (X : traces R F) := pushTrace R (v ⟨f X.val,hf _ X.property⟩)
  have hw (X : traces R F) (S : Finset α) (hs : (traces R F).Shatters S) :
      moment (w X) S = if S ⊆ X.val then c ((r ∘ f) X.val) S else 0 := by
    obtain ⟨hsr,hsF⟩ := shat_before hs
    have hsub : S ⊆ X.val ↔ S ⊆ f X.val := by
      have ht : S ⊆ R ∩ f X.val ↔ S ⊆ f X.val := subset_inter_iff.trans (and_iff_right hsr)
      rwa [he X.val X.property] at ht
    unfold w
    rw [pushTrace_moment,if_pos hsr,hv _ _ hsF]
    simp only [hsub,Function.comp_apply]
  have hc := (hh.independent (v := w) hn' hw).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hc

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Peel.independent
#print axioms VCShadow.FieldProof.Peel.traces_le
