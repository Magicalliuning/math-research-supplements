import Closure
/-!
Actual coordinates of the simultaneous matching, after adjoining a
postfixed set of virtual labels. Liuning Peng with OpenAI Codex.
-/
namespace PrescribedSums.Problem
open Finset
variable (p : Problem) (V : Indices)

abbrev I := Fin (p.data V).a ⊕ Fin (p.data V).b

noncomputable def x (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val)
    (fun j => slot (p.resp V).S j.val + (p.data V).v j) i

noncomputable def y (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val + (p.data V).u j)
    (fun j => slot (p.resp V).S j.val) i

lemma incX (j : Fin (p.data V).b) : p.x V (.inr j) ∈ (p.resp V).T := by
  rw [(p.resp V).down]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma incY (j : Fin (p.data V).a) : p.y V (.inl j) ∈ (p.resp V).S := by
  rw [(p.resp V).up]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma injX : Function.Injective (p.x V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Fin.ext ((slot_strict _).injective e))
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incX V j)).elim
  · exact ((slot_spec _ _).2.1 (e ▸ p.incX V i)).elim
  · exact congrArg Sum.inr ((start_strict (p.data V).hv _).injective e)

lemma injY : Function.Injective (p.y V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((start_strict (p.data V).hu _).injective e)
  · exact ((slot_spec _ _).2.1 (e ▸ p.incY V i)).elim
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incY V j)).elim
  · exact congrArg Sum.inr (Fin.ext ((slot_strict _).injective e))

lemma reverse_bound (g : p.Good V) (i : Fin (p.data V).b) :
    p.y V (.inr i) + (p.output V).card < p.k + V.card := by
  have grow := g.grows.size
  have h := parts (p.resp V).S p.k
  rw [(p.resp V).sc,← p.response_card] at h
  have sz := p.size V
  have real : slot (p.resp V).S i.val < p.k :=
    (earlier _ _ _).mpr (by omega)
  have le : before (p.resp V).S (slot (p.resp V).S i.val) ≤ before (p.resp V).S p.k :=
    card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans real⟩)
  have eq := slots (p.resp V).S (slot (p.resp V).S i.val)
  rw [(slot_spec _ _).1] at eq
  change slot (p.resp V).S i.val + _ < _
  omega

lemma boundX (g : p.Good V) (i : p.I V) :
    p.x V i < p.D ∧ ((V.card < (p.output V).card) → p.x V i + 1 < p.D) := by
  have sp := g.space
  rcases i with i|i
  · change slot (p.resp V).T i.val < _ ∧ (_ → slot (p.resp V).T i.val + 1 < _)
    have h := slot_le (p.resp V).T i.val
    rw [(p.resp V).tc] at h
    have := p.size V
    omega
  · change p.y V (.inr i) + (p.data V).v i < p.D ∧
      (_ → p.y V (.inr i) + (p.data V).v i + 1 < p.D)
    have := p.reverse_bound V g i
    have := g.grows.size
    have := lower (p.lower_input V g.high) i
    omega

noncomputable def lowPos := univ.image (p.x V)
noncomputable def highPos := univ.image (p.y V)
noncomputable def real := (p.highPos V).filter (· < p.k)

lemma high_cut (g : p.Good V) :
    (p.highPos V).filter (p.k ≤ ·) = p.output V := by
  ext i
  simp only [highPos,mem_filter,mem_image,mem_univ,true_and,output]
  constructor
  · rintro ⟨⟨j,rfl⟩,hk⟩
    rcases j with j|j
    · exact ⟨p.incY V j,hk⟩
    · have := p.reverse_bound V g j
      have := g.grows.size
      omega
  · rintro ⟨hi,hk⟩
    rw [(p.resp V).up] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨⟨.inl j,rfl⟩,hk⟩

lemma low_size : (p.lowPos V).card = p.k + V.card := by
  simp only [lowPos,card_image_of_injective _ (p.injX V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]

lemma real_size (g : p.Good V) :
    (p.real V).card + (p.output V).card = p.k + V.card := by
  have e := parts (p.highPos V) p.k
  rw [after,p.high_cut V g] at e
  change _ = _ at e
  have edge : (p.highPos V).card = p.k+V.card := by
    simp only [highPos,card_image_of_injective _ (p.injY V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]
  exact e.trans edge

lemma real_sub : p.real V ⊆ range p.k :=
  fun _ h => mem_range.mpr (mem_filter.mp h).2

lemma cover_high (g : p.Good V) {M : Type} [AddCommMonoid M] (F : ℕ → M) :
    (∑ i, F (p.y V i)) =
      (∑ i ∈ p.real V, F i) + ∑ i ∈ p.output V, F i := by
  rw [← sum_image (f:=F) (g:=p.y V) (p.injY V).injOn]
  have eq := sum_filter_add_sum_filter_not (p.highPos V) (· < p.k) F
  simp only [not_lt,p.high_cut V g] at eq
  exact eq.symm

lemma wants (g : p.Good V) :
    (∑ i, ({p.D-p.x V i + (p.D+1+p.y V i)} : Bag)) = p.A + labels p.D V := by
  rw [← p.realize V,demands,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inl i)).1
    change ({p.D-slot (p.resp V).T i.val + (p.D+1+
      (slot (p.resp V).T i.val + (p.data V).u i))} : Bag) = _
    change slot (p.resp V).T i.val < p.D at this
    congr 1
    dsimp only
    omega
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inr i)).1
    change slot (p.resp V).S i.val + (p.data V).v i < p.D at this
    change ({p.D-(slot (p.resp V).S i.val + (p.data V).v i) +
      (p.D+1+slot (p.resp V).S i.val)} : Bag) = _
    congr 1
    dsimp only
    omega
end PrescribedSums.Problem
