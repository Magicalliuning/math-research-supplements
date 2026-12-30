import TracedRank

/-!
# Paying for every distinct ordered truncation from a common target

All d-faces of each lift are tested after projection. We need
independence for the low tests only on the truncated rows.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F H G : Finset (Finset α)}
    {Q : Finset α} {d m : ℕ} {w : α → ℕ}

def Fits (d m : ℕ) (Q X : Finset α) (G : Finset (Finset α)) : Prop :=
  ∃ L : Finset α, L.card = m ∧ Q ∩ L = X ∧ ∀ T ⊆ L, T.card = d → Q ∩ T ∈ G

theorem clip_transfer (hdm : d ≤ m) (hv : F.vcDim ≤ d) (hm : 0 < m)
    (h : ∀ X ∈ H, ∃ A ∈ F, Clip w m A X)
    (hf : ∀ X ∈ H, Fits d m Q X G) :
    H.card ≤ G.card := by
  classical
  let L := univ.filter fun A : Finset α => A.card = m ∧ ∀ T ⊆ A, T.card = d → Q ∩ T ∈ G
  have hl : ∀ A ∈ L, A.card = m := fun _ ha => (mem_filter.mp ha).2.1
  have hs : H ⊆ traces Q L := by
    intro X hx
    obtain ⟨A,ha,he,hg⟩ := hf X hx
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,ha,hg⟩,he⟩
  have ht : traces Q (shadow d L) ⊆ G := by
    intro Y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    obtain ⟨hc,A,hA,hta⟩ := mem_shadow.mp hT
    exact (mem_filter.mp hA).2.2 T hta hc
  have htr := ((uniform_coherent hdm hl).transfer.restrict Q).enlarge ht
  have hh (A : H) := htr.rows A.val (hs A.property)
  choose v hv' using hh
  have hlin : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro μ he
    have hz : μ = 0 := by
      apply clip_zero hv hm h
      intro S hs
      have heval := congrArg (evalMoment ℚ G S) he
      rw [map_sum,map_zero] at heval
      have heq : moment μ S * rankCoeff d m S = 0 := by
        rw [← heval]
        unfold moment
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro A _
        rw [map_smul,smul_eq_mul]
        change _ = μ A * moment (v A) S
        rw [hv' A S hs]
        split <;> simp [rankCoeff]
      exact (mul_eq_zero.mp heq).resolve_right (htr.nz S hs)
    exact fun A => congrFun hz A
  have hc := hlin.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hc

omit [Fintype α] [DecidableEq α] in
theorem clip_choose (hw : Function.Injective w) (m : ℕ) (F : Finset (Finset α)) :
    ∃ f : Finset α → Finset α, ∀ A ∈ F, Clip w m A (f A) := by
  classical
  have hh (A : Finset α) : ∃ X, Clip w m A X := by
    rcases lt_or_ge A.card m with ht | ht
    · exact ⟨A,Or.inl ⟨ht,rfl⟩⟩
    obtain ⟨X,hX⟩ := top_exists hw ht
    exact ⟨X,Or.inr hX⟩
  choose f hf using hh
  exact ⟨f,fun A _ => hf A⟩

theorem clip_count (hdm : d ≤ m) (hv : F.vcDim ≤ d) (hm : 0 < m)
    {f : Finset α → Finset α} (h : ∀ A ∈ F, Clip w m A (f A))
    (hf : ∀ A ∈ F, Fits d m Q (f A) G) :
    (F.image f).card ≤ G.card := by
  apply clip_transfer (H := F.image f) (Q := Q) (w := w) hdm hv hm
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact ⟨A,ha,h A ha⟩
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  exact hf A ha

theorem clip_collision (hdm : d ≤ m) (hv : F.vcDim ≤ d) (hm : 0 < m)
    (hfit : ∀ A ∈ F, ∀ X ⊆ A, X.card = min m A.card → Fits d m Q X G)
    (hbad : G.card < F.card) (hw : Function.Injective w) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ X, A ≠ B ∧ m < A.card ∧ TopRow w m A X ∧ TopRow w m B X := by
  obtain ⟨f,hf⟩ := clip_choose hw m F
  have hsize (A : Finset α) (ha : A ∈ F) : (f A).card = min m A.card := by
    have hh := hf A ha
    rcases le_total A.card m with hs | hs
    · rw [hh.full hs,min_eq_right hs]
    rw [(hh.large hs).2.1,min_eq_left hs]
  have hlt := (clip_count hdm hv hm hf (fun A ha =>
    hfit A ha _ (hf A ha).sub (hsize A ha))).trans_lt hbad
  have hno : ¬ Set.InjOn f F := fun hh => hlt.ne (card_image_of_injOn hh)
  unfold Set.InjOn at hno
  push Not at hno
  obtain ⟨A,ha,B,hb,he,hne⟩ := hno
  have hc := hsize A ha
  have hc' := hsize B hb
  rw [he] at hc
  have hlarge : m ≤ A.card ∧ m ≤ B.card := by
    by_contra! hn
    have h1 : A.card ≤ m := by omega
    have h2 : B.card ≤ m := by omega
    exact hne (((hf A ha).full h1).symm.trans (he.trans ((hf B hb).full h2)))
  have htop := (hf A ha).large hlarge.1
  rw [he] at htop
  have htop' := (hf B hb).large hlarge.2
  rcases lt_or_ge m A.card with ht | ht
  · exact ⟨A,ha,B,hb,_,hne,ht,htop,htop'⟩
  have ht' : m < B.card := by
    by_contra! hh
    exact hne (((hf A ha).full ht).symm.trans (he.trans ((hf B hb).full hh)))
  exact ⟨B,hb,A,ha,_,hne.symm,ht',htop',htop⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.clip_transfer
#print axioms VCShadow.FieldProof.clip_collision
