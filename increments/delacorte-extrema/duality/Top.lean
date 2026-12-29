import CertifiedGrid

/- Maximum-weight assignments with zero rows. Any choice of the top m
columns per active row preserves the optimum, including ties. -/
noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2

variable {P R : Type} [Fintype P] [Fintype R]

def Top (w : P → R → ℤ) (S : P → Finset R) : Prop :=
  ∀ i, (S i).card = Fintype.card P ∧
    ∀ j, j ∉ S i → ∀ k ∈ S i, w i j ≤ w i k

theorem exists_top (w : P → R → ℤ) (n : Fintype.card P ≤ Fintype.card R) :
    ∃ S, Top w S := by
  have pick (i : P) : ∃ s : Finset R, s.card = Fintype.card P ∧
      ∀ j, j ∉ s → ∀ k ∈ s, w i j ≤ w i k := by
    let a := powersetCard (Fintype.card P) (univ : Finset R)
    have ne : a.Nonempty := powersetCard_nonempty.mpr (by simpa using n)
    obtain ⟨s,hs,best⟩ := exists_max_image a (fun t => ∑ j ∈ t, w i j) ne
    have size := (mem_powersetCard.mp hs).2
    refine ⟨s,size,?_⟩
    intro j hj k hk
    have f : j ∉ s.erase k := fun h => hj (mem_of_mem_erase h)
    have hit : insert j (s.erase k) ∈ a :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem f,card_erase_add_one hk,size]⟩
    have q := best _ hit
    rw [sum_insert f] at q
    have z := sum_erase_add _ (w i) hk
    linarith
  choose S h using pick
  exact ⟨S,h⟩

omit [Fintype R] in
/-- Every injection can be replaced on the omitted edges without decreasing
    any payoff. All retained edges are kept, even if other edges tie. -/
theorem improve {w : P → R → ℤ} {S : P → Finset R} (top : Top w S)
    (f : P → R) (inj : Function.Injective f) :
    ∃ g : P → R, Function.Injective g ∧ ∀ i, g i ∈ S i ∧
      (f i ∈ S i → g i = f i) ∧ w i (f i) ≤ w i (g i) := by
  let t (i : P) : Finset R := if f i ∈ S i then {f i} else S i
  have hall (s : Finset P) : s.card ≤ (s.biUnion t).card := by
    by_cases h : ∀ i ∈ s, f i ∈ S i
    · have a : s.image f ⊆ s.biUnion t := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨i,hi,by simp [t,h i hi]⟩
      exact (card_image_of_injective s inj).symm.le.trans (card_le_card a)
    push Not at h
    obtain ⟨i,hi,u⟩ := h
    have sub : S i ⊆ s.biUnion t := by
      intro j hj
      exact mem_biUnion.mpr ⟨i,hi,by simpa only [t,if_neg u] using hj⟩
    exact (card_le_univ s).trans ((top i).1.symm.le.trans (card_le_card sub))
  obtain ⟨g,ig,allow⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨g,ig,?_⟩
  intro i
  have r := allow i
  by_cases h : f i ∈ S i
  · have eq : g i = f i := by simpa [t,h] using r
    rw [eq];exact ⟨h,fun _ => rfl,le_rfl⟩
  have ok : g i ∈ S i := by simpa [t,h] using r
  exact ⟨ok,fun bad => (h bad).elim,(top i).2 _ h _ ok⟩

variable (A : P → Prop) [DecidablePred A] (w : P → R → ℤ)

def FreeZeros := ∀ i, ¬A i → ∀ j, w i j = 0
def activeW (i : Subtype A) (j : R) := w i.val j

omit [Fintype R] in
theorem partial_sum (f : P → R) (z : FreeZeros A w) :
    ∑ i, w i (f i) = ∑ i : Subtype A, activeW A w i (f i.val) := by
  rw [← Equiv.sum_comp (Equiv.sumCompl A) (fun i => w i (f i)),Fintype.sum_sum_type]
  have e (i : {i // ¬A i}) : w i.val (f i.val) = 0 := z _ i.property _
  change (∑ i : Subtype A, w i.val (f i.val)) + (∑ i : {i // ¬ A i}, w i.val (f i.val)) = _
  simp only [e,sum_const_zero,add_zero,activeW]

theorem fill (e : P ≃ R) (g : Subtype A → R) (hg : Function.Injective g) :
    ∃ f : P ≃ R, ∀ i : Subtype A, f i.val = g i := by
  let a := Equiv.ofInjective g hg
  let b : {i // ¬A i} ≃ {j // j ∉ Set.range g} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl A,Fintype.card_subtype_compl (fun j => j ∈ Set.range g)]
    exact congrArg₂ Nat.sub (Fintype.card_congr e) (Fintype.card_congr a))
  let f := (Equiv.sumCompl A).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (fun j => j ∈ Set.range g)))
  refine ⟨f,?_⟩
  intro i
  rw [show i.val = Equiv.sumCompl A (.inl i) from rfl]
  unfold f;rw [Equiv.trans_apply,Equiv.symm_apply_apply];rfl

theorem trimmed (e : P ≃ R) (z : FreeZeros A w)
    {S : Subtype A → Finset R} (top : Top (activeW A w) S) (t : ℚ) :
    (∃ f : P ≃ R, t < (↑(∑ i, w i (f i)) : ℚ)) ↔
    ∃ g : Subtype A → R, Function.Injective g ∧ (∀ i, g i ∈ S i) ∧
      t < (↑(∑ i, activeW A w i (g i)) : ℚ) := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,ig,c⟩ := improve top (fun i => f i.val) (f.injective.comp Subtype.val_injective)
    refine ⟨g,ig,fun i => (c i).1,h.trans_le ?_⟩
    rw [partial_sum A w _ z]
    exact_mod_cast sum_le_sum (s:=univ) (fun i _ => (c i).2.2)
  rintro ⟨g,hg,_,hit⟩
  obtain ⟨f,matchg⟩ := fill A e g hg
  refine ⟨f,?_⟩
  rw [partial_sum A w _ z]
  simp only [matchg];exact hit

end DelacorteSparse
#print axioms DelacorteSparse.exists_top
#print axioms DelacorteSparse.improve
#print axioms DelacorteSparse.fill
#print axioms DelacorteSparse.trimmed
