import RootRec
namespace ForestRoots
open SimpleGraph

lemma countParts {I X : Type} [Fintype X] (L : Finset I) (A : Set X)
    (D : I → Set X) (f : I → X → X)
    (into : ∀ i ∈ L, ∀ x ∈ D i, f i x ∈ A)
    (eq : ∀ i ∈ L, ∀ x ∈ D i, ∀ j ∈ L, ∀ y ∈ D j,
      f i x = f j y → i = j ∧ x = y)
    (onto : ∀ z ∈ A, ∃ i ∈ L, ∃ x ∈ D i, f i x = z) :
    (A.ncard : ℤ) = ∑ i ∈ L, ((D i).ncard : ℤ) := by
  classical
  let Y := Σ i : ↥L, ↥(D i)
  let g : Y → ↥A := fun p => ⟨f p.1 p.2,into _ p.1.prop _ p.2.prop⟩
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i,hi⟩,⟨x,hx⟩⟩ ⟨⟨j,hj⟩,⟨y,hy⟩⟩ h
      obtain ⟨rfl,rfl⟩ := eq i hi x hx j hj y hy (congrArg Subtype.val h)
      rfl
    · rintro ⟨z,hz⟩
      obtain ⟨i,hi,x,hx,rfl⟩ := onto z hz
      exact ⟨⟨⟨i,hi⟩,⟨x,hx⟩⟩,rfl⟩
  have c : Nat.card ↥A = Nat.card Y := (Nat.card_congr (Equiv.ofBijective g bij)).symm
  unfold Y at c
  rw [Nat.card_sigma, Nat.card_coe_set_eq] at c
  rw [c, Nat.cast_sum, ← Finset.sum_coe_sort L (fun i => ((D i).ncard : ℤ))]
  simp only [Nat.card_coe_set_eq]

abbrev Edges (V : Type) := Set (Sym2 V)
variable {V : Type} [Fintype V] [DecidableEq V]

def sep (F : Edges V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fromEdgeSet F).Reachable x y → x = y

def avoids (F : Edges V) (S : Finset V) (i : V) : Prop :=
  ∀ x ∈ S, ¬ (fromEdgeSet F).Reachable i x

variable (P B : Edges V)

def pool (S : Finset V) :=
  {F : Edges V | P ⊆ F ∧ F ⊆ P ∪ B ∧ (fromEdgeSet F).IsAcyclic ∧ sep F S}

def free (S : Finset V) (i : V) :=
  {F ∈ pool P B S | avoids F S i}

def tied (S : Finset V) (y i : V) :=
  {F ∈ pool P B S | (fromEdgeSet F).Reachable i y}

noncomputable def ports (i : V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e =>
    s(e.1,e.2) ∈ B ∧ (fromEdgeSet P).Reachable i e.1 ∧ ¬ (fromEdgeSet P).Reachable i e.2

omit [Fintype V] [DecidableEq V] in
lemma sep.mono {F H : Edges V} {S T : Finset V}
    (h : sep F S) (hF : H ⊆ F) (ht : T ⊆ S) : sep H T :=
  fun _ hx _ hy m => h _ (ht hx) _ (ht hy) (m.mono (fromEdgeSet_mono hF))

omit [Fintype V] in
lemma poolInsert (S : Finset V) (i : V) (hi : i ∉ S) :
    pool P B (insert i S) = free P B S i := by
  ext F
  constructor
  · rintro ⟨h,k,a,t⟩
    refine ⟨⟨h,k,a,t.mono (Set.Subset.rfl) (Finset.subset_insert _ _)⟩,?_⟩
    intro x hx r
    have e := t i (by simp) x (Finset.mem_insert_of_mem hx) r
    exact hi (e.symm ▸ hx)
  · rintro ⟨⟨h,k,a,t⟩,av⟩
    refine ⟨h,k,a,?_⟩
    intro x hx y hy r
    rcases Finset.mem_insert.mp hx with rfl|hx1 <;> rcases Finset.mem_insert.mp hy with rfl|hy1
    · rfl
    · exact (av _ hy1 r).elim
    · exact (av _ hx1 r.symm).elim
    · exact t _ hx1 _ hy1 r

omit [DecidableEq V] in
lemma cardParts (S : Finset V) (i : V) :
    ((pool P B S).ncard : ℤ) = (free P B S i).ncard +
      ∑ y ∈ S, ((tied P B S y i).ncard : ℤ) := by
  let T := {F ∈ pool P B S | ¬ avoids F S i}
  have d : Disjoint (free P B S i) T := Set.disjoint_left.mpr fun _ h k => k.2 h.2
  have u : pool P B S = free P B S i ∪ T := by
    ext F
    simp only [T,free,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have ch : (T.ncard : ℤ) = ∑ y ∈ S, ((tied P B S y i).ncard : ℤ) := by
    apply countParts S T (fun y => tied P B S y i) (fun _ F => F)
    · exact fun y hy _ h => ⟨h.1,fun av => av y hy h.2⟩
    · intro x hx F h y hy H k e
      subst H
      exact ⟨h.1.2.2.2 _ hx _ hy (h.2.symm.trans k.2),rfl⟩
    · rintro F ⟨h,av⟩
      unfold avoids at av
      push Not at av
      obtain ⟨y,hy,r⟩ := av
      exact ⟨y,hy,F,⟨h,r⟩,rfl⟩
  rw [u,Set.ncard_union_eq d,Nat.cast_add,ch]

omit [DecidableEq V] in
lemma pinAvoid (S : Finset V) (i : V) (h : 0 < ((free P B S i).ncard : ℤ)) :
    avoids P S i := by
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite (free P B S i))).mp (by exact_mod_cast h)
  exact fun x hx r => hF.2 x hx (r.mono (fromEdgeSet_mono hF.1.1))

lemma forcedPin (S : Finset V) (j y i : V) (hy : y ∈ S)
    (h : ((free P B (insert j S) i).ncard : ℤ) = 0) :
    ((tied P B (insert j S) y i).ncard : ℤ) = 0 ∨
      ((tied P B S y i).ncard : ℤ) = (pool P B S).ncard := by
  by_cases empty : tied P B (insert j S) y i = ∅
  · left; simp [empty]
  obtain ⟨F,hF⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp (Int.ofNat_eq_zero.mp h)
  have na : ¬ avoids P (insert j S) i := by
    intro a
    have mem : P ∈ free P B (insert j S) i :=
      ⟨⟨Set.Subset.rfl,Set.subset_union_left,hF.1.2.2.1.anti (fromEdgeSet_mono hF.1.1),
        hF.1.2.2.2.mono hF.1.1 (Finset.Subset.refl _)⟩,a⟩
    rw [h0] at mem
    exact mem
  unfold avoids at na
  push Not at na
  obtain ⟨x,hx,r⟩ := na
  have eq := hF.1.2.2.2 x hx y (Finset.mem_insert_of_mem hy)
    ((r.mono (fromEdgeSet_mono hF.1.1)).symm.trans hF.2)
  subst x
  have equal : tied P B S y i = pool P B S := by
    ext H
    exact ⟨fun h => h.1,fun h => ⟨h,r.mono (fromEdgeSet_mono h.1)⟩⟩
  right
  rw [equal]

end ForestRoots
