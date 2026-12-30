import FloorWeightEightData
import FloorEqualGrid

/-! Classification of all finite families of positive floor sums whose total
coefficient is eight. The members of each family are distinct as functions.
The compulsory four lists are the counterexample of Solfanbtc (MO 487180). -/
open OMA.S_mo_487180 FloorSumResearch
namespace FloorWeightEight

noncomputable section
local instance : DecidableEq (ℝ → ℤ) := Classical.decEq _

def rowFn (i : Row) : ℝ → ℤ := floorSum (terms i)
def family (T : Finset Row) : Finset (ℝ → ℤ) := T.image rowFn

def WeightEight (f : ℝ → ℤ) : Prop :=
  ∃ ns : List ℕ, (∀ n ∈ ns, 0 < n) ∧ ns.sum = 8 ∧ f = floorSum ns

def Winner (S : Finset (ℝ → ℤ)) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f t < g t

private theorem grid_eval (i : Row) (k : ℕ) :
    rowFn i ((k : ℝ) / 840) = (val i k : ℤ) := floorSum_gridValue (terms i) k 840

theorem row_injective : Function.Injective rowFn := by
  intro i j h
  by_contra hn
  obtain ⟨k,hk⟩ := separate_some i j hn
  have e := congrFun h ((k : ℝ) / 840)
  rw [grid_eval,grid_eval] at e
  exact hk (by exact_mod_cast e)

private theorem row_exists {f : ℝ → ℤ} (h : WeightEight f) : ∃ i, rowFn i = f := by
  obtain ⟨ns,hp,hs,rfl⟩ := h
  have mem := FloorWeightSeven.composition_mem ns hp
  rw [hs] at mem
  obtain ⟨i,perm⟩ := coverage ns mem
  refine ⟨i,?_⟩
  funext x
  exact ((List.Perm.flatMap_right (fun n : ℕ => [(n : ℝ)]) perm).map
    (fun n : ℝ => ⌊n*x⌋)).sum_eq.symm

theorem family_subset {A B : Finset Row} : family A ⊆ family B ↔ A ⊆ B := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem rowFn hi))
    exact row_injective e ▸ hj
  · exact Finset.image_subset_image

private theorem represent_family (S : Finset (ℝ → ℤ)) (hn : S.Nonempty)
    (h : ∀ f ∈ S, WeightEight f) : ∃ T : Finset Row, T.Nonempty ∧ family T = S := by
  classical
  let T := Finset.univ.filter (fun i => rowFn i ∈ S)
  have he : family T = S := by
    ext f
    constructor
    · rintro hf
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      exact (Finset.mem_filter.mp hi).2
    · intro hf
      obtain ⟨i,rfl⟩ := row_exists (h _ hf)
      exact Finset.mem_image_of_mem rowFn (by simpa [T] using hf)
  obtain ⟨f,hf⟩ := hn
  obtain ⟨i,rfl⟩ := row_exists (h _ hf)
  exact ⟨T, ⟨i,by simpa [T] using hf⟩, he⟩

private theorem peel (T : Finset Row) (hn : T.Nonempty) (c : Fin 5)
    (live : ∀ j ∈ T, c = 0 ∨ rank c j < 22)
    (trigger : ∃ j ∈ T, rank c j < 22) : Winner (family T) := by
  obtain ⟨i,hi,small⟩ := Finset.exists_min_image T (rank c) hn
  obtain ⟨b,hb,hbr⟩ := trigger
  have hr := lt_of_le_of_lt (small b hb) hbr
  have hp : (0 : ℝ) < (probe c i : ℕ) := by exact_mod_cast positive_probes c i
  refine ⟨(probe c i : ℝ)/840, by positivity, rowFn i, Finset.mem_image_of_mem _ hi,?_⟩
  intro g hg hne
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
  have ne : i ≠ j := fun e => hne (congrArg rowFn e.symm)
  rw [grid_eval,grid_eval]
  exact_mod_cast peel_certificate c i j hr (live j hj) ne (small j hj)

private theorem protected_family {T : Finset Row} (hc : core ⊆ T) (ha : T ⊆ allowed) :
    ¬ Winner (family T) := by
  rintro ⟨x,_,f,hf,hmin⟩
  have rep (g : ℝ → ℤ) (hg : g ∈ family T) :
      ∃ ns : List ℕ, (∀ n ∈ ns, n ∣ 840) ∧ ns.sum = 8 ∧ g = floorSum ns := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨terms i, fun n h => ((term_data i).2 n h).2, (term_data i).1, rfl⟩
  obtain ⟨k,_,bound,_,strict⟩ := equal_slope_grid_minimum (family T) 840 8 (by decide) rep x f hf hmin
  norm_num only [Nat.cast_ofNat] at strict
  let z : Fin 841 := ⟨k, by omega⟩
  obtain ⟨hl,hr,ne,vl,vr⟩ := core_pairs z
  have lm : rowFn (left z) ∈ family T := Finset.mem_image_of_mem _ (hc hl)
  have rm : rowFn (right z) ∈ family T := Finset.mem_image_of_mem _ (hc hr)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  by_cases eq : i = left z
  · subst i
    have lt := strict _ rm (fun e => ne (row_injective e).symm)
    rw [grid_eval,grid_eval] at lt
    have hn : val (left z) k < val (right z) k := by exact_mod_cast lt
    exact (ne_of_lt hn) (vl.trans vr.symm)
  · have lt := strict _ lm (fun e => eq (row_injective e).symm)
    rw [grid_eval,grid_eval] at lt
    have hn : val i k < val (left z) k := by exact_mod_cast lt
    exact (not_lt_of_ge ((vl.le).trans (above_level (ha hi) z))) hn

theorem indexed_classification {T : Finset Row} (hn : T.Nonempty) :
    ¬ Winner (family T) ↔ core ⊆ T ∧ T ⊆ allowed := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
      by_contra missing
      have all_rank (j : Row) (hj : j ∈ T) : rank m.succ j < 22 :=
        missing_ranks m j (fun e => missing (e ▸ hj))
      obtain ⟨j,hj⟩ := hn
      exact h (peel T ⟨j,hj⟩ m.succ (fun t ht => Or.inr (all_rank t ht))
        ⟨j,hj,all_rank j hj⟩)
    · intro i hi
      by_contra bad
      exact h (peel T hn 0 (fun _ _ => Or.inl rfl) ⟨i,hi,forbidden_ranks i bad⟩)
  · exact fun h => protected_family h.1 h.2

/-- A nonempty weight-eight family lacks a unique positive minimizer precisely
when it contains the four compulsory functions and no forbidden function. -/
theorem classification (S : Finset (ℝ → ℤ)) (hn : S.Nonempty) (h : ∀ f ∈ S, WeightEight f) :
    ¬ Winner S ↔ family core ⊆ S ∧ S ⊆ family allowed := by
  obtain ⟨T,ht,rfl⟩ := represent_family S hn h
  rw [indexed_classification ht, family_subset, family_subset]

def counterexamples : Finset (Finset (ℝ → ℤ)) := (Finset.Icc core allowed).image family

theorem mem_counterexamples (S : Finset (ℝ → ℤ)) : S ∈ counterexamples ↔
    S.Nonempty ∧ (∀ f ∈ S, WeightEight f) ∧ ¬ Winner S := by
  constructor
  · intro hs
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hc,ha⟩ := Finset.mem_Icc.mp ht
    have h0 : required 0 ∈ core := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨⟨_, Finset.mem_image_of_mem rowFn (hc h0)⟩,?_,protected_family hc ha⟩
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨terms i, fun n hn => ((term_data i).2 n hn).1, (term_data i).1, rfl⟩
  · rintro ⟨hn,h,bad⟩
    obtain ⟨T,ht,rfl⟩ := represent_family S hn h
    exact Finset.mem_image_of_mem family (Finset.mem_Icc.mpr ((indexed_classification ht).mp bad))

theorem count_counterexamples : counterexamples.card = 8192 := by
  have injective : Function.Injective family := fun A B eq =>
    Finset.Subset.antisymm (family_subset.mp eq.le) (family_subset.mp eq.ge)
  rw [counterexamples, Finset.card_image_of_injective _ injective, interval_count]

theorem unique_four (S : Finset (ℝ → ℤ)) (size : S.card = 4)
    (h : ∀ f ∈ S, WeightEight f) (bad : ¬ Winner S) : S = family core := by
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  have subset := ((classification S hn h).mp bad).1
  apply (Finset.eq_of_subset_of_card_le subset ?_).symm
  rw [family, Finset.card_image_of_injective _ row_injective, size]
  decide +kernel

#print axioms classification
#print axioms count_counterexamples
#print axioms unique_four
end
end FloorWeightEight
