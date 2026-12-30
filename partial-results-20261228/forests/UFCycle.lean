import UFCounts

/-!
A cycle quadratic form on the uncontracted graph. The coefficients may use
either orientation of a cycle. The diagonal identity only uses their squares.
No sign of the full form is assumed, and none is asserted here.
-/

namespace ForestStep.Cycle
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
noncomputable section
variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) (e f : Sym2 V)

def chains (S : Set (Sym2 V)) :=
  {U : Set (Sym2 V) | U ⊆ G.edgeSet ∧ S ⊆ U ∧ ¬ (fromEdgeSet U).IsAcyclic}

def cuts (U : Set (Sym2 V)) (g : Sym2 V) : Prop :=
  g ∈ U ∧ ¬ (fromEdgeSet U).IsAcyclic ∧ (fromEdgeSet (U \ {g})).IsAcyclic

def signed (ω : Set (Sym2 V) → Sym2 V → ℤ) : Prop := by
  classical
  exact ∀ U g, (ω U g)^2 = if cuts U g then 1 else 0

def basis (g : Sym2 V) : ℤ := by
  classical
  exact if g = e then 1 else 0

def energy (S : Set (Sym2 V)) (ω : Set (Sym2 V) → Sym2 V → ℤ) (y : Sym2 V → ℤ) : ℤ := by
  classical
  exact ∑ U ∈ (chains G S).toFinset, (∑ g : Sym2 V, ω U g * y g)^2

def response (ω : Set (Sym2 V) → Sym2 V → ℤ) (y : Sym2 V → ℤ) : ℤ :=
  (numForests G ∅ : ℤ) * energy G {f} ω y -
  (numForests G {f} : ℤ) * energy G ∅ ω y

omit [Fintype V] in
theorem count_cuts (he : e ∈ G.edgeSet) {S : Set (Sym2 V)} (hne : e ∉ S) :
    {U ∈ chains G S | cuts U e}.ncard = (blocked G e S).ncard := by
  symm
  refine Set.ncard_congr (fun T _ ↦ insert e T) ?_ ?_ ?_
  · intro T ht
    obtain ⟨ts, ac, st, missing, cycle⟩ := ht
    have back : insert e T \ {e} = T := by
      ext g
      by_cases h : g = e
      · subst g
        simp [missing]
      simp [h]
    refine ⟨⟨Set.insert_subset he ts, st.trans (Set.subset_insert _ _), cycle⟩,
      Set.mem_insert _ _,cycle,?_⟩
    rwa [back]
  · intro T R hT hR h
    ext g
    by_cases hg : g = e
    · subst g
      exact iff_of_false hT.2.2.2.1 hR.2.2.2.1
    have hi : g ∈ insert e T ↔ g ∈ insert e R := by rw [h]
    simpa [hg] using hi
  · rintro U ⟨⟨us, su, cy⟩, eu, _, ac⟩
    have back : insert e (U \ {e}) = U := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem eu]
    refine ⟨U \ {e},⟨Set.sdiff_subset.trans us, ac, ?_, fun h ↦ h.2 rfl, ?_⟩,back⟩
    · intro i hi
      refine ⟨su hi, ?_⟩
      rintro rfl
      exact hne hi
    rwa [back]

theorem basis_energy (he : e ∈ G.edgeSet) {S : Set (Sym2 V)} (hne : e ∉ S)
    {ω : Set (Sym2 V) → Sym2 V → ℤ} (hω : signed ω) :
    energy G S ω (basis e) = ((blocked G e S).ncard : ℤ) := by
  classical
  have term (U : Set (Sym2 V)) :
      (∑ g : Sym2 V, ω U g * basis e g)^2 = if cuts U e then 1 else 0 := by
    simpa [basis] using hω U e
  unfold energy
  simp_rw [term]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← count_cuts G e he hne]
  have eq : ((chains G S).toFinset.filter (fun U ↦ cuts U e)) =
      {U ∈ chains G S | cuts U e}.toFinset := by
    ext U
    simp
  rw [eq, Set.ncard_eq_toFinset_card']

theorem basis_response (he : e ∈ G.edgeSet) (hne : e ≠ f)
    {ω : Set (Sym2 V) → Sym2 V → ℤ} (hω : signed ω) :
    response G f ω (basis e) = 2 * slack G e f := by
  have a := partition G e he (S := ∅) (by simp)
  have b := partition G e he (S := {f}) (by simpa using hne)
  rw [show insert e (∅ : Set (Sym2 V)) = {e} by ext; simp] at a
  unfold response slack
  rw [basis_energy G e he (by simpa using hne) hω, basis_energy G e he (by simp) hω]
  rw [a,b]
  push_cast
  ring

theorem negative_basis (ad : admissible G e f) (h : slack G e f < 0)
    {ω : Set (Sym2 V) → Sym2 V → ℤ} (hω : signed ω) :
    response G f ω (basis e) < 0 := by
  rw [basis_response G e f ad.1 ad.2.2.1 hω]
  exact mul_neg_of_pos_of_neg (by norm_num) h

end
end ForestStep.Cycle
