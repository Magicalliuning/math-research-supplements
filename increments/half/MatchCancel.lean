import MatchingFrame

/-! A state cancels if two labels on one row are joined, or if one
short-row component is unattached. The latter cancellation swaps its
mate with the unused position. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {A : Labels k → Fin n} {B : Fin k → Fin n}

noncomputable def test (G : SimpleGraph (Fin n)) (A : Labels k → Fin n)
    (B : Fin k → Fin n) (π : Order k) : ℤ := if (close G A B π).Connected then 1 else 0

noncomputable def total (G : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B : Fin k → Fin n) :=
  ∑ π : Order k, ε π * test G A B π

lemma compare {π σ : Order k}
    (h : ∀ i : Fin k, (close G A B σ).Reachable (A (π i.succ)) (B i)) :
    (close G A B π).Connected → (close G A B σ).Connected := by
  intro hc
  apply transfer_conn hc
  intro x y e
  rcases e with e|e
  · exact along e.reachable
  obtain ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link e
  · exact h i
  · exact (h i).symm

lemma left_drop (ha : ∀ i j, A i ≠ B j) {i j : Labels k} (hn : i ≠ j)
    (hr : G.Reachable (A i) (A j)) : total G A B = 0 := by
  apply left_cancel (test G A B) hn
  intro π
  have trans (ρ : Order k) :
      (close G A B (swap i j * ρ)).Connected → (close G A B ρ).Connected := by
    apply compare
    intro w
    apply Reachable.trans _ (cross ha G ρ w)
    apply along
    rw [Equiv.Perm.mul_apply]
    by_cases h : ρ w.succ = i
    · rw [h,swap_apply_left];exact hr.symm
    by_cases h' : ρ w.succ = j
    · rw [h',swap_apply_right];exact hr
    rw [swap_apply_of_ne_of_ne h h']
  have he : (close G A B (swap i j * π)).Connected ↔ (close G A B π).Connected := by
    refine ⟨trans π,?_⟩
    simpa only [← mul_assoc,swap_mul_self,one_mul] using trans (swap i j * π)
  unfold test
  simp only [he]

lemma right_drop (ha : ∀ i j, A i ≠ B j) {i j : Fin k} (hn : i ≠ j)
    (hr : G.Reachable (B i) (B j)) : total G A B = 0 := by
  apply right_cancel (test G A B) (Fin.succ_injective k |>.ne hn)
  intro π
  have trans (ρ : Order k) :
      (close G A B (ρ * swap i.succ j.succ)).Connected → (close G A B ρ).Connected := by
    apply compare
    intro w
    rw [Equiv.Perm.mul_apply]
    by_cases h : w=i
    · rw [h,swap_apply_left];exact (cross ha G ρ j).trans (along hr.symm)
    by_cases h' : w=j
    · rw [h',swap_apply_right];exact (cross ha G ρ i).trans (along hr)
    rw [swap_apply_of_ne_of_ne ((Fin.succ_injective k).ne h) ((Fin.succ_injective k).ne h')]
    exact cross ha G ρ w
  have he : (close G A B (π * swap i.succ j.succ)).Connected ↔ (close G A B π).Connected := by
    refine ⟨trans π,?_⟩
    simpa only [mul_assoc,swap_mul_self,mul_one] using trans (π * swap i.succ j.succ)
  unfold test
  simp only [he]

lemma loose_transfer (ha : ∀ i j, A i ≠ B j) (hb : Separated G B)
    (i : Fin k) (hi : ∀ j, ¬G.Reachable (B i) (A j))
    (π σ : Order k) (heq : ∀ j : Fin k, j ≠ i → π j.succ = σ j.succ)
    (hc : (close G A B π).Connected) : (close G A B σ).Connected := by
  let K := close G A B σ
  let r := A (π i.succ)
  let P := fun v => G.Reachable (B i) v ∨ K.Reachable r v
  have base : P r := Or.inr (Reachable.refl _)
  have band (j : Fin k) : P (A (π j.succ)) ↔ P (B j) := by
    by_cases h : j=i
    · subst j; exact iff_of_true base (Or.inl (Reachable.refl _))
    have cn : K.Reachable (A (π j.succ)) (B j) := by rw [heq _ h];exact cross ha G σ j
    have hh : ¬G.Reachable (B i) (B j) := fun t => h (hb _ _ t).symm
    unfold P
    rw [or_iff_right (hi _),or_iff_right hh]
    exact ⟨fun t => t.trans cn,fun t => t.trans cn.symm⟩
  have step (u v) (e : (close G A B π).Adj u v) : P u ↔ P v := by
    rcases e with e|e
    · exact or_congr (reach_iff _ e) (reach_iff _ (show K.Adj u v from Or.inl e))
    obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link e
    · exact band j
    · exact (band j).symm
  have allP (v) := (propagate hc P step r v).mp base
  have rt : K.Reachable r (B i) :=
    ((allP (A (σ i.succ))).resolve_left (hi _)).trans (cross ha G σ i)
  rw [connected_iff_exists_forall_reachable]
  exact ⟨r,fun v => (allP v).elim (fun h => rt.trans (along h)) id⟩

lemma loose_drop (ha : ∀ i j, A i ≠ B j) (hb : Separated G B)
    (i : Fin k) (hi : ∀ j, ¬G.Reachable (B i) (A j)) : total G A B = 0 := by
  apply right_cancel (test G A B) i.succ_ne_zero
  intro π
  have hs (j : Fin k) (hj : j ≠ i) : (π * swap i.succ 0) j.succ = π j.succ := by
    rw [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne ((Fin.succ_injective k).ne hj) j.succ_ne_zero]
  have he : (close G A B (π * swap i.succ 0)).Connected ↔ (close G A B π).Connected :=
    ⟨loose_transfer ha hb i hi _ _ hs,
      loose_transfer ha hb i hi _ _ (fun j hj => (hs j hj).symm)⟩
  unfold test
  simp only [he]

lemma outside_drop (h : ¬Covers G A) (hb : ∀ i, ∃ j, G.Reachable (A j) (B i)) :
    total G A B = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  suffices hn : ¬(close G A B π).Connected by simp [test,hn]
  intro hc
  let P := fun v => ∃ i, G.Reachable (A i) v
  have hA (i) : P (A i) := ⟨i,Reachable.refl _⟩
  have step (u v) (e : (close G A B π).Adj u v) : P u ↔ P v := by
    rcases e with e|e
    · exact exists_congr fun i => reach_iff _ e
    obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link e
    · exact iff_of_true (hA _) (hb j)
    · exact iff_of_true (hb j) (hA _)
  exact h (fun v => (propagate hc P step _ v).mp (hA 0))

theorem nonzero_layout (ha : ∀ i j, A i ≠ B j) (h : total G A B ≠ 0) :
    ∃ τ, Layout G A B τ := by
  have hl : Separated G A := fun i j he => by
    by_contra hn;exact h (left_drop ha hn he)
  have hr : Separated G B := fun i j he => by
    by_contra hn;exact h (right_drop ha hn he)
  have ht (i) : ∃ j, G.Reachable (A j) (B i) := by
    by_contra! hn
    exact h (loose_drop ha hr i (fun j e => hn j e.symm))
  exact layout_of_cover hl hr (by by_contra hn;exact h (outside_drop hn ht))

#print axioms nonzero_layout
end OMA.S_half_connected_spanning_subgraphs.Matching
