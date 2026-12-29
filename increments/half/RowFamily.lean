import RowDet

/-! Three rows on explicitly numbered vertices, with arbitrary within-row
edges. Two sparse diagonals force a unique compatible layout. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical

abbrev V (k : ℕ) := Fin (3*k+1)
def a (k : ℕ) (i : Labels k) : V k := ⟨i.val, by omega⟩
def b (k : ℕ) (j : Fin k) : V k := ⟨k+1+j.val, by omega⟩
def t (k : ℕ) (j : Fin k) : V k := ⟨2*k+1+j.val, by omega⟩

def row {k : ℕ} (x : V k) : ℕ := if x.val ≤ k then 0 else if x.val ≤ 2*k then 1 else 2

variable {k : ℕ}

@[simp] lemma row_a (i : Labels k) : row (a k i) = 0 := by
  unfold a row
  simp only
  split_ifs <;> omega
@[simp] lemma row_b (i : Fin k) : row (b k i) = 1 := by
  unfold b row
  simp only
  split_ifs <;> omega
@[simp] lemma row_t (i : Fin k) : row (t k i) = 2 := by
  unfold t row
  simp only
  split_ifs <;> omega

theorem arange (k : ℕ) : Function.Injective (a k) := fun _ _ h =>
  Fin.ext (congrArg (@Fin.val (3*k+1)) h)
theorem brange (k : ℕ) : Function.Injective (b k) := by
  intro i j h
  have he : k+1+i.val=k+1+j.val := congrArg Fin.val h
  exact Fin.ext (by omega)
theorem trange (k : ℕ) : Function.Injective (t k) := by
  intro i j h
  have he : 2*k+1+i.val=2*k+1+j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma ab (i : Labels k) (j : Fin k) : a k i ≠ b k j := by
  intro he; have e := congrArg row he; simp at e
lemma at_ne (i : Labels k) (j : Fin k) : a k i ≠ t k j := by
  intro he; have e := congrArg row he; simp at e
lemma bt (i j : Fin k) : b k i ≠ t k j := by
  intro he; have e := congrArg row he; simp at e

lemma row_cover (x : V k) : (∃ i, x=a k i) ∨ (∃ j, x=b k j) ∨ ∃ i, x=t k i := by
  by_cases h : x.val ≤ k
  · exact Or.inl ⟨⟨x.val,by omega⟩,rfl⟩
  by_cases h' : x.val ≤ 2*k
  · refine Or.inr (Or.inl ⟨⟨x.val-(k+1),by omega⟩,Fin.ext ?_⟩)
    change x.val=k+1+(x.val-(k+1));omega
  refine Or.inr (Or.inr ⟨⟨x.val-(2*k+1),by omega⟩,Fin.ext ?_⟩)
  change x.val=2*k+1+(x.val-(2*k+1));omega

def inRow (W : SimpleGraph (V k)) : SimpleGraph (V k) where
  Adj i j := W.Adj i j ∧ row i = row j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def host (W : SimpleGraph (V k)) := inRow W ⊔ paths (a k) (b k) (t k) 1

private lemma across (W : SimpleGraph (V k)) {x y : V k}
    (h : (host W).Adj x y) (hr : row x ≠ row y) :
    ∃ j : Fin k, (x = a k j.succ ∧ y = t k j) ∨ (y = a k j.succ ∧ x = t k j) ∨
      (x = b k j ∧ y = t k j) ∨ (y = b k j ∧ x = t k j) := by
  rcases h with e|e|e
  · exact (hr e.2).elim
  · obtain ⟨j,_,he⟩ := at_link e
    exact ⟨j,he.elim Or.inl (fun hv => .inr (.inl hv))⟩
  · obtain ⟨j,_,he⟩ := at_link e
    exact ⟨j,.inr (.inr he)⟩

theorem structured (W : SimpleGraph (V k)) : Rows (host W) (a k) (b k) (t k) := by
  refine ⟨⟨arange k,brange k,ab,?_⟩,trange k,at_ne,bt,row_cover,?_⟩
  · intro i j h
    obtain ⟨u,h⟩ := across W h (by simp)
    rcases h with h|h|h|h
    · exact bt j u h.2
    · exact at_ne i u h.2
    · exact ab i u h.1
    · exact at_ne i u h.2
  · intro i j h
    obtain ⟨u,h⟩ := across W h (by simp)
    rcases h with h|h|h|h
    · exact (ab _ _ h.1.symm).elim
    · exact (at_ne _ _ h.1.symm).elim
    · exact (brange k h.1).trans (trange k h.2).symm
    · exact (bt _ _ h.1.symm).elim

theorem admissible (W : SimpleGraph (V k)) (τ : Order k) :
    Fits (host W) (a k) (b k) (t k) τ ↔ τ=1 := by
  refine ⟨?_,?_⟩
  · intro hf
    apply unique_completion
    intro i
    obtain ⟨j,h⟩ := across W (hf i).1 (by simp)
    rcases h with h|h|h|h
    · have e := trange k h.2
      subst j
      exact arange k h.1
    · exact (at_ne _ _ h.2).elim
    · exact (ab _ _ h.1).elim
    · exact (at_ne _ _ h.2).elim
  · rintro rfl
    have hp := fits_paths (structured W) 1
    exact fun j => ⟨Or.inr (hp j).1,Or.inr (hp j).2⟩

theorem unit_index (W : SimpleGraph (V k)) :
    index (host W) (a k) (b k) = 1 := by
  unfold index
  rw [Finset.sum_eq_single (1 : Order k)]
  · rw [weights (structured W),if_pos ((admissible W 1).mpr rfl)]
    simp [ε]
  · intro τ _ ht
    rw [weights (structured W),if_neg (mt (admissible W τ).mp ht)]
    simp
  · simp

theorem constant_sum (hk : 0 < k) (W : SimpleGraph (V k)) :
    alt (host W) (a k) (b k) = (-1:ℤ)^k * k.factorial := by
  rw [alternating_formula hk (structured W).toPorts,unit_index,one_mul]

#print axioms structured
#print axioms unit_index
#print axioms constant_sum
end OMA.S_half_connected_spanning_subgraphs.Matching
