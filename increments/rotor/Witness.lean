import Residue

noncomputable section
namespace RotorCycles

def W (k : ℕ) : ZTable := fun v => U (2*k) v - 2 * U k v

theorem actual_patch (k : ℕ) : patch (W k) := by
  obtain ⟨S,hS⟩ := run_small k
  obtain ⟨D,hD⟩ := run_small (2*k)
  refine ⟨⟨S ∪ D,?_⟩,?_,?_⟩
  · intro v hv
    unfold W U at hv
    by_cases h : asInt (run k) v = 0
    · exact Finset.mem_union.mpr (.inr (hD v (by omega)))
    · exact Finset.mem_union.mpr (.inl (hS v h))
  · intro v hv
    simp only [W,U,(run_valid k).2.1 v hv,(run_valid (2*k)).2.1 v hv]
    ring
  · rw [W,U,U,(run_valid k).2.2.1,(run_valid (2*k)).2.2.1]
    push_cast
    ring

theorem exact_B (k : ℕ) (x y : ℤ) :
    B (P k) (W k) x y = ZA (U (2*k)) x y - 2 * ZA (U k) x y := by
  have h := erase k (W k) x y
  rw [show addCorrection (U k) (W k) = U (2*k) by
    funext v; unfold addCorrection W; ring] at h
  linarith

theorem exact_off (k : ℕ) (x y : ℤ) (hy : 1 ≤ y) (hne : (x,y) ≠ (0,1)) :
    B (P k) (W k) x y = W k (x,y) := by
  rw [exact_B,off_source _ _ _ hy hne,off_source _ _ _ hy hne]
  rfl

theorem exact_at (k : ℕ) : B (P k) (W k) 0 1 = J k := by
  rw [exact_B,at_source,at_source]
  rfl

def Upper (p w : ZTable) : Prop :=
  patch w ∧ ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → B p w x y ≤ w (x,y)

def Lower (p w : ZTable) : Prop :=
  patch w ∧ ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → w (x,y) ≤ B p w x y

theorem certificates (k : ℕ) (b : ℤ) :
    |J k| ≤ b ↔
    (∃ w, Upper (P k) w ∧ B (P k) w 0 1 ≤ b) ∧
    (∃ w, Lower (P k) w ∧ -b ≤ B (P k) w 0 1) := by
  rw [abs_le,← exact_at]
  constructor
  · rintro ⟨l,u⟩
    exact ⟨⟨W k,⟨actual_patch _,fun x y hy hne => (exact_off k x y hy hne).le⟩,u⟩,
      ⟨W k,⟨actual_patch _,fun x y hy hne => (exact_off k x y hy hne).ge⟩,l⟩⟩
  · rintro ⟨⟨v,⟨hv,av⟩,u⟩,⟨w,⟨hw,aw⟩,l⟩⟩
    rw [exact_at]
    exact ⟨l.trans (lower _ _ hw aw),(upper _ _ hv av).trans u⟩

theorem criterion :
    (∃ b : ℕ, Counts b) ↔
    ∃ b : ℕ, ∀ k : ℕ,
      (∃ w, Upper (P k) w ∧ B (P k) w 0 1 ≤ b) ∧
      (∃ w, Lower (P k) w ∧ -(b:ℤ) ≤ B (P k) w 0 1) := by
  simp only [← certificates]
  exact recode

end RotorCycles
end
#print axioms RotorCycles.certificates
#print axioms RotorCycles.criterion
