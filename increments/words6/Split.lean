import Pool
namespace Words6

theorem both (a : Step) (xs : List Step) (d s u : ℕ)
    (yes : walk xs d (s &&& a.keep) (u &&& a.col))
    (no : walk xs (d+1) s u) : walk (a::xs) (d+1) s u := by
  simp only [walk,beq_iff_eq,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
    Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨.inr yes,no⟩

theorem skip (a : Step) (xs : List Step) (d s u : ℕ)
    (inv : s &&& a.bad ≠ 0) (no : walk xs (d+1) s u) :
    walk (a::xs) (d+1) s u := by
  simp only [walk,beq_iff_eq,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
    Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  exact ⟨.inl inv,no⟩

end Words6
