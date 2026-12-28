import Std

namespace Leaf

/-- A request asks either for no flip or for the indicated orientation of one component. -/
def Works {ι : Type} (o : ι → Bool) (s : Option (ι × Bool)) : Prop :=
  ∀ i b, s = some (i, b) → o i = b

theorem two_choices {ι : Type} (s t : Option (ι × Bool))
    (ok : ∀ i a b, s = some (i,a) → t = some (i,b) → a = b) :
    ∃ o, Works o s ∧ Works o t := by
  classical
  cases s with
  | none =>
    cases t with
    | none => exact ⟨fun _ => false, by simp [Works]⟩
    | some p =>
      rcases p with ⟨i,b⟩
      exact ⟨fun _ => b, by simp [Works]⟩
  | some p =>
    rcases p with ⟨i,a⟩
    cases t with
    | none => exact ⟨fun _ => a, by simp [Works]⟩
    | some q =>
      rcases q with ⟨j,b⟩
      refine ⟨fun k => if k = i then a else b, ?_, ?_⟩
      · simp [Works]
      · intro k v h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        by_cases he : j = i
        · subst j
          simpa using ok i a b rfl rfl
        · simp [he]

theorem pairwise_pay {ι R : Type} (code : R → Option (ι × Bool)) (meet : R → R → Prop)
    (swap : ∀ r s o, Works o (code r) → Works o (code s) → meet r s)
    (clash : ∀ r s i a b, code r = some (i,a) → code s = some (i,b) →
      a ≠ b → meet r s) : ∀ r s, meet r s := by
  intro r s
  apply Classical.byContradiction
  intro h
  obtain ⟨o, hr, hs⟩ := two_choices (code r) (code s)
    (fun i a b ha hb => Classical.byContradiction fun hn => h (clash r s i a b ha hb hn))
  exact h (swap r s o hr hs)

/-- The two ports of a leaf have distinct possible pages, indexed by their tip. -/
theorem common_edge {R V : Type} (port : R → Bool) (tip : R → V)
    (cross : ∀ x y, port x ≠ port y → tip x = tip y) :
    (∃ b, ∀ x, port x = b) ∨ ∃ v, ∀ x, tip x = v := by
  classical
  by_cases h : ∃ x y, port x ≠ port y
  · obtain ⟨x,y,hxy⟩ := h
    right
    refine ⟨tip x, fun z => ?_⟩
    by_cases hz : port z = port x
    · exact (cross z y (hz.symm ▸ hxy)).trans (cross x y hxy).symm
    · exact cross z x hz
  · left
    by_cases q : Nonempty R
    · obtain ⟨x⟩ := q
      exact ⟨port x, fun y => Classical.byContradiction (fun e => h ⟨y,x,e⟩)⟩
    · exact ⟨false, fun x => False.elim (q ⟨x⟩)⟩

/-- The last case of the inter-component clash. The two old faces cover
    every K4 edge except at most one. -/
theorem clash_K4 {E : Type} (taken : E → Prop) (diag ac bd : E)
    (support : ∀ e, e = ac ∨ e = bd → e = diag ∨ taken e)
    (sep : ac ≠ bd) (u : ¬taken ac) (v : ¬taken bd) : False := by
  have a := (support ac (.inl rfl)).resolve_right u
  have b := (support bd (.inr rfl)).resolve_right v
  exact sep (a.trans b.symm)

theorem account (k c r p t l h d z cost : Nat)
    (degree : 2*r + 2*p + l + 4*c = 4*k + t)
    (purchase : cost + z ≤ 3*c + r + p + d + h + l)
    (neighbor : h ≤ 3*t) (leaves : l ≤ 3*t) :
    2*cost + 2*z ≤ 4*k + 2*c + 2*d + 2*h + t + l ∧
    cost + z ≤ 2*k + c + d + 5*t := by omega

#print axioms two_choices
#print axioms pairwise_pay
#print axioms common_edge
#print axioms clash_K4
#print axioms account
end Leaf
