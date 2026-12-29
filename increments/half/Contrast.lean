import Triple
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Variation under a transposition of two out of three common terminals.
The signed change factors into intrinsic counts of each side. -/
namespace OMA.S_half_connected_spanning_subgraphs.Triple
open SimpleGraph Join
open scoped Classical
variable {k l n : ℕ} {f f' : Fin k ↪ Fin n} {g g' : Fin l ↪ Fin n}
variable {a b x : Fin k} {c d y : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

noncomputable def sign (H : SimpleGraph (Fin k)) (a b x : Fin k) : ℤ :=
  (if Alone H a b x then 1 else 0) - (if Alone H b a x then 1 else 0)

noncomputable def Delta (H : SimpleGraph (Fin k)) (a b x : Fin k) : ℤ :=
  ∑ A ∈ (Set.toFinset {A | A ≤ H ∧ Hits A a b x}), sign A a b x

noncomputable def ok (H : SimpleGraph (Fin k)) (K : SimpleGraph (Fin l))
    (a b x : Fin k) (c d y : Fin l) : ℤ := if Meets H K a b x c d y then 1 else 0

private lemma sign_zero (h : Alone H x a b) : sign H a b x = 0 := by
  have he : Alone H a b x ↔ Alone H b a x := by
    exact ⟨fun q => ⟨fun u => q.1 u.symm,fun u => h.2 u.symm⟩,
      fun q => ⟨fun u => q.1 u.symm,fun u => h.1 u.symm⟩⟩
  unfold sign
  simp only [he, sub_self]

private lemma transposition (H : SimpleGraph (Fin k)) (K : SimpleGraph (Fin l))
    (a b x : Fin k) (c d y : Fin l) :
    ok H K a b x d c y - ok H K a b x c d y = sign H a b x * sign K c d y := by
  have hs : Alone K y d c ↔ Alone K y c d := and_comm
  unfold ok Meets
  simp only [hs]
  by_cases h : Alone H x a b ∧ Alone K y c d
  · rw [sign_zero h.1]
    simp [h]
  simp only [h,not_false_eq_true,and_true]
  unfold sign
  by_cases h1 : Alone H a b x <;> by_cases h2 : Alone H b a x <;>
    by_cases h3 : Alone K c d y <;> by_cases h4 : Alone K d c y <;>
    simp [h1,h2,h3,h4]

private lemma count_three (F : Frame3 f g a b x c d y)
    (hd : Disjoint (H.map f) (K.map g)) :
    (connectingCount (H.map f ⊔ K.map g) : ℤ) =
      ∑ A ∈ (Set.toFinset {A | A ≤ H ∧ Hits A a b x}),
      ∑ B ∈ (Set.toFinset {B | B ≤ K ∧ Hits B c d y}), ok A B a b x c d y := by
  unfold connectingCount
  rw [count_pairs hd (fun G => G.Connected),Set.ncard_eq_toFinset_card', ← Finset.sum_product' _ _ (fun A B => ok A B a b x c d y)]
  unfold ok
  rw [Finset.sum_boole]
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply congrArg Finset.card
  ext z
  rcases z with ⟨A,B⟩
  simp only [Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_filter,Finset.mem_product,
    triple_connected F]
  tauto

theorem product (F : Frame3 f g a b x c d y) (F' : Frame3 f' g' a b x d c y)
    (h : Disjoint (H.map f) (K.map g)) (h' : Disjoint (H.map f') (K.map g')) :
    (connectingCount (H.map f' ⊔ K.map g') : ℤ) - connectingCount (H.map f ⊔ K.map g) =
      Delta H a b x * Delta K c d y := by
  have he : (Set.toFinset {B | B ≤ K ∧ Hits B d c y}) = (Set.toFinset {B | B ≤ K ∧ Hits B c d y}) := by
    ext B
    rw [Set.mem_toFinset,Set.mem_toFinset]
    exact and_congr Iff.rfl (forall_congr' fun _ => or_left_comm)
  rw [count_three F' h',count_three F h,he,← Finset.sum_sub_distrib]
  unfold Delta
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun B _ => transposition _ _ _ _ _ _ _ _)

theorem balance (H : SimpleGraph (Fin k)) (a b x : Fin k) :
    Delta H a b x =
      (splitSet H a x).ncard - ((splitSet H b x).ncard : ℤ) := by
  let W := Set.toFinset {A | A ≤ H ∧ Hits A a b x}
  have hb (j : Fin k) (hj : j=a ∨ j=b) :
      (∑ A ∈ W, if A ∈ splitSet H j x then (1:ℤ) else 0) = (splitSet H j x).ncard := by
    rw [Finset.sum_boole,Set.ncard_eq_toFinset_card']
    apply congrArg (fun n : ℕ => (n : ℤ))
    apply congrArg Finset.card
    ext A
    simp only [W,Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_filter,and_iff_right_iff_imp]
    intro h
    refine ⟨h.1.1,fun v => ?_⟩
    rcases h.1.2 v with u|u
    · rcases hj with rfl|rfl
      · exact .inl u
      · exact .inr (.inl u)
    exact .inr (.inr u)
  rw [← hb a (.inl rfl),← hb b (.inr rfl),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Set.mem_toFinset] at hA
  obtain ⟨ha,hits⟩ := hA
  have hab : A.Reachable a b ↔ A.Reachable b a := ⟨Reachable.symm,Reachable.symm⟩
  have ax : A ∈ splitSet H a x ↔ (A.Reachable a b ∨ A.Reachable b x) ∧ ¬A.Reachable a x := by
    constructor
    · intro h
      exact ⟨(h.1.2 b).imp id Reachable.symm,h.2⟩
    · rintro ⟨h,hx⟩
      refine ⟨⟨ha,fun i => ?_⟩,hx⟩
      rcases hits i with t|t|t
      · exact .inl t
      · exact h.elim (fun r => .inl (r.trans t)) (fun r => .inr (r.symm.trans t))
      · exact .inr t
  have bx : A ∈ splitSet H b x ↔ (A.Reachable b a ∨ A.Reachable a x) ∧ ¬A.Reachable b x := by
    constructor
    · intro h
      exact ⟨(h.1.2 a).imp id Reachable.symm,h.2⟩
    · rintro ⟨h,hx⟩
      refine ⟨⟨ha,fun i => ?_⟩,hx⟩
      rcases hits i with t|t|t
      · exact h.elim (fun r => .inl (r.trans t)) (fun r => .inr (r.symm.trans t))
      · exact .inl t
      · exact .inr t
  unfold sign Alone
  simp only [ax,bx,←hab]
  by_cases r : A.Reachable a b
  · have hs : A.Reachable b x ↔ A.Reachable a x :=
      ⟨fun h => r.trans h,fun h => r.symm.trans h⟩
    simp [r,hs]
  by_cases t : A.Reachable a x <;> by_cases u : A.Reachable b x <;> simp [r,t,u]

#print axioms product
#print axioms balance
end OMA.S_half_connected_spanning_subgraphs.Triple
