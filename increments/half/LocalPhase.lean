import PairForms

/-! Local complementation acts on the signed three-color sum by a
two-term formula. Here the vertex of interest has label zero. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {A : Finset (Fin n)} {i : Fin n}

def quad (x : V) : ℤ := if x=0 then 1 else -1

lemma quad_add : ∀ a b : V, quad (a+b)=quad a*quad b*sign a b := by decide +kernel
lemma quad_bit : ∀ i, quad (bit i)= -1 := by decide +kernel
lemma quad_one : ∀ x : V, 2*quad x*one x=one x+3 := by decide +kernel

def inside (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ x∈A ∧ y∈A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma inside_add (hi : i∉A) :
    inside (insert i A) = toggle (inside A) (across {i} A) := by
  ext x y
  rw [toggle_adj]
  simp only [inside,across,mem_singleton,mem_insert]
  grind

theorem inside_sign (A : Finset (Fin n)) (c : Fin n→Fin 3) :
    weight (inside A) c = (-1)^A.card * quad (color c A) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : inside (∅ : Finset (Fin n))=⊥ := by ext;simp [inside]
    rw [he]
    simp [weight,quad,color]
  | @insert i A hi ih =>
    have he : color c (insert i A) = bit (c i) + color c A := sum_insert hi
    rw [inside_add hi,weight_toggle,ih,across_comm,weight_row,he,quad_add,quad_bit,
      sign_swap (bit (c i)),card_insert_of_notMem hi,pow_succ]
    ring

def atZero (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  spoke (toggle G (inside A)) A

theorem at_zero_integer (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    2*total (atZero G A)=(-1)^A.card*(total (spoke G A)+3*total G) := by
  rw [atZero,spoke_total,spoke_total,total,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [weight_toggle,inside_sign]
  linarith only [congrArg (fun z : ℤ => (-1:ℤ)^A.card*weight G c*z) (quad_one (color c A))]

theorem at_zero_mod (a : Fin n) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    normCount (atZero G A) ≡ (-1:ℤ)^(A.card+1)*normCount (spoke G A) [ZMOD 3] := by
  have he := at_zero_integer G A
  rw [three_score (0:Fin (n+1)),three_score (0:Fin (n+1)),three_score a] at he
  refine (score_mod 0 _).symm.trans (Int.ModEq.trans ?_ ((score_mod 0 _).mul_left _))
  rw [Int.modEq_iff_dvd,pow_succ]
  exact ⟨(-1)^A.card * score G - score (atZero G A),by linarith⟩

#print axioms inside_sign
#print axioms at_zero_integer
#print axioms at_zero_mod
end OMA.S_half_connected_spanning_subgraphs.Phase
