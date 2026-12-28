import PermDeletion
import PermFactor

/-! The determinant identity directly for connectingCount. No
graph-specific count or partition count is supplied as a hypothesis. -/
noncomputable section
open SimpleGraph Finset Equiv
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore

variable {n h : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def deleteList (L R : Fin h → α → Fin n) (w : Fin h → Perm α) :
    Fin h × α → Sym2 (Fin n) :=
  fun ji => s(L ji.1 ji.2, R ji.1 (w ji.1 ji.2))

def table (L R : Fin h → α → Fin n) (P : Part n) (j : Fin h) :
    Matrix α α ℤ :=
  fun i t => if same P (L j i) (R j t) then 1 else 2

structure Available (G : Graph n) (L R : Fin h → α → Fin n) : Prop where
  edge : ∀ j i t, G.Adj (L j i) (R j t)
  distinct : ∀ w : Fin h → Perm α, Function.Injective (deleteList L R w)

def switched (G : Graph n) (L R : Fin h → α → Fin n) (w : Fin h → Perm α) :=
  remove G (deleteList L R w)

variable {G : Graph n} {L R : Fin h → α → Fin n}

lemma Available.count (H : Available G L R) (r : Fin n) (w : Fin h → Perm α) :
    (2:ℤ)^(h*Fintype.card α) * connectingCount (switched G L R w) =
      ∑ P ∈ (cuts r).powerset, term G P * ∏ j, entry (table L R P j) (w j) := by
  rw [cut_formula r,mul_sum]
  apply sum_congr rfl
  intro P _
  have he (ji : Fin h × α) : deleteList L R w ji ∈ G.edgeSet :=
    mem_edgeSet.mpr (H.edge _ _ _)
  have hx := remove_factor G _ (H.distinct w) he P
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.prod_prod_type] at hx
  rw [switched,hx]
  congr 1
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  have ht : deleteList L R w (j,i) ∈ (cap P).edgeSet ↔ same P (L j i) (R j (w j i)) := by
    rw [deleteList,mem_edgeSet]
    exact and_iff_right (H.edge j i (w j i)).ne
  simp only [ht,table]

/-- General signed count. This does not require the two parity orbits
to be isomorphism classes. -/
theorem determinant_count (H : Available G L R) (r : Fin n) :
    (2:ℤ)^(h*Fintype.card α) *
        ∑ w : Fin h → Perm α, signature w * connectingCount (switched G L R w) =
      ∑ P ∈ (cuts r).powerset, term G P * ∏ j, (table L R P j).det := by
  rw [mul_sum]
  have he (w : Fin h → Perm α) :
      (2:ℤ)^(h*Fintype.card α) * (signature w * connectingCount (switched G L R w)) =
        ∑ P ∈ (cuts r).powerset, term G P * (signature w * ∏ j, entry (table L R P j) (w j)) := by
    rw [mul_left_comm,H.count r w,mul_sum]
    apply sum_congr rfl
    intro P _
    ring
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [←mul_sum,expand (table L R P)]

theorem parity_difference [Nontrivial α] (H : Available G L R) (r : Fin n) (hh : 0 < h)
    (A B : ℕ) (ho : ∀ w : Fin h → Perm α,
      connectingCount (switched G L R w) = if signature w = 1 then A else B) :
    (Fintype.card (Perm α) : ℤ)^h * (2:ℤ)^(h*Fintype.card α) * ((A:ℤ)-B) =
       2 * ∑ P ∈ (cuts r).powerset, term G P * ∏ j, (table L R P j).det := by
  let Q := (2:ℤ)^(h*Fintype.card α)
  have he := difference (cuts r).powerset hh (Q*A) (Q*B) (term G) (table L R)
    (fun w => by rw [← H.count r w,ho]; split <;> rfl)
  rw [←he,←mul_sub,mul_assoc]

lemma killed (P : Part n) (j : Fin h) (a b : α) (hne : a ≠ b)
    (he : same P (L j a) (L j b)) :
    (∏ i, (table L R P i).det) = 0 := by
  refine prod_eq_zero (mem_univ j) (vanishes _ a b hne ?_)
  intro t
  have hi : same P (L j a) (R j t) ↔ same P (L j b) (R j t) :=
    ⟨fun h S hS => (he S hS).symm.trans (h S hS),
     fun h S hS => (he S hS).trans (h S hS)⟩
  simp only [table,hi]

#print axioms Available.count
#print axioms determinant_count
#print axioms parity_difference
#print axioms killed
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
