import RootLabels
import Contrast
import Mathlib.Tactic.Linarith

/-! Two fresh vertices, each with one old neighbor, joined by one edge.
All counts and inequalities include states with isolated vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails
open SimpleGraph Triple
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b x : Fin n}

def p (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ
def q (n : ℕ) : Fin (n+2) := 0
def extend (G : SimpleGraph (Fin n)) (a b : Fin n) :=
  sprout (sprout G a) b.succ
def rung (G : SimpleGraph (Fin n)) (a b : Fin n) :=
  extend G a b ⊔ link (p n) (q n)
def upTwo (R : Set (Fin n)) := liftRoots (liftRoots R)

lemma pq (n : ℕ) : p n ≠ q n := Fin.succ_ne_zero _

lemma fresh (G : SimpleGraph (Fin n)) (a b : Fin n) :
    ¬ (extend G a b).Adj (p n) (q n) := by
  rintro (h|h)
  · exact no_zero _ _ h
  · have he : (p n=b.succ.succ ∧ q n=0) ∨ (q n=b.succ.succ ∧ p n=0) := h.2
    rcases he with ⟨h1,_⟩|⟨_,h1⟩
    · exact b.succ_ne_zero (Fin.succ_injective _ h1.symm)
    · exact pq n h1

lemma turn_total (G : SimpleGraph (Fin n)) (a b : Fin n) :
    2 ^ (rung G a b).edgeSet.ncard = 8 * 2 ^ G.edgeSet.ncard := by
  unfold rung
  rw [twice_total _ (pq n) (fresh G a b)]
  unfold extend
  rw [total_sprout,total_sprout]
  ring

lemma extend_left (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (extend G a b) (insert (p n) (upTwo R)) = Z G (insert a R) + Z G R := by
  have lift : insert (p n) (upTwo R) = liftRoots (insert 0 (liftRoots R)) := by
    unfold p upTwo liftRoots
    rw [Set.image_insert_eq]
  rw [lift]
  unfold extend
  rw [old_count,new_count]

lemma extend_right (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (extend G a b) (insert (q n) (upTwo R)) = Z G (insert b R) + Z G R := by
  have lift : insert b.succ (liftRoots R) = liftRoots (insert b R) := by
    unfold liftRoots;rw [Set.image_insert_eq]
  unfold extend q upTwo
  rw [new_count,lift,old_count,old_count]

lemma extend_both (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (extend G a b) (insert (p n) (insert (q n) (upTwo R))) =
      Z G (insert a (insert b R)) + Z G (insert b R) + Z G (insert a R) + Z G R := by
  have lift : insert (p n) (upTwo R) = liftRoots (insert 0 (liftRoots R)) := by
    unfold p upTwo liftRoots;rw [Set.image_insert_eq]
  have pair_lift : insert b.succ (insert 0 (liftRoots R)) = insert 0 (liftRoots (insert b R)) := by
    unfold liftRoots;rw [Set.image_insert_eq,Set.insert_comm]
  rw [Set.insert_comm (p n),lift]
  unfold extend q
  rw [new_count,pair_lift,new_count,new_count]
  omega

lemma root_edge_right {R : Set (Fin n)} (hb : b ∈ R) (hne : a ≠ b) (hn : ¬ G.Adj a b) :
    Z (G ⊔ link a b) R = Z G (insert a R) + Z G R := by
  have ht : link a b = link b a := by ext i j; simp only [link,fromRel_adj];tauto
  rw [ht,root_edge hb hne.symm (fun h => hn h.symm)]

theorem rung_left (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (rung G a b) (insert (p n) (upTwo R)) =
      Z G (insert a (insert b R)) + Z G (insert b R) + 2*Z G (insert a R) + 2*Z G R := by
  unfold rung
  rw [root_edge (Set.mem_insert _ _) (pq n) (fresh G a b),Set.insert_comm (q n),
    extend_both,extend_left]
  omega

theorem rung_right (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (rung G a b) (insert (q n) (upTwo R)) =
      Z G (insert a (insert b R)) + 2*Z G (insert b R) + Z G (insert a R) + 2*Z G R := by
  unfold rung
  rw [root_edge_right (Set.mem_insert _ _) (pq n) (fresh G a b),
    extend_both,extend_right]
  omega

theorem rung_both (G : SimpleGraph (Fin n)) (a b : Fin n) (R : Set (Fin n)) :
    Z (rung G a b) (insert (p n) (insert (q n) (upTwo R))) =
      2*(Z G (insert a (insert b R)) + Z G (insert b R) + Z G (insert a R) + Z G R) := by
  unfold rung
  rw [root_edge (Set.mem_insert _ _) (pq n) (fresh G a b),
      Set.insert_comm (q n) (p n),Set.insert_idem,extend_both]
  omega

lemma one_lift (x : Fin n) : upTwo {x} = {x.succ.succ} := by
  unfold upTwo liftRoots; simp

lemma sign_eq (G : SimpleGraph (Fin n)) (a b x : Fin n) :
    Delta G a b x = (Z G {a,x} : ℤ) - Z G {b,x} := by
  rw [balance,pair,pair]
  have h1 := split_plus_connected G a x
  have h2 := split_plus_connected G b x
  omega

theorem rung_delta (G : SimpleGraph (Fin n)) (a b x : Fin n) :
    Delta (rung G a b) (p n) (q n) x.succ.succ = Delta G a b x := by
  rw [sign_eq,sign_eq,← one_lift,rung_left,rung_right]
  omega

#print axioms turn_total
#print axioms rung_both
#print axioms rung_delta
end OMA.S_half_connected_spanning_subgraphs.Join.Rails
