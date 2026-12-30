import PhaseCycle

/-! A graph split: retain all edges on the two sides, add exactly the
complete bipartite graph between the selected ports of the two sides. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Stars
open scoped Classical
variable {m n k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
variable {A : Finset (Fin n)} {B : Finset (Fin k)}

def rectangle (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (A : Finset (Fin n)) (B : Finset (Fin k)) :=
  toggle (toggle (G.map (old n k)) (H.map (tip n k)))
    (across (A.map (old n k)) (B.map (tip n k)))

lemma old_not_in {i : Fin n} : old n k i ∉ B.map (tip n k) := by
  intro e
  obtain ⟨j,_,he⟩ := mem_map.mp e
  exact apart i j he.symm

lemma new_not_in {j : Fin k} : tip n k j ∉ A.map (old n k) := by
  intro e
  obtain ⟨i,_,he⟩ := mem_map.mp e
  exact apart i j he

lemma absent_old (i : Fin n) (j : Fin (n+k)) : ¬(H.map (tip n k)).Adj (old n k i) j := by
  intro h
  obtain ⟨x,_,_,he,_⟩ := (map_adj _ _ _ _).mp h
  exact apart _ _ he.symm

lemma absent_new (i : Fin (n+k)) (j : Fin k) : ¬(G.map (old n k)).Adj i (tip n k j) := by
  intro h
  obtain ⟨_,y,_,_,he⟩ := (map_adj _ _ _ _).mp h
  exact apart _ _ he

theorem sides_left (x y : Fin n) :
    (rectangle G H A B).Adj (old n k x) (old n k y) ↔ G.Adj x y := by
  rw [rectangle,toggle_adj,toggle_adj,map_adj_apply]
  have hn : ¬(across (A.map (old n k)) (B.map (tip n k))).Adj (old n k x) (old n k y) := by
    simp only [across,old_not_in];tauto
  exact by simp only [hn,absent_old,not_false_eq_true,iff_true]

theorem sides_right (x y : Fin k) :
    (rectangle G H A B).Adj (tip n k x) (tip n k y) ↔ H.Adj x y := by
  rw [rectangle,toggle_adj,toggle_adj,map_adj_apply]
  have hn : ¬(across (A.map (old n k)) (B.map (tip n k))).Adj (tip n k x) (tip n k y) := by
    simp only [across,new_not_in];tauto
  have hp := absent_new (G:=G) (tip n k x) y
  tauto

theorem sides_cross (x : Fin n) (y : Fin k) :
    (rectangle G H A B).Adj (old n k x) (tip n k y) ↔ x∈A ∧ y∈B := by
  rw [rectangle,toggle_adj,toggle_adj]
  have ha := absent_new (G:=G) (old n k x) y
  have hb := absent_old (H:=H) x (tip n k y)
  have hx : old n k x ∈ A.map (old n k) ↔ x∈A := mem_map' _
  have hy : tip n k y ∈ B.map (tip n k) ↔ y∈B := mem_map' _
  simp only [across,new_not_in,hx,hy]
  tauto

lemma embedded_weight (G : SimpleGraph (Fin n)) (u : Fin n ↪ Fin m) (c : Fin m → Fin 3) :
    weight (G.map u) c=weight G (c ∘ u) := by
  rw [supported]
  trans ∏ e∈G.edgeSet.toFinset.map u.sym2Map, bond c e
  · apply prod_congr
    · ext e
      simp only [Set.mem_toFinset,edgeSet_map,Set.mem_image,mem_map]
    exact fun _ _ => rfl
  rw [prod_map,supported]
  apply prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j => rfl

lemma embedded_color (A : Finset (Fin n)) (u : Fin n ↪ Fin m) (c : Fin m → Fin 3) :
    color c (A.map u)=color (c ∘ u) A := by rw [color,sum_map];rfl

theorem rectangle_total (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (A : Finset (Fin n)) (B : Finset (Fin k)) :
    total (rectangle G H A B) =
      ∑ c, weight G c * ∑ d, weight H d*sign (color c A) (color d B) := by
  let f := fun z : (Fin n → Fin 3) × (Fin k → Fin 3) =>
    weight G z.1 * (weight H z.2*sign (color z.1 A) (color z.2 B))
  calc
    _ = ∑ u, f (splitColors n k 3 u) := by
      unfold total
      apply sum_congr rfl
      intro u _
      rw [rectangle,weight_toggle,weight_toggle,embedded_weight,embedded_weight,
        weight_across,embedded_color,embedded_color,mul_assoc]
      rfl
    _ = ∑ z, f z := Equiv.sum_comp _ _
    _ = _ := by rw [Fintype.sum_prod_type];simp only [f,mul_sum]

#print axioms sides_left
#print axioms sides_right
#print axioms sides_cross
#print axioms rectangle_total
end OMA.S_half_connected_spanning_subgraphs.Phase
