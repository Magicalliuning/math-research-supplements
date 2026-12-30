import TwinMonotone
import JoinWindow

/-! Independent contacts with a fixed core. A single vertex and a
matched pair have precisely the same chance of attaching to the core. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset FairStates Tune
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {a : Fin r ↪ Fin n}
variable {x y : Fin n} {P Q : SimpleGraph (Fin n) → Prop}

def zone (a : Fin r ↪ Fin n) (x : Fin n) : Set (Sym2 (Fin n)) :=
  {e | ∃ i, e=s(x,a i)}

def direct (a : Fin r ↪ Fin n) (x : Fin n) (F : SimpleGraph (Fin n)) :=
  ∃ i, F.Adj x (a i)

def served (a : Fin r ↪ Fin n) (x y : Fin n) (F : SimpleGraph (Fin n)) :=
  (direct a x F ∧ direct a y F) ∨
    (F.Adj x y ∧ (direct a x F ∨ direct a y F))

def support (a : Fin r ↪ Fin n) (x y : Fin n) :=
  zone a x ∪ zone a y ∪ {s(x,y)}

lemma direct_dep (a : Fin r ↪ Fin n) (x : Fin n) : Depends (zone a x) (direct a x) :=
  fun _ _ he => exists_congr fun i => he _ _ ⟨i,rfl⟩

lemma direct_rate (h : ∀ i, G.Adj x (a i)) : pr G (direct a x) = keep r := by
  have hz := no_edge (G:=G) univ (fun _ => x) a (fun i _ => h i)
    (fun i _ j _ he => (Sym2.eq_iff.mp he).elim (fun e => a.injective e.2)
      (fun e => ((h j).ne e.1).elim))
  simp only [card_univ,Fintype.card_fin,mem_univ,forall_const] at hz
  have he : (fun F => ¬direct a x F) = (fun F : SimpleGraph (Fin n) => ∀ i, ¬ F.Adj x (a i)) :=
    by funext F;simp [direct]
  have hh := FairStates.compl G (direct a x)
  rw [he,hz] at hh
  unfold keep step; linarith

lemma union_exact (G : SimpleGraph (Fin n)) (P Q : SimpleGraph (Fin n) → Prop) :
    pr G (fun F => P F ∨ Q F) + pr G (fun F => P F ∧ Q F) = pr G P + pr G Q := by
  have hu : {F | F ≤ G ∧ (P F ∨ Q F)} =
      {F | F ≤ G ∧ P F} ∪ {F | F ≤ G ∧ Q F} := by
    ext F; simp only [Set.mem_ofPred_eq,Set.mem_union];tauto
  have hi : {F | F ≤ G ∧ P F ∧ Q F} =
      {F | F ≤ G ∧ P F} ∩ {F | F ≤ G ∧ Q F} := by
    ext F; simp only [Set.mem_ofPred_eq,Set.mem_inter_iff];tauto
  unfold pr Join.ways
  rw [hu,hi,← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,Set.ncard_union_add_ncard_inter]

lemma fair_bridge {S : Set (Sym2 (Fin n))} (hp : Depends S P) (hq : Depends S Q)
    (he : G.Adj x y) (hd : s(x,y)∉S) :
    pr G (fun F => (P F ∧ Q F) ∨ (F.Adj x y ∧ (P F ∨ Q F))) =
      (pr G P+pr G Q)/2 := by
  have hd' : Disjoint {s(x,y)} S := Set.disjoint_left.mpr (fun e he' h => hd
    ((show e=s(x,y) from he') ▸ h))
  have h1 : Depends S (fun F => P F ∧ Q F) := fun F H e => and_congr (hp F H e) (hq F H e)
  have h2 : Depends S (fun F => P F ∨ Q F) := fun F H e => or_congr (hp F H e) (hq F H e)
  have hh := union_exact G (fun F => P F ∧ Q F) (fun F => F.Adj x y ∧ (P F ∨ Q F))
  have h3 : (fun F => (P F ∧ Q F) ∧ (F.Adj x y ∧ (P F ∨ Q F))) =
      (fun F => F.Adj x y ∧ (P F ∧ Q F)) := by funext F;apply propext;tauto
  rw [h3,independent (dep_bit x y) h1 hd',independent (dep_bit x y) h2 hd',bit he] at hh
  linarith only [hh,union_exact G P Q]

lemma served_rate (hx : ∀ i, G.Adj x (a i)) (hy : ∀ i, G.Adj y (a i))
    (he : x≠y → G.Adj x y) : pr G (served a x y)=keep r := by
  by_cases h : x=y
  · subst y
    have eq : served a x x=direct a x := by funext F;simp [served]
    rw [eq,direct_rate hx]
  have hp : Depends (zone a x ∪ zone a y) (direct a x) :=
    fun F H e => direct_dep _ _ F H (fun _ _ h => e _ _ (.inl h))
  have hq : Depends (zone a x ∪ zone a y) (direct a y) :=
    fun F H e => direct_dep _ _ F H (fun _ _ h => e _ _ (.inr h))
  have hd : s(x,y)∉zone a x ∪ zone a y := by
    rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact (Sym2.eq_iff.mp hi).elim (fun e => (hy i).ne e.2) (fun e => h e.2.symm)
    exact (Sym2.eq_iff.mp hi).elim (fun e => h e.1) (fun e => (hx i).ne e.1)
  unfold served
  rw [fair_bridge hp hq (he h) hd,direct_rate hx,direct_rate hy];ring

lemma served_dep (a : Fin r ↪ Fin n) (x y : Fin n) :
    Depends (support a x y) (served a x y) := by
  intro F H he
  unfold served
  rw [direct_dep a x F H (fun _ _ h => he _ _ (.inl (.inl h))),
    direct_dep a y F H (fun _ _ h => he _ _ (.inl (.inr h))),he x y (.inr rfl)]

#print axioms direct_rate
#print axioms fair_bridge
#print axioms served_rate
end OMA.S_half_connected_spanning_subgraphs.Clone
