import Prune

/-! Adding one vertex or one edge with labelled roots. All spanning states
are counted on the original simple graph order. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails
open SimpleGraph
open scoped Classical
variable {n : ℕ} {G A : SimpleGraph (Fin n)} {u v : Fin n}

def Serves (R : Set (Fin n)) (G : SimpleGraph (Fin n)) :=
  ∀ i, ∃ r ∈ R, G.Reachable r i

noncomputable def Z (G : SimpleGraph (Fin n)) (R : Set (Fin n)) := ways G (Serves R)

lemma singleton (G : SimpleGraph (Fin n)) (x : Fin n) :
    Z G {x} = connectingCount G := by
  unfold Z ways connectingCount
  apply congrArg Set.ncard
  ext A
  refine and_congr Iff.rfl ⟨?_,fun h i => ⟨x,rfl,h x i⟩⟩
  intro h
  rw [connected_iff_exists_forall_reachable]
  refine ⟨x,fun i => ?_⟩
  obtain ⟨r,hr,he⟩ := h i
  exact (show r=x from hr) ▸ he

lemma pair (G : SimpleGraph (Fin n)) (a b : Fin n) :
    Z G {a,b} = (wired G a b).ncard := by
  unfold Z ways wired
  apply congrArg Set.ncard
  ext A
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h i
    obtain ⟨r,hr,he⟩ := h i
    rcases hr with rfl|hr
    · exact .inl he
    exact .inr ((show r=b from hr) ▸ he)
  · intro h i
    exact (h i).elim (fun he => ⟨a,.inl rfl,he⟩) (fun he => ⟨b,.inr rfl,he⟩)

lemma walk_pass {G : SimpleGraph (Fin n)} (P : Fin n → Prop)
    (step : ∀ i j, G.Adj i j → (P i ↔ P j)) {i j} (r : G.Reachable i j) :
    P i ↔ P j := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact Iff.rfl
  | cons e _ ih => exact (step _ _ e).trans ih

lemma force_root {R : Set (Fin n)} (hu : u ∈ R) (hne : u ≠ v) (A : SimpleGraph (Fin n)) :
    Serves R (A ⊔ link u v) ↔ Serves (insert v R) A := by
  let P i := ∃ r ∈ insert v R, A.Reachable r i
  have pu : P u := ⟨u,.inr hu,.refl _⟩
  have pv : P v := ⟨v,.inl rfl,.refl _⟩
  constructor
  · intro h i
    obtain ⟨r,hr,he⟩ := h i
    refine (walk_pass P ?_ he).mp ⟨r,.inr hr,.refl _⟩
    intro x y e
    rcases e with e|e
    · exact exists_congr fun z => and_congr Iff.rfl (reach_iff z e)
    · have hm : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
        have : (x=u ∧ y=v) ∨ (y=u ∧ x=v) := e.2
        tauto
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact iff_of_true pu pv
      · exact iff_of_true pv pu
  · intro h i
    obtain ⟨r,hr,he⟩ := h i
    rcases hr with rfl|hr
    · exact ⟨u,hu,((link_edge hne).reachable.mono le_sup_right).trans (he.mono le_sup_left)⟩
    exact ⟨r,hr,he.mono le_sup_left⟩

lemma root_edge {R : Set (Fin n)} (hu : u ∈ R) (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    Z (G ⊔ link u v) R = Z G (insert v R) + Z G R := by
  unfold Z
  rw [branch hne hn]
  have he : (fun A => Serves R (A ⊔ link u v)) = Serves (insert v R) :=
    funext fun A => propext (force_root hu hne A)
  rw [he]

def up (n : ℕ) : Fin n ↪ Fin (n+1) := ⟨Fin.succ,Fin.succ_injective _⟩
def sprout (G : SimpleGraph (Fin n)) (u : Fin n) :=
  G.map (up n) ⊔ link u.succ 0

lemma no_zero (A : SimpleGraph (Fin n)) (i : Fin (n+1)) : ¬(A.map (up n)).Adj i 0 := by
  intro h
  obtain ⟨_,j,_,_,hj⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
  exact j.succ_ne_zero hj

theorem transport (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin (n+1)) → Prop) :
    ways (G.map (up n)) P = ways G (fun A => P (A.map (up n))) := by
  symm
  refine Set.ncard_congr (fun A _ => A.map (up n)) ?_ ?_ ?_
  · intro A h;exact ⟨map_monotone (up n) h.1,h.2⟩
  · exact fun _ _ _ _ he => SimpleGraph.map_injective (up n) he
  · rintro B ⟨hB,hp⟩
    have eq : (B.comap (up n)).map (up n) = B := by
      apply le_antisymm (map_comap_le _ _)
      intro i j e
      obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp (hB e)
      exact SimpleGraph.map_adj_apply.mpr e
    refine ⟨B.comap (up n),⟨?_,?_⟩,eq⟩
    · exact fun _ _ he => SimpleGraph.map_adj_apply.mp (hB he)
    · change P ((B.comap (up n)).map (up n))
      rwa [eq]

theorem branch_sprout (G : SimpleGraph (Fin n)) (u : Fin n)
    (P : SimpleGraph (Fin (n+1)) → Prop) :
    ways (sprout G u) P = ways G (fun A => P (sprout A u)) +
      ways G (fun A => P (A.map (up n))) := by
  unfold sprout
  rw [branch u.succ_ne_zero (no_zero _ _),transport,transport]

lemma total_sprout (G : SimpleGraph (Fin n)) (u : Fin n) :
    2 ^ (sprout G u).edgeSet.ncard = 2 * 2 ^ G.edgeSet.ncard := by
  have h := branch_sprout G u (fun _ => True)
  unfold ways at h
  simp only [and_true,all_count] at h
  omega

def liftRoots (R : Set (Fin n)) : Set (Fin (n+1)) := Fin.succ '' R

private lemma marked (G : SimpleGraph (Fin n)) (R : Set (Fin n)) (i : Fin n) :
    (∃ r ∈ R, G.Reachable r i) ↔
     ∃ r ∈ R, (sprout G u).Reachable r.succ i.succ := by
  refine ⟨fun ⟨r,hr,he⟩ => ⟨r,hr,(reach_map (up n) he).mono le_sup_left⟩,?_⟩
  rintro ⟨r,hr,he⟩
  let π : Fin (n+1) → Fin n := Fin.cases u (fun i => i)
  have aux (x y) (e : (sprout G u).Adj x y) : G.Reachable (π x) (π y) := by
    rcases e with e|e
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp e
      simpa [π,up] using hij.reachable
    · have hm : (x=u.succ ∧ y=0) ∨ (y=u.succ ∧ x=0) := e.2
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [π]
  have pass (x y) (e : (sprout G u).Adj x y) :
      G.Reachable r (π x) ↔ G.Reachable r (π y) :=
    ⟨fun h => h.trans (aux x y e),fun h => h.trans (aux x y e).symm⟩
  exact ⟨r,hr,by simpa [π] using (walk_pass (fun x => G.Reachable r (π x)) pass he).mp (by simp [π])⟩

private lemma oldRoots (G : SimpleGraph (Fin n)) (u : Fin n) (R : Set (Fin n)) :
    Serves (liftRoots R) (sprout G u) ↔ Serves R G := by
  constructor
  · intro h i
    obtain ⟨_,⟨r,hr,rfl⟩,he⟩ := h i.succ
    exact (marked (u:=u) G R i).mpr ⟨r,hr,he⟩
  intro h i
  cases i using Fin.cases with
  | zero =>
    obtain ⟨r,hr,he⟩ := h u
    exact ⟨r.succ,⟨r,hr,rfl⟩,((reach_map (up n) he).mono le_sup_left).trans
      ((link_edge u.succ_ne_zero).reachable.mono le_sup_right)⟩
  | succ i =>
    obtain ⟨r,hr,he⟩ := (marked (u:=u) G R i).mp (h i)
    exact ⟨r.succ,⟨r,hr,rfl⟩,he⟩

private lemma zero_iff (G : SimpleGraph (Fin n)) (i : Fin (n+1))
    (h : (G.map (up n)).Reachable 0 i) : i = 0 := by
  have step (u v) (e : (G.map (up n)).Adj u v) : u = 0 ↔ v = 0 :=
    iff_of_false (fun h => no_zero G _ (h ▸ e.symm)) (fun h => no_zero G _ (h ▸ e))
  exact (walk_pass (· = 0) step h).mp rfl

private lemma onRoots (G : SimpleGraph (Fin n)) (u : Fin n) (R : Set (Fin n)) :
    Serves (insert 0 (liftRoots R)) (sprout G u) ↔ Serves (insert u R) G := by
  have ht : (sprout G u).Reachable u.succ 0 :=
    (link_edge u.succ_ne_zero).reachable.mono le_sup_right
  rw [← oldRoots G u (insert u R)]
  unfold liftRoots
  rw [Set.image_insert_eq]
  constructor
  · intro h i
    obtain ⟨r,hr,he⟩ := h i
    rcases hr with rfl|hr
    · exact ⟨u.succ,.inl rfl,ht.trans he⟩
    exact ⟨r,.inr hr,he⟩
  · intro h i
    obtain ⟨r,hr,he⟩ := h i
    rcases hr with hr|hr
    · exact ⟨0,.inl rfl,ht.symm.trans ((show r=u.succ from hr) ▸ he)⟩
    exact ⟨r,.inr hr,he⟩

private lemma offRoots (G : SimpleGraph (Fin n)) (R : Set (Fin n)) :
    Serves (insert 0 (liftRoots R)) (G.map (up n)) ↔ Serves R G := by
  constructor
  · intro h i
    obtain ⟨r,hr,he⟩ := h i.succ
    rcases hr with hr|⟨v,hv,rfl⟩
    · exact (i.succ_ne_zero (zero_iff G _ ((show r=0 from hr) ▸ he))).elim
    · exact (marked (u:=i) G R i).mpr ⟨v,hv,he.mono le_sup_left⟩
  · intro h i
    cases i using Fin.cases with
    | zero => exact ⟨0,.inl rfl,.refl _⟩
    | succ i =>
      obtain ⟨r,hr,he⟩ := h i
      exact ⟨r.succ,.inr ⟨r,hr,rfl⟩,reach_map (up n) he⟩

theorem old_count (G : SimpleGraph (Fin n)) (u : Fin n) (R : Set (Fin n)) :
    Z (sprout G u) (liftRoots R) = Z G R := by
  have hn (A : SimpleGraph (Fin n)) : ¬Serves (liftRoots R) (A.map (up n)) := by
    intro h
    obtain ⟨_,⟨r,_,rfl⟩,he⟩ := h 0
    exact r.succ_ne_zero (zero_iff A _ he.symm)
  unfold Z
  rw [branch_sprout]
  unfold ways
  simp only [oldRoots,hn,and_false,Set.ofPred_false,Set.ncard_empty,add_zero]

theorem new_count (G : SimpleGraph (Fin n)) (u : Fin n) (R : Set (Fin n)) :
    Z (sprout G u) (insert 0 (liftRoots R)) = Z G (insert u R) + Z G R := by
  unfold Z
  rw [branch_sprout]
  unfold ways
  simp only [onRoots,offRoots]

lemma twice_total (G : SimpleGraph (Fin n)) (huv : u ≠ v) (hn : ¬G.Adj u v) :
    2 ^ (G ⊔ link u v).edgeSet.ncard = 2 * 2 ^ G.edgeSet.ncard := by
  have h := branch huv hn (fun _ => True)
  unfold ways at h
  simp only [and_true,all_count] at h
  omega

#print axioms total_sprout
#print axioms old_count
#print axioms new_count
#print axioms root_edge
end OMA.S_half_connected_spanning_subgraphs.Join.Rails
