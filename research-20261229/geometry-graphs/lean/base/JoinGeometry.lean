import DegreeBound

/-! Two graphs mapped to one vertex set. Only the two specified
terminals may be common. Connectivity is tested in the two original
graphs and hence does not require an ambient graph traversal. -/
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

structure Frame (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin n) (a b : Fin k) (c d : Fin l) : Prop where
  source : f a = g c
  target : f b = g d
  meet : ∀ i j, f i = g j → (i = a ∧ j = c) ∨ (i = b ∧ j = d)
  cover : ∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z

def touches (H : SimpleGraph (Fin k)) (a b : Fin k) : Prop :=
  ∀ i, H.Reachable a i ∨ H.Reachable b i

lemma propagate {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (p : Fin n → Prop) (hp : ∀ i j, G.Adj i j → (p i ↔ p j))
    (i j : Fin n) : p i ↔ p j := by
  obtain ⟨w⟩ := hc i j
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (hp _ _ he).trans ih

private lemma glue (F : Frame f g a b c d) (hc : (H.map f ⊔ K.map g).Connected)
    (P : Fin k → Prop) (Q : Fin l → Prop)
    (hP : ∀ i j, H.Adj i j → (P i ↔ P j)) (hQ : ∀ i j, K.Adj i j → (Q i ↔ Q j))
    (hs : P a ↔ Q c) (ht : P b ↔ Q d) (h : P a) : (∀ i, P i) ∧ ∀ j, Q j := by
  let R := fun z => (∃ i, f i = z ∧ P i) ∨ (∃ j, g j = z ∧ Q j)
  have hf (i) : R (f i) ↔ P i := by
    constructor
    · rintro (⟨i',he,h'⟩|⟨j,he,h'⟩)
      · exact f.injective he ▸ h'
      · rcases F.meet i j he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mpr h'
        · exact ht.mpr h'
    · exact fun hi => Or.inl ⟨i,rfl,hi⟩
  have hg (j) : R (g j) ↔ Q j := by
    constructor
    · rintro (⟨i,he,h'⟩|⟨j',he,h'⟩)
      · rcases F.meet i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mp h'
        · exact ht.mp h'
      · exact g.injective he ▸ h'
    · exact fun hj => Or.inr ⟨j,rfl,hj⟩
  have he : ∀ u v, (H.map f ⊔ K.map g).Adj u v → (R u ↔ R v) := by
    intro u v huv
    rcases (sup_adj _ _ _ _).mp huv with h₁|h₂
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj f H _ _).mp h₁
      exact (hf _).trans ((hP _ _ hij).trans (hf _).symm)
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj g K _ _).mp h₂
      exact (hg _).trans ((hQ _ _ hij).trans (hg _).symm)
  have hall (z) := (propagate hc R he (f a) z).mp ((hf a).mpr h)
  exact ⟨fun i => (hf i).mp (hall _), fun j => (hg j).mp (hall _)⟩

lemma reach_iff {x y : Fin k} (r : Fin k) (he : H.Adj x y) :
    H.Reachable r x ↔ H.Reachable r y :=
  ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩

lemma reach_map (f : Fin k ↪ Fin n) (h : H.Reachable a b) :
    (H.map f).Reachable (f a) (f b) := by
  let φ : H →g H.map f := ⟨f, fun {_ _} h => SimpleGraph.map_adj_apply.mpr h⟩
  exact h.map φ

theorem joined_connected (F : Frame f g a b c d) :
    (H.map f ⊔ K.map g).Connected ↔
      touches H a b ∧ touches K c d ∧ (H.Reachable a b ∨ K.Reachable c d) := by
  constructor
  · intro hc
    let P i := H.Reachable a i ∨ H.Reachable b i
    let Q j := K.Reachable c j ∨ K.Reachable d j
    have hp : ∀ i j, H.Adj i j → (P i ↔ P j) := fun _ _ e =>
      or_congr (reach_iff a e) (reach_iff b e)
    have hq : ∀ i j, K.Adj i j → (Q i ↔ Q j) := fun _ _ e =>
      or_congr (reach_iff c e) (reach_iff d e)
    have pa : P a := Or.inl (Reachable.refl _)
    have pb : P b := Or.inr (Reachable.refl _)
    have qc : Q c := Or.inl (Reachable.refl _)
    have qd : Q d := Or.inr (Reachable.refl _)
    have hcov := glue F hc P Q hp hq (iff_of_true pa qc) (iff_of_true pb qd) pa
    refine ⟨hcov.1, hcov.2, ?_⟩
    by_contra ho
    obtain ⟨h₁,h₂⟩ := not_or.mp ho
    have ht := glue F hc (H.Reachable a) (K.Reachable c)
      (fun _ _ e => reach_iff a e) (fun _ _ e => reach_iff c e)
      (iff_of_true (Reachable.refl _) (Reachable.refl _)) (iff_of_false h₁ h₂)
      (Reachable.refl _)
    exact h₁ (ht.1 b)
  · rintro ⟨hp,hq,hs⟩
    let G := H.map f ⊔ K.map g
    have he : G.Reachable (f a) (f b) := by
      rcases hs with h | h
      · exact (reach_map f h).mono le_sup_left
      · rw [F.source, F.target]
        exact (reach_map g h).mono le_sup_right
    rw [connected_iff_exists_forall_reachable]
    refine ⟨f a, ?_⟩
    intro z
    rcases F.cover z with ⟨i,rfl⟩|⟨j,rfl⟩
    · rcases hp i with hi|hi
      · exact (reach_map f hi).mono le_sup_left
      · exact he.trans ((reach_map f hi).mono le_sup_left)
    · rcases hq j with hj|hj
      · rw [F.source]
        exact (reach_map g hj).mono le_sup_right
      · refine he.trans ?_
        rw [F.target]
        exact (reach_map g hj).mono le_sup_right

theorem frame_disjoint (F : Frame f g a b c d) (H : SimpleGraph (Fin k))
    (hn : ¬K.Adj c d) : Disjoint (H.map f) (K.map g) := by
  rw [disjoint_iff_inf_le]
  intro x y he
  obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj f H x y).mp he.1
  obtain ⟨u,v,huv,hu,hv⟩ := (SimpleGraph.map_adj g K _ _).mp he.2
  rcases F.meet i u hu.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases F.meet j v hv.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hij.ne rfl).elim
  · exact (hn huv).elim
  · exact (hn huv.symm).elim
  · exact (hij.ne rfl).elim

#print axioms joined_connected
#print axioms frame_disjoint

end OMA.S_half_connected_spanning_subgraphs.Join
