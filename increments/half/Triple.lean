import Core

/-! Three-terminal gluing. Connectivity in the union is equivalent to
covering every vertex and crossing each of the three terminal cuts. -/
namespace OMA.S_half_connected_spanning_subgraphs.Triple
open SimpleGraph Join
open scoped Classical
variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b x : Fin k} {c d y : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

structure Frame3 (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin n)
    (a b x : Fin k) (c d y : Fin l) : Prop where
  first : f a = g c
  second : f b = g d
  third : f x = g y
  meet : ∀ i j, f i = g j → (i=a ∧ j=c) ∨ (i=b ∧ j=d) ∨ (i=x ∧ j=y)
  cover : ∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z

def Hits (H : SimpleGraph (Fin k)) (a b x : Fin k) :=
  ∀ i, H.Reachable a i ∨ H.Reachable b i ∨ H.Reachable x i

def Alone (H : SimpleGraph (Fin k)) (a b x : Fin k) :=
  ¬H.Reachable a b ∧ ¬H.Reachable a x

def Meets (H : SimpleGraph (Fin k)) (K : SimpleGraph (Fin l))
    (a b x : Fin k) (c d y : Fin l) :=
  ¬(Alone H a b x ∧ Alone K c d y) ∧
  ¬(Alone H b a x ∧ Alone K d c y) ∧
  ¬(Alone H x a b ∧ Alone K y c d)

private lemma flood (F : Frame3 f g a b x c d y) (hc : (H.map f ⊔ K.map g).Connected)
    (P : Fin k → Prop) (Q : Fin l → Prop)
    (hP : ∀ i j, H.Adj i j → (P i ↔ P j)) (hQ : ∀ i j, K.Adj i j → (Q i ↔ Q j))
    (hs : P a ↔ Q c) (ht : P b ↔ Q d) (hu : P x ↔ Q y) :
    (∀ i j, P i ↔ P j) ∧ ∀ i j, Q i ↔ Q j := by
  let R := fun z => (∃ i, f i = z ∧ P i) ∨ (∃ j, g j = z ∧ Q j)
  have hf (i) : R (f i) ↔ P i := by
    constructor
    · rintro (⟨i',he,h'⟩|⟨j,he,h'⟩)
      · exact f.injective he ▸ h'
      · rcases F.meet i j he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mpr h'
        · exact ht.mpr h'
        · exact hu.mpr h'
    · exact fun hi => Or.inl ⟨i,rfl,hi⟩
  have hg (j) : R (g j) ↔ Q j := by
    constructor
    · rintro (⟨i,he,h'⟩|⟨j',he,h'⟩)
      · rcases F.meet i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mp h'
        · exact ht.mp h'
        · exact hu.mp h'
      · exact g.injective he ▸ h'
    · exact fun hj => Or.inr ⟨j,rfl,hj⟩
  have he : ∀ u v, (H.map f ⊔ K.map g).Adj u v → (R u ↔ R v) := by
    intro u v huv
    rcases (sup_adj _ _ _ _).mp huv with h₁|h₂
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj f H _ _).mp h₁
      exact (hf _).trans ((hP _ _ hij).trans (hf _).symm)
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj g K _ _).mp h₂
      exact (hg _).trans ((hQ _ _ hij).trans (hg _).symm)
  exact ⟨fun i j => (hf i).symm.trans ((propagate hc R he _ _).trans (hf j)),
    fun i j => (hg i).symm.trans ((propagate hc R he _ _).trans (hg j))⟩

private lemma shared (F : Frame3 f g a b x c d y) (hc : (H.map f ⊔ K.map g).Connected) :
    Hits H a b x ∧ Hits K c d y ∧ Meets H K a b x c d y := by
  have h (i j) (e : H.Adj i j) := or_congr (reach_iff a e)
      (or_congr (reach_iff b e) (reach_iff x e))
  have z (i j) (e : K.Adj i j) := or_congr (reach_iff c e)
      (or_congr (reach_iff d e) (reach_iff y e))
  have h₁ := flood F hc (fun i => H.Reachable a i ∨ H.Reachable b i ∨ H.Reachable x i)
    (fun i => K.Reachable c i ∨ K.Reachable d i ∨ K.Reachable y i) h z
    (iff_of_true (.inl (.refl _)) (.inl (.refl _)))
    (iff_of_true (.inr (.inl (.refl _))) (.inr (.inl (.refl _))))
    (iff_of_true (.inr (.inr (.refl _))) (.inr (.inr (.refl _))))
  refine ⟨fun i => (h₁.1 a i).mp (.inl (.refl _)),
    fun i => (h₁.2 c i).mp (.inl (.refl _)),?_,?_,?_⟩
  · rintro ⟨hA,hC⟩
    have q := flood F hc (H.Reachable a) (K.Reachable c) (fun _ _ e => reach_iff _ e)
      (fun _ _ e => reach_iff _ e) (iff_of_true (.refl _) (.refl _))
      (iff_of_false hA.1 hC.1) (iff_of_false hA.2 hC.2)
    exact hA.1 ((q.1 a b).mp (.refl _))
  · rintro ⟨hB,hD⟩
    have q := flood F hc (H.Reachable b) (K.Reachable d) (fun _ _ e => reach_iff _ e)
      (fun _ _ e => reach_iff _ e) (iff_of_false hB.1 hD.1)
      (iff_of_true (.refl _) (.refl _)) (iff_of_false hB.2 hD.2)
    exact hB.1 ((q.1 b a).mp (.refl _))
  · rintro ⟨hX,hY⟩
    have q := flood F hc (H.Reachable x) (K.Reachable y) (fun _ _ e => reach_iff _ e)
      (fun _ _ e => reach_iff _ e) (iff_of_false hX.1 hY.1)
      (iff_of_false hX.2 hY.2) (iff_of_true (.refl _) (.refl _))
    exact hX.1 ((q.1 x a).mp (.refl _))

theorem triple_connected (F : Frame3 f g a b x c d y) :
    (H.map f ⊔ K.map g).Connected ↔
      Hits H a b x ∧ Hits K c d y ∧ Meets H K a b x c d y := by
  refine ⟨shared F,?_⟩
  rintro ⟨hH,hK,ha,hb,hx⟩
  let G := H.map f ⊔ K.map g
  have left {i j} (e : H.Reachable i j) : G.Reachable (f i) (f j) :=
    (reach_map f e).mono le_sup_left
  have right {i j} (e : K.Reachable i j) : G.Reachable (g i) (g j) :=
    (reach_map g e).mono le_sup_right
  have lab : G.Reachable (f a) (f b) ∨ G.Reachable (f a) (f x) := by
    by_contra! hn
    apply ha
    refine ⟨⟨fun h => hn.1 (left h),fun h => hn.2 (left h)⟩,?_,?_⟩
    · exact fun h => hn.1 (by rw [F.first,F.second];exact right h)
    · exact fun h => hn.2 (by rw [F.first,F.third];exact right h)
  have rb : G.Reachable (f a) (f b) := by
    by_contra hn
    have hax := lab.resolve_left hn
    have hnb (e : G.Reachable (f b) (f x)) := hn (hax.trans e.symm)
    apply hb
    refine ⟨⟨fun h => hn (left h.symm),fun h => hnb (left h)⟩,?_,?_⟩
    · exact fun h => hn (by rw [F.first,F.second];exact right h.symm)
    · exact fun h => hnb (by rw [F.second,F.third];exact right h)
  have rx : G.Reachable (f a) (f x) := by
    by_contra hn
    have hnx (e : G.Reachable (f x) (f b)) := hn (rb.trans e.symm)
    apply hx
    refine ⟨⟨fun h => hn (left h.symm),fun h => hnx (left h)⟩,?_,?_⟩
    · exact fun h => hn (by rw [F.first,F.third];exact right h.symm)
    · exact fun h => hnx (by rw [F.third,F.second];exact right h)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f a,?_⟩
  intro i
  rcases F.cover i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rcases hH j with h|h|h
    · exact left h
    · exact rb.trans (left h)
    · exact rx.trans (left h)
  · rcases hK j with h|h|h
    · rw [F.first];exact right h
    · exact rb.trans (by rw [F.second];exact right h)
    · exact rx.trans (by rw [F.third];exact right h)

#print axioms triple_connected
end OMA.S_half_connected_spanning_subgraphs.Triple
