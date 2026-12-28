import JoinGeometry

/-! An exact composition rule for the upstream cardinality. -/
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

def wired (H : SimpleGraph (Fin k)) (a b : Fin k) : Set (SimpleGraph (Fin k)) :=
  {A | A ≤ H ∧ touches A a b}

def splitSet (H : SimpleGraph (Fin k)) (a b : Fin k) : Set (SimpleGraph (Fin k)) :=
  {A | A ∈ wired H a b ∧ ¬A.Reachable a b}

private lemma restrict_map (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (G : SimpleGraph (Fin n)) :
    (H ⊓ G.comap f).map f = H.map f ⊓ G := by
  ext x y
  rw [SimpleGraph.map_adj f, inf_adj, SimpleGraph.map_adj f]
  constructor
  · rintro ⟨i,j,he,rfl,rfl⟩
    exact ⟨⟨i,j,he.1,rfl,rfl⟩,he.2⟩
  · rintro ⟨⟨i,j,he,rfl,rfl⟩,hg⟩
    exact ⟨i,j,⟨he,hg⟩,rfl,rfl⟩

private lemma count_pairs (hd : Disjoint (H.map f) (K.map g))
    (P : SimpleGraph (Fin n) → Prop) :
    {G | G ≤ H.map f ⊔ K.map g ∧ P G}.ncard =
    {z : SimpleGraph (Fin k) × SimpleGraph (Fin l) |
      z.1 ≤ H ∧ z.2 ≤ K ∧ P (z.1.map f ⊔ z.2.map g)}.ncard := by
  symm
  refine Set.ncard_congr (fun z _ => z.1.map f ⊔ z.2.map g) ?_ ?_ ?_
  · rintro ⟨A,B⟩ ⟨hA,hB,hp⟩
    exact ⟨sup_le_sup (map_monotone f hA) (map_monotone g hB),hp⟩
  · rintro ⟨A,B⟩ ⟨C,D⟩ ⟨hA,hB,_⟩ ⟨hC,hD,_⟩ he
    change A.map f ⊔ B.map g = C.map f ⊔ D.map g at he
    have h₁ := congrArg (fun G => G ⊓ H.map f) he
    have h₂ := congrArg (fun G => G ⊓ K.map g) he
    rw [inf_sup_right, (hd.symm.mono_left (map_monotone g hB)).eq_bot,
      inf_eq_left.mpr (map_monotone f hA), sup_bot_eq, inf_sup_right,
      (hd.symm.mono_left (map_monotone g hD)).eq_bot,
      inf_eq_left.mpr (map_monotone f hC),sup_bot_eq] at h₁
    rw [inf_sup_right, (hd.mono_left (map_monotone f hA)).eq_bot,
      inf_eq_left.mpr (map_monotone g hB),bot_sup_eq, inf_sup_right,
      (hd.mono_left (map_monotone f hC)).eq_bot,
      inf_eq_left.mpr (map_monotone g hD),bot_sup_eq] at h₂
    exact Prod.ext (SimpleGraph.map_injective f h₁) (SimpleGraph.map_injective g h₂)
  · rintro G ⟨hG,hp⟩
    have he : (H ⊓ G.comap f).map f ⊔ (K ⊓ G.comap g).map g = G := by
      rw [restrict_map, restrict_map, ← inf_sup_right, inf_eq_right.mpr hG]
    exact ⟨(H ⊓ G.comap f, K ⊓ G.comap g), ⟨inf_le_left, inf_le_left,
      show P ((H ⊓ G.comap f).map f ⊔ (K ⊓ G.comap g).map g) by rw [he]; exact hp⟩, he⟩

theorem joined_total (hd : Disjoint (H.map f) (K.map g)) :
    2 ^ (H.map f ⊔ K.map g).edgeSet.ncard =
      2 ^ H.edgeSet.ncard * 2 ^ K.edgeSet.ncard := by
  have ht := count_pairs hd (fun _ => True)
  simp only [and_true] at ht
  rw [← all_count, ← all_count, ← all_count, ← Set.ncard_prod]
  exact ht

theorem joined_counts (F : Frame f g a b c d) (hd : Disjoint (H.map f) (K.map g)) :
    connectingCount (H.map f ⊔ K.map g) +
      (splitSet H a b).ncard * (splitSet K c d).ncard =
      (wired H a b).ncard * (wired K c d).ncard := by
  let W := wired H a b ×ˢ wired K c d
  let B := splitSet H a b ×ˢ splitSet K c d
  have sub : B ⊆ W := fun _ h => ⟨h.1.1,h.2.1⟩
  have he : connectingCount (H.map f ⊔ K.map g) = (W \ B).ncard := by
    unfold connectingCount
    rw [count_pairs hd (fun G => G.Connected)]
    apply congrArg Set.ncard
    apply Set.ext
    rintro ⟨A,C⟩
    change (A ≤ H ∧ C ≤ K ∧ (A.map f ⊔ C.map g).Connected) ↔
      ((A ∈ wired H a b ∧ C ∈ wired K c d) ∧ ¬(A ∈ splitSet H a b ∧ C ∈ splitSet K c d))
    rw [joined_connected F]
    constructor
    · rintro ⟨hA,hC,ha,hc,h⟩
      exact ⟨⟨⟨hA,ha⟩,⟨hC,hc⟩⟩,fun hp => h.elim hp.1.2 hp.2.2⟩
    · rintro ⟨⟨hA,hC⟩,h⟩
      refine ⟨hA.1,hC.1,hA.2,hC.2,?_⟩
      by_contra ho
      exact h ⟨⟨hA,(not_or.mp ho).1⟩,⟨hC,(not_or.mp ho).2⟩⟩
  rw [he, ← Set.ncard_prod, ← Set.ncard_prod]
  exact Set.ncard_sdiff_add_ncard_of_subset sub

theorem split_plus_connected (H : SimpleGraph (Fin k)) (a b : Fin k) :
    (splitSet H a b).ncard + connectingCount H = (wired H a b).ncard := by
  let C := {A : SimpleGraph (Fin k) | A ≤ H ∧ A.Connected}
  have hs : C ⊆ wired H a b := fun _ h => ⟨h.1, fun i => Or.inl (h.2 a i)⟩
  have he : splitSet H a b = wired H a b \ C := by
    apply Set.ext
    intro A
    constructor
    · exact fun h => ⟨h.1,fun hc => h.2 (hc.2 a b)⟩
    · rintro ⟨hw,hc⟩
      refine ⟨hw,fun he => hc ⟨hw.1,?_⟩⟩
      rw [connected_iff_exists_forall_reachable]
      exact ⟨a,fun i => (hw.2 i).elim id (fun h => he.trans h)⟩
  rw [he]
  exact Set.ncard_sdiff_add_ncard_of_subset hs

#print axioms joined_total
#print axioms joined_counts
#print axioms split_plus_connected

end OMA.S_half_connected_spanning_subgraphs.Join
