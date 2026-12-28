import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Core definitions from OMA (cenyejinxi). Counting lemmas adapted from the
earlier half-connected graph modules DegreeBound, JoinGeometry,
JoinCounting, JoinLink and JoinSplit by Liuning Peng (AI-assisted). -/

open SimpleGraph
open scoped Classical

namespace OMA.S_half_connected_spanning_subgraphs

noncomputable def connectingCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard

def IsHalfConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 * connectingCount G = 2 ^ G.edgeSet.ncard

variable {n : ℕ} {G H K H' K' : SimpleGraph (Fin n)} {r i j : Fin n}

theorem all_count (G : SimpleGraph (Fin n)) :
    {K : SimpleGraph (Fin n) | K ≤ G}.ncard = 2 ^ G.edgeSet.ncard := by
  rw [← Set.ncard_powerset G.edgeSet]
  apply Set.ncard_congr (fun K _ => K.edgeSet)
  · exact fun _ h => edgeSet_mono h
  · exact fun _ _ _ _ h => edgeSet_injective h
  · intro S h
    have hs : S ⊆ G.edgeSet := h
    have he : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ext fun _ =>
        ⟨fun ha => ha.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hs ha)⟩⟩
    refine ⟨fromEdgeSet S, ?_, he⟩
    exact edgeSet_subset_edgeSet.mp (he.symm ▸ hs : (fromEdgeSet S).edgeSet ⊆ G.edgeSet)

end OMA.S_half_connected_spanning_subgraphs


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

open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {a b : Fin k} {c d : Fin l}
variable {H A : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}
variable {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}

def link (a b : Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun x y => x = a ∧ y = b

lemma link_edge (h : a ≠ b) : (link a b).Adj a b :=
  ⟨h,Or.inl ⟨rfl,rfl⟩⟩

lemma avoid (h : ¬H.Adj a b) : Disjoint (link a b) H := by
  rw [disjoint_iff_inf_le]
  intro i j he
  have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := he.1.2
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h he.2).elim
  · exact (h he.2.symm).elim

lemma forget (h : A ≤ H ⊔ link a b) (hn : ¬A.Adj a b) : A ≤ H := by
  have hd := avoid hn
  calc
    A = (H ⊔ link a b) ⊓ A := (inf_eq_right.mpr h).symm
    _ ≤ H := by rw [inf_sup_right,hd.eq_bot,sup_bot_eq]; exact inf_le_left

lemma with_link (A : SimpleGraph (Fin k)) (h : a ≠ b) :
    (A ⊔ link a b).Connected ↔ touches A a b := by
  constructor
  · intro hc
    let P := fun i => A.Reachable a i ∨ A.Reachable b i
    have pa : P a := Or.inl (Reachable.refl _)
    have pb : P b := Or.inr (Reachable.refl _)
    have hs (i j) (he : (A ⊔ link a b).Adj i j) : P i ↔ P j := by
      rcases (sup_adj _ _ _ _).mp he with he|he
      · exact or_congr (reach_iff a he) (reach_iff b he)
      · have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := he.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact iff_of_true pa pb
        · exact iff_of_true pb pa
    exact fun i => (propagate hc P hs a i).mp pa
  · intro ht
    rw [connected_iff_exists_forall_reachable]
    refine ⟨a, fun i => ?_⟩
    rcases ht i with h'|h'
    · exact h'.mono le_sup_left
    · exact ((link_edge h).reachable.mono le_sup_right).trans (h'.mono le_sup_left)

theorem more_links (h : a ≠ b) (hn : ¬H.Adj a b) :
    connectingCount (H ⊔ link a b) = (wired H a b).ncard + connectingCount H := by
  let C := {G : SimpleGraph (Fin k) | G ≤ H ∧ G.Connected}
  let D := {G : SimpleGraph (Fin k) | G ≤ H ⊔ link a b ∧ G.Connected}
  have hsub : C ⊆ D := fun _ hg => ⟨hg.1.trans le_sup_left,hg.2⟩
  have he : (wired H a b).ncard = (D \ C).ncard := by
    refine Set.ncard_congr (fun A _ => A ⊔ link a b) ?_ ?_ ?_
    · rintro G ⟨hG,ht⟩
      refine ⟨⟨sup_le_sup hG le_rfl, (with_link G h).mpr ht⟩, ?_⟩
      intro hh
      exact hn (hh.1 (Or.inr (link_edge h)))
    · intro A B hA hB he
      have ht := congrArg (fun G => G ⊓ H) he
      rwa [inf_sup_right, inf_sup_right, (avoid hn).eq_bot, sup_bot_eq, sup_bot_eq,
        inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at ht
    · rintro G ⟨⟨hG,hc⟩,hno⟩
      have hab : G.Adj a b := by
        by_contra he
        exact hno ⟨forget hG he,hc⟩
      have hl : link a b ≤ G := by
        intro i j e
        have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      have he : (G ⊓ H) ⊔ link a b = G := by
        calc
          _ = (G ⊓ H) ⊔ (G ⊓ link a b) := by rw [inf_eq_right.mpr hl]
          _ = G := by rw [← inf_sup_left,inf_eq_left.mpr hG]
      refine ⟨G ⊓ H,⟨inf_le_right,(with_link _ h).mp ?_⟩,he⟩
      rwa [he]
  rw [he]
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub).symm

theorem split_links (H : SimpleGraph (Fin k)) (a b : Fin k) :
    splitSet (H ⊔ link a b) a b = splitSet H a b := by
  ext A
  constructor
  · rintro ⟨⟨hA,hw⟩,hr⟩
    exact ⟨⟨forget hA (fun he => hr he.reachable),hw⟩,hr⟩
  · rintro ⟨⟨hA,hw⟩,hr⟩
    exact ⟨⟨hA.trans le_sup_left,hw⟩,hr⟩

end OMA.S_half_connected_spanning_subgraphs.Join

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

private lemma map_link (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n) (a b : Fin k) :
    (H ⊔ link a b).map f = H.map f ⊔ link (f a) (f b) := by
  ext i j
  rw [SimpleGraph.map_adj f,sup_adj,SimpleGraph.map_adj f]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    rcases (sup_adj _ _ _ _).mp h with e|e
    · exact Or.inl ⟨x,y,e,rfl,rfl⟩
    · refine Or.inr ⟨f.injective.ne e.ne,?_⟩
      have hm : (x = a ∧ y = b) ∨ (y = a ∧ x = b) := e.2
      exact hm.imp (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
        (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
  · rintro (⟨x,y,e,rfl,rfl⟩|e)
    · exact ⟨x,y,Or.inl e,rfl,rfl⟩
    · have hm : (i = f a ∧ j = f b) ∨ (j = f a ∧ i = f b) := e.2
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨a,b,Or.inr (link_edge (fun h => e.ne (congrArg f h))),rfl,rfl⟩
      · exact ⟨b,a,Or.inr (link_edge (fun h => e.ne (congrArg f h.symm))).symm,rfl,rfl⟩

private lemma plus_wired (h : a ≠ b) (hn : ¬H.Adj a b) :
    (wired (H ⊔ link a b) a b).ncard = 2 * (wired H a b).ncard := by
  have hs := split_plus_connected (H ⊔ link a b) a b
  rw [split_links, more_links h hn] at hs
  have := split_plus_connected H a b
  omega

private lemma split_product_free (F : Frame f g a b c d) (h : a ≠ b)
    (hH : ¬H.Adj a b) (hK : ¬K.Adj c d) :
    (splitSet (H.map f ⊔ K.map g) (f a) (f b)).ncard =
      (splitSet H a b).ncard * (splitSet K c d).ncard := by
  have hg : ¬ (H.map f ⊔ K.map g).Adj (f a) (f b) := by
    rw [sup_adj, SimpleGraph.map_adj_apply,F.source,F.target, SimpleGraph.map_adj_apply]
    exact not_or.mpr ⟨hH,hK⟩
  have hi := joined_counts F (frame_disjoint F H hK)
  have hj := joined_counts F (frame_disjoint F (H ⊔ link a b) hK)
  rw [map_link, sup_right_comm, more_links (f.injective.ne h) hg, split_links,
    plus_wired h hH,mul_assoc] at hj
  have hs := split_plus_connected (H.map f ⊔ K.map g) (f a) (f b)
  omega

theorem split_product (F : Frame f g a b c d) (h : a ≠ b) (hK : ¬K.Adj c d) :
    (splitSet (H.map f ⊔ K.map g) (f a) (f b)).ncard =
      (splitSet H a b).ncard * (splitSet K c d).ncard := by
  by_cases hH : H.Adj a b
  · let A := H ⊓ (link a b)ᶜ
    have ha : ¬ A.Adj a b := fun he => he.2.2 (link_edge h)
    have hl : link a b ≤ H := by
      intro i j e
      have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hH
      · exact hH.symm
    have he : H = A ⊔ link a b := by
      unfold A
      rw [sup_inf_right, sup_eq_left.mpr hl]
      simp
    rw [he,map_link,sup_right_comm,split_links,split_links]
    exact split_product_free F h ha hK
  · exact split_product_free F h hH hK

#print axioms split_product

end OMA.S_half_connected_spanning_subgraphs.Join
