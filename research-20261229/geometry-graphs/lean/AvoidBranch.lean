import BlockWidth

/-! If a block can be bypassed, clearing only incident edges turns a
connected state into a two-component state with the terminals together.
Two open arms to distinct blocks guarantee such a bypass. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {W X : Edges n} {P Q : Set (Fin n)} {s t i j v w : Fin n}

def remSide (s : Fin n) (X : Edges n) (P : Set (Fin n)) :=
  side s (g (avoid X P))

def together (s t : Fin n) (X : Edges n) :=
  two s (g X) ∧ (g X).Reachable s t

lemma rem_out (X : Edges n) (hs : s ∉ P) :
    Disjoint (remSide s X P) P :=
  Set.disjoint_left.mpr fun i hi => bypass.dest (X := X) (t := i) hi hs

lemma rem_reach (ht : t ∈ remSide s X P) :
    (g (avoid X (remSide s X P))).Reachable s t := by
  have sub : avoid X P ⊆ avoid X (remSide s X P) :=
    keep (side_ok (avoid X P) s) (avoid_sub _ _)
  exact Reachable.mono (grow sub) ht

lemma rem_keep (X : Edges n) (s : Fin n) (P : Set (Fin n)) :
    avoid X P ⊆ avoid X (remSide s X P) :=
  keep (side_ok (avoid X P) s) (avoid_sub _ _)

lemma other_side (hc : (g X).Connected) (hw : W ⊆ X) (hs : s ∉ side v (g W)) :
    ∀ j, j ∉ remSide s X (side v (g W)) →
      (g (avoid X (remSide s X (side v (g W))))).Reachable v j := by
  let P := side v (g W)
  let Q := remSide s X P
  let Y := avoid X Q
  have hd : Disjoint Q P := rem_out X hs
  have hwy : W ⊆ Y := (keep (side_ok W v) hw).trans (rem_keep X s P)
  let F := fun j => j ∉ Q → (g Y).Reachable v j
  have step (i j : Fin n) (h : (g X).Adj i j) (fi : F i) : F j := by
    intro hj
    by_cases hi : i ∈ Q
    · have hin := Set.disjoint_left.mp hd hi
      by_cases hjp : j ∈ P
      · exact Reachable.mono (grow hwy) hjp
      have ha : (g (avoid X P)).Adj i j := avoid_adj.mpr ⟨h,iff_of_false hin hjp⟩
      exact (hj ((show (g (avoid X P)).Reachable s i from hi).trans ha.reachable)).elim
    exact (fi hi).trans (avoid_adj.mpr ⟨h,iff_of_false hi hj⟩).reachable
  exact fun j => (propagate hc F (fun i j h => ⟨step i j h,step j i h.symm⟩) s j).mp
    (fun h => (h (side_self _ _)).elim)

theorem isolate (hc : (g X).Connected) (hw : W ⊆ X) (hs : s ∉ side v (g W))
    (h : bypass (side v (g W)) s t X) :
    ∃ Y ⊆ X, avoid X (side v (g W)) ⊆ Y ∧ together s t Y := by
  let P := side v (g W)
  let Q := remSide s X P
  let Y := avoid X Q
  have hsq : s ∈ Q := side_self _ _
  have hnv : v ∉ Q := fun h => Set.disjoint_left.mp (rem_out X hs) h (side_self _ _)
  refine ⟨Y,avoid_sub _ _,rem_keep X s P,⟨?_,v,?_⟩,rem_reach h⟩
  · intro hY
    exact hnv (((avoid_ok X Q).reach (hY s v)).mp hsq)
  · intro j
    by_cases hj : j ∈ Q
    · exact Or.inl (rem_reach hj)
    exact Or.inr (other_side hc hw hs _ hj)

lemma weaken_avoid (h : P ⊆ Q) (hj : j ∉ Q) (hr : (g (avoid X Q)).Reachable i j) :
    (g (avoid X P)).Reachable i j := by
  let F := fun a => a ∉ Q → (g (avoid X P)).Reachable i a
  have step (a b : Fin n) (he : (g (avoid X Q)).Adj a b) (ha : F a) : F b := by
    intro hb
    obtain ⟨e,hq⟩ := avoid_adj.mp he
    have hn : a ∉ Q := fun h => hb (hq.mp h)
    have ha' : (g (avoid X P)).Adj a b :=
      avoid_adj.mpr ⟨e,iff_of_false (fun x => hn (h x)) (fun x => hb (h x))⟩
    exact (ha hn).trans ha'.reachable
  exact (reach_prop F (fun a b he => ⟨step a b he,step b a he.symm⟩) hr).mp
    (fun _ => Reachable.refl _) hj

lemma arm_reach (hw : W ⊆ X) (hi : i ∈ side s (g W)) (he : (g X).Adj i w)
    (hs : s ∉ side v (g W)) (hn : w ∉ side v (g W)) :
    side w (g W) ⊆ remSide s X (side v (g W)) := by
  let P := side v (g W)
  have hy := grow (keep (side_ok W v) hw)
  have hni : i ∉ P := fun h => hs (((side_ok W v).reach (i := s) (j := i) hi).mpr h)
  have had := avoid_adj.mpr ⟨he,iff_of_false hni hn⟩
  exact fun a ha => ((Reachable.mono hy hi).trans had.reachable).trans (Reachable.mono hy ha)

theorem two_arms (hc : (g X).Connected) (hw : W ⊆ X)
    (hi : i ∈ side s (g W)) (hj : j ∈ side s (g W))
    (he : (g X).Adj i v) (hf : (g X).Adj j w)
    (hs : s ∉ side v (g W)) (hs' : s ∉ side w (g W))
    (hn : w ∉ side v (g W)) (t : Fin n) :
    bypass (side v (g W)) s t X ∨ bypass (side w (g W)) s t X := by
  by_cases h : t ∈ remSide s X (side v (g W))
  · exact Or.inl h
  have sub := arm_reach hw hj hf hs hn
  have ha := weaken_avoid sub h (other_side hc hw hs t h)
  have hx : v ∉ side w (g W) := fun h => hn (Reachable.symm h)
  have hb := arm_reach hw hi he hs' hx (side_self _ _)
  exact Or.inr ((show (g (avoid X (side w (g W)))).Reachable s v from hb).trans ha)

#print axioms isolate
#print axioms two_arms
end OMA.S_half_connected_spanning_subgraphs.CutFlower
