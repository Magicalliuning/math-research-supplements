import HighRows

/-! Independent vertices whose deletion leaves a connected complement.
The spanning graph outside the deleted set keeps the original vertex type. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A R U : Finset (Fin n)}

def rest (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∉ R ∧ j ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Joined (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  ∀ x ∉ R, ∀ y ∉ R, (rest G R).Reachable x y

def Cap (G : SimpleGraph (Fin n)) (r : ℕ) :=
  ∀ R, Stable G R → Joined G R → R.card ≤ r

lemma rest_anti (G : SimpleGraph (Fin n)) (h : R ⊆ A) : rest G A ≤ rest G R :=
  fun _ _ e => ⟨e.1,fun hi => e.2.1 (h hi),fun hj => e.2.2 (h hj)⟩

lemma restricted (h : Stable G A) (hs : R ⊆ A) : Stable G R :=
  fun x hx y hy => h x (hs hx) y (hs hy)

lemma avoid (h : Stable G A) {x y : Fin n} (hx : x ∈ A) (he : G.Adj x y) : y ∉ A :=
  fun hy => h x hx y hy he

theorem recover (hg : G.Connected)
    (h : ∀ x ∈ R, ∀ y z, G.Adj x y → G.Adj x z → (rest G R).Reachable y z) : Joined G R := by
  intro u hu v hv
  let F := rest G R
  let P := fun x => F.Reachable u x ∨ ∃ y, F.Reachable u y ∧ G.Adj y x ∧ y∉R
  have outside (x) (hx : x ∉ R) (hp : P x) : F.Reachable u x := by
    rcases hp with hp|⟨y,hy,e,hn⟩
    · exact hp
    exact hy.trans (Adj.reachable (show F.Adj y x from ⟨e,hn,hx⟩))
  have step (x y) (e : G.Adj x y) (hp : P x) : P y := by
    by_cases hx : x ∈ R
    · rcases hp with hh|⟨z,hz,ez,_⟩
      · have h0 := (stable_reach F (fun i => i∉R)
          (fun _ _ he => iff_of_true he.2.1 he.2.2) hh).mp hu
        exact (h0 hx).elim
      exact .inl (hz.trans (h x hx z y ez.symm e))
    exact .inr ⟨x,outside x hx hp,e,hx⟩
  exact outside v hv ((stable_reach G P
    (fun i j he => ⟨step i j he,step j i he.symm⟩) (hg u v)).mp (.inl (Reachable.refl u)))

lemma joined_down (hg : G.Connected) (h : Stable G A) (ha : Joined G A) (hs : R ⊆ A) :
    Joined G R := by
  apply recover hg
  exact fun _ hx _ _ he hf => (ha _ (avoid h (hs hx) he) _ (avoid h (hs hx) hf)).mono
    (rest_anti G hs)

def Spread (G : SimpleGraph (Fin n)) (A R U : Finset (Fin n)) :=
  (∀ x ∈ U, x ∉ A) ∧
  ∀ x ∈ U, ∀ y ∈ U, (rest G R).Reachable x y → x=y

lemma spread_stable (hu : Spread G A R U) (h : R ⊆ A) : Stable G U := by
  intro x hx y hy e
  exact e.ne (hu.2 x hx y hy (Adj.reachable (show (rest G R).Adj x y from
    ⟨e,fun hh => hu.1 _ hx (h hh),fun hh => hu.1 _ hy (h hh)⟩)))

lemma add_rep (h : Spread G A R U) {x : Fin n} (hx : x ∉ A)
    (he : ∀ y ∈ U, ¬(rest G R).Reachable x y) :
    Spread G A R (insert x U) ∧ (insert x U).card=U.card+1 := by
  have hn : x∉U := fun hy => he _ hy (Reachable.refl x)
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem hn⟩
  · exact fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ hx) (h.1 i)
  intro i hi j hj hh
  rcases mem_insert.mp hi with e|hi' <;> rcases mem_insert.mp hj with f|hj'
  · exact e.trans f.symm
  · exact (he j hj' (e ▸ hh)).elim
  · exact (he i hi' (f ▸ hh.symm)).elim
  exact h.2 i hi' j hj' hh

#print axioms recover
#print axioms joined_down
#print axioms spread_stable
end OMA.S_half_connected_spanning_subgraphs.Retain
