import ReverseFamily

/-! A separation in a disconnected state is witnessed by a bond
of the full graph. Root the labels to count each bond only once. -/
noncomputable section
open SimpleGraph Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {X F : Edges n} {s t : Fin n} {A S : Set (Fin n)}

theorem extend_sep (hc : (g F).Connected) (hx : X ⊆ F)
    (h : ¬(g X).Reachable s t) : ∃ Y, X ⊆ Y ∧ Y ⊆ F ∧ sep s t Y := by
  let L := {Y ∈ F.powerset | X ⊆ Y ∧ ¬(g Y).Reachable s t}
  have hx' : X ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hx,Subset.rfl,h⟩
  obtain ⟨Y,hY,hmax⟩ := exists_max_image L Finset.card ⟨X,hx'⟩
  obtain ⟨hyf,hxy,hn⟩ := mem_filter.mp hY
  have force (i j : Fin n) (ha : (g F).Adj i j) (hh : ¬(g (insert s(i,j) Y)).Reachable s t) :
      (g Y).Adj i j := by
    have hm : insert s(i,j) Y ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (adj_iff.mp ha).1
        (mem_powerset.mp hyf)),hxy.trans (subset_insert _ _),hh⟩
    apply adj_iff.mpr
    refine ⟨?_,ha.ne⟩
    by_contra he
    have hh' := hmax _ hm
    rw [card_insert_of_notMem he] at hh'
    omega
  have closed (i j : Fin n) (ha : (g F).Adj i j)
      (hi : i ∈ side s (g Y) ∪ side t (g Y)) : j ∈ side s (g Y) ∪ side t (g Y) := by
    by_contra hj
    obtain ⟨hjs,hjt⟩ := not_or.mp hj
    have hij : (g Y).Adj i j := by
      apply force i j ha
      rcases hi with hi|hi
      · have ht : i ∉ side t (g Y) := fun h' =>
          hn ((show (g Y).Reachable s i from hi).trans (show (g Y).Reachable t i from h').symm)
        exact fun r => hn ((show (g Y).Reachable t s from
          ((after_one (side_ok Y t) (iff_of_false ht hjt)).reach r).mpr (side_self _ _)).symm)
      have hs : i ∉ side s (g Y) := fun h' =>
        hn ((show (g Y).Reachable s i from h').trans (show (g Y).Reachable t i from hi).symm)
      exact fun r => hn (((after_one (side_ok Y s) (iff_of_false hs hjs)).reach r).mp
        (side_self _ _))
    exact hj (((side_ok Y s).join (side_ok Y t)) _ _ hij |>.mp hi)
  have hu : stable F (side s (g Y) ∪ side t (g Y)) :=
    fun i j ha => ⟨closed i j ha,closed j i ha.symm⟩
  exact ⟨Y,hxy,mem_powerset.mp hyf,
    fun v => (hu.reach (hc s v)).mp (Or.inl (side_self Y s)),hn⟩

def misses (s : Fin n) (A : Set (Fin n)) (X : Edges n) :=
  ∃ t ∈ A, ¬(g X).Reachable s t

def marked (F : Edges n) (s : Fin n) (A : Set (Fin n)) :=
  {S : Set (Fin n) | s ∈ S ∧ (∃ t ∈ A, t ∉ S) ∧ (regions (avoid F S)).card = 2}.toFinset

lemma mem_marked : S ∈ marked F s A ↔
    s ∈ S ∧ (∃ t ∈ A, t ∉ S) ∧ (regions (avoid F S)).card = 2 := by simp [marked]

lemma sep_count (h : sep s t X) : (regions X).card = 2 := by
  have he := (two_regions s X).mpr ⟨fun hc => h.2 (hc s t),t,h.1⟩
  unfold components at he
  norm_num at he
  omega

lemma has_bond (hc : (g F).Connected) (hx : X ⊆ F) (h : misses s A X) :
    ∃ S ∈ marked F s A, X ⊆ avoid F S := by
  obtain ⟨t,ht,hn⟩ := h
  obtain ⟨Y,hxy,hy,hsep⟩ := extend_sep hc hx hn
  have hu := keep (side_ok Y s) hy
  refine ⟨side s (g Y),mem_marked.mpr ⟨side_self _ _,⟨t,ht,hsep.2⟩,?_⟩,hxy.trans hu⟩
  exact sep_count (s := s) (t := t) ⟨touches_mono (grow hu) hsep.1,
    fun r => hsep.2 (((avoid_ok _ _).reach r).mp (side_self _ _))⟩

lemma missed_of_bond (hs : S ∈ marked F s A) (hx : X ⊆ avoid F S) : misses s A X := by
  obtain ⟨hi,⟨t,ht,hj⟩,_⟩ := mem_marked.mp hs
  exact ⟨t,ht,fun r => hj (((stable_of_subset (avoid_ok _ _) hx).reach r).mp hi)⟩

#print axioms extend_sep
#print axioms has_bond
end OMA.S_half_connected_spanning_subgraphs.CutFlower
