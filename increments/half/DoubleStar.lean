import SingleStar
import PivotRecursion

namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Join Phase NoSelfNesting
open scoped Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {S U V : Finset (Fin n)}

def twins (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := Phase.pair G S S

def shifted (n : ℕ) : Finset (Fin n) ↪ Finset (Fin (n+1)) :=
  ⟨Phase.push,Finset.map_injective (Fin.succEmb n)⟩

lemma pushed_subsets (S : Finset (Fin n)) :
    (Phase.push S).powerset=S.powerset.map (shifted n) := by
  apply eq_of_subset_of_card_le
  · intro W hW
    let V := S.filter (fun i => i.succ∈W)
    refine mem_map.mpr ⟨V,mem_powerset.mpr (filter_subset _ _),?_⟩
    change Phase.push V=W
    ext j
    induction j using Fin.cases with
    | zero =>
      exact iff_of_false (push_zero _) (fun h => push_zero _ ((mem_powerset.mp hW) h))
    | succ j =>
      rw [push_mem,show V=S.filter (fun i => i.succ∈W) from rfl,mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(push_mem S j).mp ((mem_powerset.mp hW) h),h⟩⟩
  rw [card_map,card_powerset,card_powerset,Phase.push,card_map]

noncomputable def closed (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :=
  ways G (fun H => (spoke (spoke H U) (Phase.push V)).Connected)

noncomputable def opened (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :=
  ways G (fun H => (Phase.pair H V U).Connected)

theorem twin_sum (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    connectingCount (twins G S) =
      ∑ V∈S.powerset, ∑ U∈S.powerset, (closed G V U+opened G V U) := by
  rw [twins,Phase.pair,single_count,sum_powerset_insert (push_zero S),pushed_subsets,
    sum_map,sum_map,← sum_add_distrib]
  apply sum_congr rfl
  intro V _
  rw [win,win,star_sum,star_sum,sum_add_distrib]
  rfl

theorem twin_total (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2^(twins G S).edgeSet.ncard = 2^(S.card+1) * 2^(spoke G S).edgeSet.ncard := by
  rw [twins,Phase.pair,star_total,card_insert_of_notMem (push_zero _),Phase.push,card_map]

lemma first_wins (h : (spoke H U).Connected) (V : Finset (Fin n)) :
    (Phase.pair H V U).Connected :=
  extend_connected h ⟨0,mem_insert_self _ _⟩

lemma other_wins (h : (spoke H V).Connected) (U : Finset (Fin n)) :
    (Phase.pair H V U).Connected := by
  rw [Phase.pair,spoke_iff]
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨0,mem_insert_self _ _,.refl _⟩
  | succ i =>
    obtain ⟨j,hj,hr⟩ := (spoke_iff _ _).mp h i
    exact ⟨j.succ,mem_insert_of_mem ((push_mem _ _).mpr hj),lift_reach U hr⟩

lemma open_floor (a : Fin n) (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :
    win G U + (if U=∅ then win G V else 0) ≤ opened G V U := by
  by_cases h : U=∅
  · subst U
    rw [if_pos rfl,blank a,zero_add]
    exact Set.ncard_le_ncard (fun _ hh => ⟨hh.1,other_wins hh.2 ∅⟩)
  rw [if_neg h,add_zero]
  exact Set.ncard_le_ncard (fun _ hh => ⟨hh.1,first_wins hh.2 V⟩)

lemma closed_floor (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :
    (if V=∅ then 0 else win G U) ≤ closed G V U := by
  split
  · exact Nat.zero_le _
  rename_i hv
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hv
  have hs : (Phase.push V).Nonempty := ⟨j.succ,(push_mem _ _).mpr hj⟩
  exact Set.ncard_le_ncard (fun _ hh => ⟨hh.1,extend_connected hh.2 hs⟩)

lemma extra (hg : (spoke G S).Connected) {x y : Fin n}
    (hx : x∈S) (hy : y∈S) (he : x≠y) :
    win G {x} < opened G S {x} := by
  obtain ⟨F,hF,ht,hd⟩ := exists_separating_touch ((spoke_iff _ _).mp hg)
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun K hK => ⟨hK.1,first_wins hK.2 S⟩,?_⟩
  intro hs
  have hm : F∈{K | K≤G ∧ (Phase.pair K S {x}).Connected} :=
    ⟨hF,other_wins ((spoke_iff _ _).mpr ht) {x}⟩
  have hc : (spoke F {x}).Connected := (hs hm).2
  obtain ⟨z,hz,h⟩ := (spoke_iff _ _).mp hc y
  obtain rfl := mem_singleton.mp hz
  exact he (hd _ hx _ hy h.symm)

#print axioms twin_sum
#print axioms twin_total
#print axioms extra
end OMA.S_half_connected_spanning_subgraphs.Clone
