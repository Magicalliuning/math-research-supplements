import StarCounts

/-! Inject nonempty subsets of A minus one terminal into the successful
star choices on each split state. An outcome records which end was added. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G : Graph n} {A B : Finset (Fin n)} {X : Edges n} {u v : Fin n}

def repair (X : Edges n) (u v : Fin n) (B : Finset (Fin n)) :=
  if ∃ j ∈ B, (g X).Reachable v j then insert u B else insert v B

lemma serves_pair (hs : sep u v X) {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B)
    (hr : (g X).Reachable u i) (ht : (g X).Reachable v j) : serves (g X) B := by
  intro w
  rcases hs.1 w with hw|hw
  · exact ⟨i,hi,hr.symm.trans hw⟩
  exact ⟨j,hj,ht.symm.trans hw⟩

lemma repair_ok (hs : sep u v X) (hn : B.Nonempty) : serves (g X) (repair X u v B) := by
  unfold repair
  split
  · rename_i h
    obtain ⟨j,hj,hr⟩ := h
    exact serves_pair hs (mem_insert_self _ _) (mem_insert_of_mem hj)
      (Reachable.refl _) hr
  rename_i h
  obtain ⟨i,hi⟩ := hn
  exact serves_pair hs (mem_insert_of_mem hi) (mem_insert_self _ _)
    ((hs.1 i).resolve_right (fun r => h ⟨i,hi,r⟩)) (Reachable.refl _)

lemma recover (hs : sep u v X) (hu : u ∉ B) :
    let C := repair X u v B
    (if u ∈ C then C.erase u else C.erase v) = B := by
  dsimp only
  unfold repair
  have hn : u ≠ v := fun he => hs.2 (he ▸ Reachable.refl u)
  split
  · simp [hu]
  rename_i h
  have hv : v ∉ B := fun hm => h ⟨v,hm,Reachable.refl _⟩
  simp [hu,hv,hn]

lemma split_options (hs : sep u v X) (hu : u ∈ A) (hv : v ∈ A) :
    (2:ℝ)^(A.card-1)-1 ≤ rescue A X := by
  let T := (A.erase u).powerset.erase ∅
  have hin : T.card ≤ (options A X).card := by
    apply card_le_card_of_injOn (repair X u v)
    · intro B hB
      obtain ⟨hn,hm⟩ := mem_erase.mp hB
      have hi := (mem_powerset.mp hm).trans (erase_subset _ _)
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,repair_ok hs (nonempty_iff_ne_empty.mpr hn)⟩
      unfold repair
      split
      · exact insert_subset hu hi
      exact insert_subset hv hi
    intro B hB C hC he
    have hm (D) (hd : D ∈ T) : u ∉ D :=
      fun h => notMem_erase u A ((mem_powerset.mp (mem_erase.mp hd).2) h)
    have hr := recover hs (hm B hB)
    rw [he] at hr
    exact hr.symm.trans (recover hs (hm C hC))
  have hn : ¬success X := fun hc => hs.2 ((show (g X).Connected from hc) u v)
  rw [rescue,if_neg hn,← card_erase_of_mem hu]
  have hi : (T.card:ℝ) ≤ ((options A X).card:ℝ) := by exact_mod_cast hin
  unfold T at hi
  rwa [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,
    Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hi

lemma rescue_nn (A : Finset (Fin n)) (X : Edges n) : 0 ≤ rescue A X := by
  unfold rescue
  split <;> positivity

theorem star_price (h : IsHalfConnected G) (hA : IsHalfConnected (addVertex G A))
    (P : Edges n → Prop) (s : Fin n)
    (hp : ∀ X, P X → ∃ u ∈ A, ∃ v ∈ A, sep u v X) :
    ((2:ℝ)^(A.card-1)-1)*cnt G.edgeSet.toFinset ∅ P ≤ cnt G.edgeSet.toFinset ∅ success := by
  rw [← (star_iff h s A).mp hA,sum_cells,mul_sum]
  apply sum_le_sum
  intro X _
  rw [empty_union]
  split
  · rename_i hx
    obtain ⟨u,hu,v,hv,hs⟩ := hp X hx
    rw [mul_one]
    exact split_options hs hu hv
  rw [mul_zero]
  exact rescue_nn _ _

#print axioms split_options
#print axioms star_price
end OMA.S_half_connected_spanning_subgraphs.CutFlower
