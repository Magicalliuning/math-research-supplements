import AllComponents

/-! In the original half-connected problem, the lower bound for the
mass of three or more components holds without a terminal hypothesis. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G : Graph n}

lemma singleton_failure (hn : 3 ≤ n) (e : Sym2 (Fin n)) : ¬success {e} := by
  refine Sym2.inductionOn e ?_
  intro i j hc
  have hlt : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have h := card_insert_le i ({j} : Finset (Fin n))
    rw [card_singleton] at h
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hp : ∀ a b, (g {s(i,j)}).Adj a b → (a ∈ ({i,j} : Finset (Fin n)) ↔
      b ∈ ({i,j} : Finset (Fin n))) := by
    intro a b ha
    have he := mem_singleton.mp (adj_iff.mp ha).1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  unfold success at hc
  exact hv ((reach_prop _ hp (hc i v)).mp (mem_insert_self _ _))

lemma no_forced (hh : IsHalfConnected G) (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet.toFinset) :
    ∃ x ⊆ G.edgeSet.toFinset, success x ∧ e ∉ x := by
  let F := G.edgeSet.toFinset
  let R := F.erase e
  have heq : insert e R = F := insert_erase he
  have hr : e ∉ R := notMem_erase _ _
  by_contra! hall
  have h₀ : cnt R ∅ success = 0 := by
    rw [sum_cells]
    apply sum_eq_zero
    intro x hx
    rw [empty_union]
    apply if_neg
    intro h
    have hsub := mem_powerset.mp hx
    exact hr (hsub (hall x (hsub.trans (erase_subset e F)) h))
  have h₁ : (cells R (insert e ∅) success).card < R.powerset.card := by
    apply card_lt_card
    apply (Finset.ssubset_iff_of_subset (filter_subset _ _)).mpr
    refine ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
    intro hz
    have hb := (mem_filter.mp hz).2
    rw [union_empty] at hb
    exact singleton_failure hn e hb
  rw [card_powerset] at h₁
  have h₂ : cnt R (insert e ∅) success < (2:ℝ)^R.card := by
    unfold cnt
    exact_mod_cast h₁
  have he' := cnt_split ∅ hr success
  rw [heq,h₀,zero_add,show F = G.edgeSet.toFinset from rfl,success_count] at he'
  have hcard : G.edgeSet.ncard = R.card + 1 := by
    rw [Set.ncard_eq_toFinset_card']
    exact (congrArg Finset.card heq.symm).trans (card_insert_of_notMem hr)
  have hx : 2*(connectingCount G:ℝ) = 2^(R.card+1) := by
    unfold IsHalfConnected at hh
    rw [hcard] at hh
    exact_mod_cast hh
  rw [he',pow_succ] at hx
  linarith

theorem half_width (hh : IsHalfConnected G) (hn : 3 ≤ n) : EdgeWidth G 2 := by
  rintro S ⟨i,hi⟩ ⟨j,hj⟩
  have hx : s(i,j) ∈ allcross S :=
    cross_iff.mpr ⟨fun h => hj (h ▸ hi),fun h => hj (h.mp hi)⟩
  have hc : (g G.edgeSet.toFinset).Connected := by
    simpa only [g,Set.coe_toFinset,fromEdgeSet_edgeSet] using half_conn hh
  obtain ⟨e,he⟩ := some_cross hx hc
  obtain ⟨x,hsub,hs,hn'⟩ := no_forced hh hn (mem_inter.mp he).1
  obtain ⟨f,hf⟩ := some_cross hx hs
  rw [← cut_card]
  by_contra! h
  have hle : (G.edgeSet.toFinset ∩ allcross S).card ≤ 1 := by omega
  have heq : f = e := card_le_one_iff.mp hle
    (mem_inter.mpr ⟨hsub (mem_inter.mp hf).1,(mem_inter.mp hf).2⟩) he
  exact hn' (heq ▸ (mem_inter.mp hf).1)

theorem half_two (hh : IsHalfConnected G) (hn : 3 ≤ n) (s : Fin n) :
    48 * (allTwo G s).ncard < 19 * 2^G.edgeSet.ncard := by
  have hf := all_half_integer hh (half_width hh hn) (by decide : 1 ≤ 2) s 2
  norm_num at hf
  have hle : 48 * (allTwo G s).ncard ≤ 19 * 2^G.edgeSet.ncard := by linarith only [hf]
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hd : 3 ∣ 19 * 2^G.edgeSet.ncard := heq ▸
    dvd_mul_of_dvd_left (by decide : 3 ∣ 48) _
  exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow
    ((by decide : Nat.Coprime 3 19).dvd_of_dvd_mul_left hd))

def atLeastThree (G : Graph n) (s : Fin n) :=
  {H | H ≤ G ∧ ∀ t, ¬ touches H s t}

lemma covering (G : Graph n) (s : Fin n) :
    2^G.edgeSet.ncard ≤ connectingCount G + (allTwo G s).ncard + (atLeastThree G s).ncard := by
  let C := {H : Graph n | H ≤ G ∧ H.Connected}
  have hsub : {H | H ≤ G} ⊆ (C ∪ allTwo G s) ∪ atLeastThree G s := by
    intro H h
    by_cases hc : H.Connected
    · exact Or.inl (Or.inl ⟨h,hc⟩)
    by_cases ht : ∃ t, touches H s t
    · exact Or.inl (Or.inr ⟨h,hc,ht⟩)
    exact Or.inr ⟨h,not_exists.mp ht⟩
  rw [← all_count]
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_right (Set.ncard_union_le _ _) _))

theorem half_many (hh : IsHalfConnected G) (hn : 3 ≤ n) (s : Fin n) :
    5 * 2^G.edgeSet.ncard < 48 * (atLeastThree G s).ncard := by
  have hb := half_two hh hn s
  unfold IsHalfConnected at hh
  linarith only [hh,hb,covering G s]

theorem half_six (hh : IsHalfConnected G) (hw : EdgeWidth G 6) (s : Fin n) :
    10000000000 * (allTwo G s).ncard < 3493160983 * 2^G.edgeSet.ncard := by
  have hf := all_half_integer hh hw (by decide : 1 ≤ 6) s 44
  norm_num at hf
  have hn : 0 < 2^G.edgeSet.ncard := by positivity
  linarith only [hf,hn]

#print axioms half_width
#print axioms half_two
#print axioms half_many
#print axioms half_six
end OMA.S_half_connected_spanning_subgraphs.CutFlower
