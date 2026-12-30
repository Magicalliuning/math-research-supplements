import CellProbability

/-! Count at least one extra component for each disconnected induced block.
The rank test consequently restricts the entire block failure distribution. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Finset
open scoped Classical
variable {n k t : ℕ} {G F : SimpleGraph (Fin n)} {c : Fin n → Fin k}

def flat (F : SimpleGraph (Fin n)) (c : Fin n → Fin k) :=
  ∀ i j, F.Adj i j → c i=c j

lemma same_color (hf : flat F c) {x y : Fin n} (hr : F.Reachable x y) : c x=c y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons e _ ih => exact (hf _ _ e).trans ih

lemma in_cell (hf : flat F c) {x y : Fin n} (hr : F.Reachable x y)
    {i : Fin k} (hx : c x=i) (hy : c y=i) :
    (F.induce (cell c i)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .refl _
  | @cons a b _ e _ ih =>
    have hb : c b=i := (hf a b e).symm.trans hx
    have h : (F.induce (cell c i)).Adj ⟨a,hx⟩ ⟨b,hb⟩ := e
    exact h.reachable.trans (ih hb hy)

noncomputable def failures (c : Fin n → Fin k) (S : Finset (Fin k))
    (F : SimpleGraph (Fin n)) := (S.filter fun i => ¬whole c i F).card

theorem count_failures (hc : Function.Surjective c) (hf : flat F c) (S : Finset (Fin k)) :
    k + failures c S F ≤ Nat.card F.ConnectedComponent := by
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let u : F.ConnectedComponent → Fin k :=
    ConnectedComponent.lift c (fun _ _ w _ => same_color hf ⟨w⟩)
  let fiber (i : Fin k) := univ.filter fun a => u a=i
  have elem (i : Fin k) (x : Fin n) (h : c x=i) :
      F.connectedComponentMk x ∈ fiber i := mem_filter.mpr ⟨mem_univ _,h⟩
  let B := S.filter fun i => ¬whole c i F
  have h (i : Fin k) : 1 + (if i∈B then 1 else 0) ≤ (fiber i).card := by
    obtain ⟨x,hx⟩ := hc i
    have hp : 0 < (fiber i).card := card_pos.mpr ⟨_,elem i x hx⟩
    by_cases hi : i∈B
    · rw [if_pos hi]
      by_contra! he
      obtain ⟨a,ha⟩ := card_eq_one.mp (show (fiber i).card=1 by omega)
      have heq (z : Fin n) (hz : c z=i) : F.connectedComponentMk z=a :=
        mem_singleton.mp (ha ▸ elem i z hz : F.connectedComponentMk z∈{a})
      apply (mem_filter.mp hi).2
      rw [whole,connected_iff_exists_forall_reachable]
      refine ⟨⟨x,hx⟩,fun y => ?_⟩
      exact in_cell hf (ConnectedComponent.eq.mp ((heq x hx).trans
        (heq y y.property).symm)) hx y.property
    rw [if_neg hi];omega
  have hsum : ∑ i, (fiber i).card=Nat.card F.ConnectedComponent := by
    have he := sum_fiberwise univ u (fun _ => (1:ℕ))
    simpa only [fiber,sum_const,smul_eq_mul,mul_one,card_univ,Nat.card_eq_fintype_card] using he
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_boole] at hh
  simp only [Nat.cast_id,filter_mem_eq_inter,univ_inter] at hh
  exact hh

theorem outside_count (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) :
    G.edgeSet.ncard=(intern G c).edgeSet.ncard+(outside G c).edgeSet.ncard := by
  have h : G \ intern G c=outside G c := by
    ext i j
    change (G.Adj i j ∧ ¬(G.Adj i j ∧ c i=c j)) ↔ (G.Adj i j ∧ c i≠c j)
    tauto
  have hl : intern G c ≤ G := fun _ _ e => e.1
  rw [← h,edgeSet_sdiff,add_comm,Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hl)]

theorem connected_crossings (hc : Function.Surjective c) (hf : F.Connected)
    (S : Finset (Fin k)) : k + failures c S F ≤ (outside F c).edgeSet.ncard+1 := by
  have h : (intern F c ⊔ outside F c).Connected := by
    apply hf.mono
    intro x y e
    by_cases he : c x=c y
    · exact Or.inl ⟨e,he⟩
    exact Or.inr ⟨e,he⟩
  have he : failures c S (intern F c) = failures c S F := by
    unfold failures
    apply congrArg Finset.card
    refine filter_congr ?_
    intro i _
    have hi : (intern F c).induce (cell c i) = F.induce (cell c i) := by
      ext x y
      exact ⟨fun e => e.1,fun e => ⟨e,(show c x=i from x.property).trans
        (show c y=i from y.property).symm⟩⟩
    rw [whole,whole,hi]
  rw [← he]
  exact (count_failures hc (F:=intern F c) (fun _ _ e => e.2) S).trans (completion h)

lemma proper_intern (hk : 2≤k) (hc : Function.Surjective c) (hg : G.Connected) :
    intern G c < G := by
  refine lt_of_le_not_ge (fun _ _ e => e.1) ?_
  intro h
  obtain ⟨x,hx⟩ := hc ⟨0,by omega⟩
  obtain ⟨y,hy⟩ := hc ⟨1,by omega⟩
  have e := same_color (c:=c) (fun _ _ e => (h e).2) (hg x y)
  rw [hx,hy] at e
  exact Nat.zero_ne_one (congrArg Fin.val e)

lemma cdf_bound (hc : Function.Surjective c) (G : SimpleGraph (Fin n))
    (S : Finset (Fin k)) (j : ℕ) :
    cdf (intern G c) j ≤ ways (intern G c) (fun F => k + failures c S F ≤ j) := by
  refine Set.ncard_le_ncard ?_
  rintro F ⟨hF,hj⟩
  exact ⟨hF,(count_failures hc (F:=F) (fun _ _ e => (hF e).2) S).trans hj⟩

theorem failure_reflection (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c) (S : Finset (Fin k)) :
    ∃ a b : ℕ, a+b+2*(k-1)=(outside G c).edgeSet.ncard ∧
      1 < pr (intern G c) (fun F => failures c S F ≤ a) +
          pr (intern G c) (fun F => failures c S F ≤ b) := by
  obtain ⟨L,hl,hcon,_⟩ := connected_pair hn hg
  have hl' := proper_intern hk hc (hcon.mono hl)
  obtain ⟨i,j,_,_,he,hp⟩ := reflected_cdf hn hg hl' (outside_count G c)
  let H := intern G c
  let N (u : ℕ) := ways H (fun F => k+failures c S F≤u)
  have hs : 2^H.edgeSet.ncard<N i + N j :=
    hp.trans_le (Nat.add_le_add (cdf_bound hc G S i) (cdf_bound hc G S j))
  have hn' (u) : N u ≤ 2^H.edgeSet.ncard := by
    rw [← all_count]
    exact Set.ncard_le_ncard (fun _ h => h.1)
  have hz (u) (hu : u < k) : N u=0 := by
    apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
    refine Set.eq_empty_of_forall_notMem ?_
    rintro F ⟨_,ha⟩
    omega
  have hi : k ≤ i := by
    by_contra! h
    rw [hz _ h] at hs
    have := hn' j
    omega
  have hj : k ≤ j := by
    by_contra! h
    rw [hz _ h] at hs
    have := hn' i
    omega
  have heq (u) (hu : k ≤ u) : N u = ways H (fun F => failures c S F≤u-k) := by
    unfold N
    congr 1
    funext F
    exact propext (by omega)
  refine ⟨i-k,j-k,by omega,?_⟩
  rw [heq _ hi,heq _ hj] at hs
  rw [pr,pr,← add_div,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hs

#print axioms count_failures
#print axioms outside_count
#print axioms connected_crossings
#print axioms failure_reflection
end OMA.S_half_connected_spanning_subgraphs.Opposite
