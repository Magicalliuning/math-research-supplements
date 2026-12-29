import StarProbability

/-! The entire old vertex set lies in a single component except on a
small set of spanning states. All estimates are uniform in the fans. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {a b k d : ℕ}

def host (S : Fans (a*b) k) := Stars.attach (graph (grid a b)) S

def middle (a b : ℕ) (x y : Fin (a*b)) :=
  (((univ : Finset (Fin a)).erase (grid a b x)).erase (grid a b y)) ×ˢ
    (univ : Finset (Fin b))

lemma erase_cost {ι : Type} [DecidableEq ι] (s : Finset ι) (i : ι) :
    s.card ≤ (s.erase i).card+1 := by
  by_cases h : i ∈ s
  · exact (card_erase_add_one h).ge
  rw [erase_eq_of_notMem h]
  omega

lemma many_middle (x y : Fin (a*b)) :
    a*b-2*b ≤ (middle a b x y).card := by
  let r := grid a b x
  let t := grid a b y
  let J := ((univ : Finset (Fin a)).erase r).erase t
  have h : a ≤ J.card + 2 := by
    have h1 := erase_cost univ r
    have h2 := erase_cost (univ.erase r) t
    rw [card_univ,Fintype.card_fin] at h1
    unfold J;omega
  rw [middle,card_product,card_univ,Fintype.card_fin]
  change a*b-2*b ≤ J.card*b
  have hh := Nat.mul_le_mul_right b h
  rw [add_mul] at hh
  omega

def inside (a b k : ℕ) (z : Fin a × Fin b) := old (a*b) k (finProdFinEquiv z)

lemma inj_inside (a b k : ℕ) : Function.Injective (inside a b k) :=
  (old (a*b) k).injective.comp finProdFinEquiv.injective

lemma old_adj (S : Fans (a*b) k) (x : Fin (a*b)) (z : Fin a × Fin b)
    (h : z.1 ≠ grid a b x) : (host S).Adj (old (a*b) k x) (inside a b k z) := by
  apply Or.inl
  apply SimpleGraph.map_adj_apply.mpr
  change grid a b x ≠ (finProdFinEquiv.symm (finProdFinEquiv z)).1
  rw [Equiv.symm_apply_apply]
  exact h.symm

lemma core_min (S : Fans (a*b) k) (x : Fin (a*b)) :
    a*b-2*b ≤ (host S).degree (old (a*b) k x) := by
  have he : (middle a b x x).image (inside a b k) ⊆ (host S).neighborFinset (old (a*b) k x) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact (mem_neighborFinset _ _ _).mpr
      (old_adj S x z (mem_erase.mp (mem_product.mp hz).1).1)
  have h := card_le_card he
  rw [card_image_of_injective _ (inj_inside _ _ _),card_neighborFinset_eq_degree] at h
  exact (many_middle x x).trans h

theorem min_degree (r : Fin (a*b)) (S : Fans (a*b) k) (hd : d ≤ a*b-2*b)
    (hS : ∀ i, d ≤ (S i).card) : d ≤ (host S).minDegree := by
  let : Nonempty (Fin (a*b+k)) := ⟨old _ _ r⟩
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro v
  obtain ⟨x|i,rfl⟩ := (finSumFinEquiv (m:=a*b) (n:=k)).surjective v
  · exact hd.trans (core_min S x)
  change d ≤ (Stars.attach _ S).degree (tip (a*b) k i)
  rw [degree_tip]
  exact hS i

lemma pair_fail (S : Fans (a*b) k) (x y : Fin (a*b)) :
    pr (host S) (fun F => ¬F.Reachable (old (a*b) k x) (old (a*b) k y)) ≤
      (3/4:ℝ)^(a*b-2*b) := by
  by_cases he : x=y
  · subst y
    simp
    positivity
  have hj (z) (hz : z ∈ middle a b x y) :
      (host S).Adj (old (a*b) k x) (inside a b k z) ∧
      (host S).Adj (old (a*b) k y) (inside a b k z) := by
    have h := mem_erase.mp (mem_product.mp hz).1
    exact ⟨old_adj S _ _ (mem_erase.mp h.2).1,old_adj S _ _ h.1⟩
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) (many_middle x y))
  rw [← no_two_step _ _ ((old (a*b) k).injective.ne he) (inj_inside a b k) hj]
  exact pr_mono fun _ _ hn _ _ h => hn (h.1.reachable.trans h.2.symm.reachable)

theorem uniform (r : Fin (a*b)) (S : Fans (a*b) k) :
    let t := ∏ i, keep (S i).card
    t - ((a*b:ℕ):ℝ)*(3/4:ℝ)^(a*b-2*b) ≤ rel (host S) ∧ rel (host S) ≤ t := by
  have h := probability r (graph (grid a b)) S
  refine ⟨le_trans (sub_le_sub_left ?_ _) h.1,h.2⟩
  let u := old (a*b) k
  have hf : (fun F => ¬Together u r F) =
      (fun F : SimpleGraph (Fin (a*b+k)) => ∃ i ∈ univ, ¬F.Reachable (u r) (u i)) := by
    funext F; simp [Together]
  change pr (host S) (fun F => ¬Together u r F) ≤ _
  rw [hf]
  apply (union_bound (host S) univ (fun i F => ¬F.Reachable (u r) (u i))).trans
  have hw := sum_le_sum (s:=univ) (fun i _ => pair_fail S r i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hw

#print axioms min_degree
#print axioms uniform
end OMA.S_half_connected_spanning_subgraphs.Multi
