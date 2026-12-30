import RootLift

/-! Charge each edge inside U once, leaving vertex degrees into the
complement fixed. A positive lower bound on those degrees is needed for
a nonvacuous price. -/
namespace OMA.S_half_connected_spanning_subgraphs.Lift
open SimpleGraph Finset Join Join.Rails Frontier Tune
open scoped Classical
variable {n d : ℕ} {x y : Fin n} {G H : SimpleGraph (Fin n)} {U : Finset (Fin n)}

noncomputable def out (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (i : Fin n) : ℕ :=
  (G.neighborFinset i \ U).card

noncomputable def baseline (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  ∏ i∈U,keep (out G U i)

lemma off_cost (H : SimpleGraph (Fin n)) (hx : x∈U) (hy : y∈U) (i : Fin n) :
    out (H ⊔ link x y) U i=out H U i := by
  unfold out
  apply congrArg Finset.card
  ext j
  simp only [mem_sdiff,mem_neighborFinset,sup_adj]
  refine ⟨?_,fun h => ⟨Or.inl h.1,h.2⟩⟩
  rintro ⟨e|e,h⟩
  · exact ⟨e,h⟩
  have hh : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
  exact (hh.elim (fun he => h (he.2.symm ▸ hy)) (fun he => h (he.1.symm ▸ hx))).elim

lemma one_inside (hx : x∈U) (hy : y∈U) (he : x≠y) (hn : ¬H.Adj x y) :
    (interior (H ⊔ link x y) U).edgeSet.ncard =
      (interior H U).edgeSet.ncard + 1 := by
  have eq : interior (H ⊔ link x y) U=interior H U ⊔ link x y := by
    ext i j
    constructor
    · rintro ⟨e|e,hi,hj⟩
      · exact .inl ⟨e,hi,hj⟩
      exact .inr e
    rintro (e|e)
    · exact ⟨.inl e.1,e.2⟩
    have h : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    refine ⟨Or.inr e,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    exact ⟨hy,hx⟩
  rw [eq]
  have hf : ¬(interior H U).Adj x y := fun h => hn h.1
  have hh := twice_total _ he hf
  apply Nat.pow_right_injective (by decide : 1<(2:ℕ))
  dsimp only
  rw [hh,pow_succ']

lemma afford (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x : Fin n)
    (hd : d≤out G U x) :
    keep d * Z G (insert x (U:Set (Fin n))ᶜ) ≤ (Z G (U:Set (Fin n))ᶜ:ℝ) := by
  apply lift_real (G.neighborFinset x \ U) _ _ hd
  · exact fun _ h => (mem_sdiff.mp h).2
  exact fun _ h => ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1).symm

lemma one_budget (hx : x∈U) (hy : y∈U) (he : x≠y) (hn : ¬H.Adj x y)
    (hd : ∀ i∈U, d≤out H U i) :
    keep d * Z (H ⊔ link x y) (U:Set (Fin n))ᶜ ≤ 2*(Z H (U:Set (Fin n))ᶜ:ℝ) := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (branch_sum he hn (U:Set (Fin n))ᶜ)
  rw [Nat.cast_add] at h
  have h1 := mul_le_mul_of_nonneg_left h (keep_ge d)
  linarith only [h1,afford H U x (hd x hx),afford H U y (hd y hy)]

theorem rooted_price (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hd : ∀ i∈U, d≤out G U i) :
    keep d^(interior G U).edgeSet.ncard * Z G (U:Set (Fin n))ᶜ ≤
      2^G.edgeSet.ncard * baseline G U := by
  induction G using WellFounded.induction
    (measure (fun H : SimpleGraph (Fin n) => H.edgeSet.ncard)).wf with
  | h G ih =>
    by_cases h : ∃ x∈U,∃ y∈U,G.Adj x y
    · obtain ⟨x,hx,y,hy,e⟩ := h
      obtain ⟨H,hn,hg,lt⟩ := trim e
      have hf : ∀ i∈U, d≤out H U i := by
        intro i hi
        rw [← off_cost H hx hy,hg]
        exact hd i hi
      have hb : baseline (H ⊔ link x y) U = baseline H U :=
        prod_congr rfl (fun i _ => congrArg keep (off_cost H hx hy i))
      have ht : (2:ℝ)^(H ⊔ link x y).edgeSet.ncard=2*2^H.edgeSet.ncard := by
        exact_mod_cast twice_total H e.ne hn
      rw [← hg,one_inside hx hy e.ne hn,pow_succ,mul_assoc,ht,hb]
      have hh := ih H lt hf
      refine (mul_le_mul_of_nonneg_left (one_budget hx hy e.ne hn hf)
        (pow_nonneg (keep_ge _) _)).trans ?_
      rw [mul_left_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    push Not at h
    have hem : interior G U=⊥ := by
      ext i j
      exact iff_of_false (fun e => h i e.2.1 j e.2.2 e.1) (fun e => e.elim)
    have hb : baseline G U=load G U := by
      apply prod_congr rfl
      intro i hi
      have he : G.neighborFinset i \ U = G.neighborFinset i := by
        ext j
        rw [mem_sdiff,mem_neighborFinset]
        exact ⟨And.left,fun e => ⟨e,fun hj => h i hi j hj e⟩⟩
      rw [out,he,card_neighborFinset_eq_degree,val_eq]
    rw [hem,edgeSet_bot,Set.ncard_empty,pow_zero,one_mul,hb]
    exact (le_add_of_nonneg_right (correction_nn G U)).trans (rooted G U)

theorem half_price (hg : IsHalfConnected G) (hx : x∉U)
    (hd : ∀ i∈U, d≤out G U i) :
    keep d^(interior G U).edgeSet.ncard ≤ 2*baseline G U := by
  have h : connectingCount G ≤ Z G (U:Set (Fin n))ᶜ :=
    Set.ncard_le_ncard (fun _ h => ⟨h.1,fun i => ⟨x,hx,h.2 x i⟩⟩)
  have he := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr h)
    (pow_nonneg (keep_ge d) (interior G U).edgeSet.ncard)
  have hh := he.trans (rooted_price G U hd)
  have ht : 2*(connectingCount G:ℝ)=2^G.edgeSet.ncard := by
    unfold IsHalfConnected at hg;exact_mod_cast hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^G.edgeSet.ncard by positivity)
  linarith only [hh,congrArg (fun t : ℝ => t*keep d^(interior G U).edgeSet.ncard) ht]

#print axioms one_budget
#print axioms rooted_price
#print axioms half_price
end OMA.S_half_connected_spanning_subgraphs.Lift
