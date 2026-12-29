import DenseNear
import Faults

/-! Simultaneous finite precision and strict failure at half, with
a whole set of optional marker vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dense
open SimpleGraph Finset Stars Tests Multi Tune Bags Colors FairStates Dom Retain
open scoped Classical
variable {n m k b j r s : ℕ} {y : ℝ}

def optional (r j : ℕ) (n : ℕ) :=
  (univ : Finset (Fin j)).image (fun i => tip n (r+j) (tip r j i))

theorem optional_size (r j n : ℕ) :
    (optional r j n).card=j := by
  rw [optional,card_image_of_injective _ (fun _ _ h => (tip r j).injective ((tip n (r+j)).injective h)),
    card_univ,Fintype.card_fin]

lemma on_left (A : Fans n r) (V : Fans n j) (i : Fin r) :
    stack A V (old r j i)=A i := by
  change Sum.elim A V (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin j)))=_
  rw [Equiv.symm_apply_apply];rfl

lemma on_right (A : Fans n r) (V : Fans n j) (i : Fin j) :
    stack A V (tip r j i)=V i := by
  change Sum.elim A V (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin j)))=_
  rw [Equiv.symm_apply_apply];rfl

theorem optional_good (G : SimpleGraph (Fin n)) (A : Fans n r) (V : Fans n j)
    (h : ∀ i, s < (V i).card) :
    Good (Stars.attach G (stack A V)) s j (optional r j n) := by
  refine ⟨?_,optional_size _ _ _,?_⟩
  · intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,hv⟩ := (adj_tip _ _ _ _).mp e
    exact apart _ _ hv
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [degree_tip,on_right]
  exact h i

lemma good_core {A : Fans n r} {V : Fans n j} {F : SimpleGraph (Fin (n+(r+j)))}
    {G : SimpleGraph (Fin n)} (hf : F ≤ Stars.attach G (stack A V))
    (o : Fin n) (ht : Together (old n (r+j)) o (rest F (optional r j n)))
    (hl : ∀ i : Fin j, Live (Stars.attach G (stack A V)) (tip n (r+j) (tip r j i)) F) :
    ¬ Dom.changes (optional r j n) F := by
  rintro ⟨J,hJ,hne⟩
  let u := old n (r+j)
  let v := tip n (r+j)
  have hold (i) : u i ∉ J := by
    intro hh
    obtain ⟨w,_,e⟩ := mem_image.mp (hJ hh)
    exact apart _ _ e.symm
  have hav (x) (hx : x∈J) : ∃ i, x=v (tip r j i) := by
    obtain ⟨w,_,e⟩ := mem_image.mp (hJ hx)
    exact ⟨w,e.symm⟩
  apply hne
  constructor
  · intro hc
    apply recover hc
    intro x hx i l ei el
    obtain ⟨w,rfl⟩ := hav _ hx
    obtain ⟨a,_,rfl⟩ := (adj_tip _ _ _ _).mp (hf ei)
    obtain ⟨b,_,rfl⟩ := (adj_tip _ _ _ _).mp (hf el)
    have hh : ∀ x, (rest F J).Reachable (u o) (u x) := by
      intro z
      exact (ht z).mono (rest_anti F hJ)
    exact (hh a).symm.trans (hh b)
  intro hc
  rw [connected_iff_exists_forall_reachable]
  have h0 : rest F J ≤ F := fun _ _ e => e.1
  refine ⟨u o,?_⟩
  intro x
  by_cases hx : x∈J
  · obtain ⟨i,rfl⟩ := hav _ hx
    obtain ⟨w,he,hw⟩ := hl i
    obtain ⟨i,_,rfl⟩ := (adj_tip _ _ _ _).mp he
    exact ((hc _ (hold o) _ (hold i)).mono h0).trans hw.symm.reachable
  exact (hc _ (hold o) _ hx).mono h0

lemma old_not_optional (r j n : ℕ) (x : Fin n) :
    old n (r+j) x ∉ optional r j n := by
  intro hx
  obtain ⟨i,_,e⟩ := mem_image.mp hx
  exact apart x _ e.symm

lemma pair_fail_rest (A : Fans (3*b) r) (V : Fans (3*b) j) (x y : Fin (3*b)) :
    pr (host (stack A V)) (fun F =>
      ¬(rest F (optional r j (3*b))).Reachable (old (3*b) (r+j) x) (old (3*b) (r+j) y)) ≤
      (3/4:ℝ)^(3*b-2*b) := by
  by_cases he : x=y
  · subst y
    simp
    positivity
  have hj (z) (hz : z ∈ middle 3 b x y) :
      (host (stack A V)).Adj (old (3*b) (r+j) x) (inside 3 b (r+j) z) ∧
      (host (stack A V)).Adj (old (3*b) (r+j) y) (inside 3 b (r+j) z) := by
    have h := mem_erase.mp (mem_product.mp hz).1
    exact ⟨old_adj (stack A V) _ _ (mem_erase.mp h.2).1,old_adj (stack A V) _ _ h.1⟩
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) (many_middle x y))
  rw [← no_two_step _ _ ((old (3*b) (r+j)).injective.ne he) (inj_inside 3 b (r+j)) hj]
  refine pr_mono fun F _ hn z _ h => hn ?_
  have h1 : (rest F (optional r j (3*b))).Adj (old (3*b) (r+j) x) (inside 3 b (r+j) z) :=
    ⟨h.1,old_not_optional _ _ _ _,old_not_optional _ _ _ _⟩
  have h2 : (rest F (optional r j (3*b))).Adj (inside 3 b (r+j) z) (old (3*b) (r+j) y) :=
    ⟨h.2.symm,old_not_optional _ _ _ _,old_not_optional _ _ _ _⟩
  exact h1.reachable.trans h2.reachable

theorem changes_bound (hm : 16 ≤ m) (hb : 8*m ≤ b) (hb' : b ≤ 8*m*m) (hj : j ≤ m)
    (o : Fin (3*b)) (A : Fans (3*b) r) (V : Fans (3*b) j) (hv : ∀ i, 8*m ≤ (V i).card) :
    pr (host (stack A V)) (Dom.changes (optional r j (3*b))) ≤ step m := by
  let H := host (stack A V)
  let I := optional r j (3*b)
  let badCore := fun F : SimpleGraph (Fin (3*b+(r+j))) => ¬Together (old (3*b) (r+j)) o (rest F I)
  let badTip := fun (i : Fin j) (F : SimpleGraph (Fin (3*b+(r+j)))) =>
    ¬Live H (tip (3*b) (r+j) (tip r j i)) F
  have h1 : pr H (Dom.changes I) ≤ pr H (fun F => badCore F ∨ ∃ i ∈ univ, badTip i F) := by
    refine pr_mono fun F hf hc => ?_
    by_contra! hn
    have hc' : Together (old (3*b) (r+j)) o (rest F I) := not_not.mp hn.1
    have hl' : ∀ i : Fin j, Live H (tip (3*b) (r+j) (tip r j i)) F :=
      fun i => not_not.mp (hn.2 i (mem_univ i))
    exact good_core hf o hc' hl' hc
  have h2 : pr H badCore ≤ ((3*b:ℕ):ℝ) * (3/4:ℝ)^(3*b-2*b) := by
    have heq : badCore = fun F => ∃ x ∈ univ,
        ¬(rest F I).Reachable (old (3*b) (r+j) o) (old (3*b) (r+j) x) := by
      funext F; simp [badCore,Together]
    rw [heq]
    apply (union_bound H univ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun x _ => pair_fail_rest A V o x)
  have h3 : pr H (fun F => ∃ i ∈ univ, badTip i F) ≤ (j:ℝ) * step (8*m) := by
    apply (union_bound H univ badTip).trans
    have hti (i : Fin j) : pr H (badTip i) ≤ step (8*m) := by
      unfold badTip
      rw [FairStates.compl,prob_live,sub_sub_cancel]
      change (1/2:ℝ)^((Stars.attach (graph (grid 3 b)) (stack A V)).degree
        (tip (3*b) (r+j) (tip r j i))) ≤ step (8*m)
      rw [degree_tip,on_right]
      exact step_mono (hv i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hti i)
  have herr := error_bound hm hb hb' (k:=0) (by omega) hj
  have hmono : (j:ℝ) * step (8*m) ≤ ((3*b*2*(0+1)+0+j:ℕ):ℝ) * step (8*m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ 3*b*2*(0+1)+0+j by omega))
      (step_pos _).le
  have hu := FairStates.union H badCore (fun F => ∃ i ∈ univ, badTip i F)
  linarith only [h1,hu,h2,h3,hmono,herr]

lemma core_reachable_del {t : ℕ} (hb : t < b) (D : SimpleGraph (Fin (3*b)))
    (hd : D.edgeSet.ncard ≤ t) (x y : Fin (3*b)) :
    (graph (grid 3 b) \ D).Reachable x y := by
  by_contra hn
  have hxy : x ≠ y := fun e => hn (e ▸ Reachable.refl _)
  let M := middle 3 b x y
  have hhit (z : M) : ∃ e ∈ D.edgeSet,
      e = s(x,finProdFinEquiv z.val) ∨ e = s(y,finProdFinEquiv z.val) := by
    have h := mem_erase.mp (mem_product.mp z.property).1
    have hx0 : z.val.1 ≠ grid 3 b x := (mem_erase.mp h.2).1
    have hy0 : z.val.1 ≠ grid 3 b y := h.1
    have ex : (graph (grid 3 b)).Adj x (finProdFinEquiv z.val) := by
      change grid 3 b x ≠ (finProdFinEquiv.symm (finProdFinEquiv z.val)).1
      rw [Equiv.symm_apply_apply]; exact hx0.symm
    have ey : (graph (grid 3 b)).Adj y (finProdFinEquiv z.val) := by
      change grid 3 b y ≠ (finProdFinEquiv.symm (finProdFinEquiv z.val)).1
      rw [Equiv.symm_apply_apply]; exact hy0.symm
    by_cases dx : D.Adj x (finProdFinEquiv z.val)
    · exact ⟨s(x,finProdFinEquiv z.val),(mem_edgeSet D).mpr dx,Or.inl rfl⟩
    by_cases dy : D.Adj y (finProdFinEquiv z.val)
    · exact ⟨s(y,finProdFinEquiv z.val),(mem_edgeSet D).mpr dy,Or.inr rfl⟩
    exact (hn ((Adj.reachable (show (graph (grid 3 b) \ D).Adj x (finProdFinEquiv z.val)
      from ⟨ex,dx⟩)).trans (Adj.reachable (show (graph (grid 3 b) \ D).Adj (finProdFinEquiv z.val) y
      from ⟨ey.symm,fun h' => dy h'.symm⟩)))).elim
  choose g hg hge using hhit
  let g' : M → D.edgeSet := fun z => ⟨g z,hg z⟩
  have hinj : Function.Injective g' := by
    intro z₁ z₂ eq
    have he : g z₁ = g z₂ := congrArg Subtype.val eq
    have h1 := mem_erase.mp (mem_product.mp z₁.property).1
    have h2 := mem_erase.mp (mem_product.mp z₂.property).1
    have hne1 : finProdFinEquiv z₁.val ≠ x := fun e => (mem_erase.mp h1.2).1
      (by
        have hh := congrArg (grid 3 b) e
        change (finProdFinEquiv.symm (finProdFinEquiv z₁.val)).1 = grid 3 b x at hh
        rwa [Equiv.symm_apply_apply] at hh)
    have hne2 : finProdFinEquiv z₂.val ≠ x := fun e => (mem_erase.mp h2.2).1
      (by
        have hh := congrArg (grid 3 b) e
        change (finProdFinEquiv.symm (finProdFinEquiv z₂.val)).1 = grid 3 b x at hh
        rwa [Equiv.symm_apply_apply] at hh)
    have hne1y : finProdFinEquiv z₁.val ≠ y := fun e => h1.1
      (by
        have hh := congrArg (grid 3 b) e
        change (finProdFinEquiv.symm (finProdFinEquiv z₁.val)).1 = grid 3 b y at hh
        rwa [Equiv.symm_apply_apply] at hh)
    have hne2y : finProdFinEquiv z₂.val ≠ y := fun e => h2.1
      (by
        have hh := congrArg (grid 3 b) e
        change (finProdFinEquiv.symm (finProdFinEquiv z₂.val)).1 = grid 3 b y at hh
        rwa [Equiv.symm_apply_apply] at hh)
    apply Subtype.ext
    apply finProdFinEquiv.injective
    rcases hge z₁ with ha|ha <;> rcases hge z₂ with hb|hb
    · rw [ha,hb] at he
      exact (Sym2.eq_iff.mp he).elim (fun p => p.2) (fun p => (hne1 p.2).elim)
    · rw [ha,hb] at he
      exact (Sym2.eq_iff.mp he).elim (fun p => (hxy p.1).elim) (fun p => (hne2 p.1.symm).elim)
    · rw [ha,hb] at he
      exact (Sym2.eq_iff.mp he).elim (fun p => (hxy p.1.symm).elim) (fun p => (hne1 p.2).elim)
    rw [ha,hb] at he
    exact (Sym2.eq_iff.mp he).elim (fun p => p.2) (fun p => (hne1y p.2).elim)
  have hc := Nat.card_le_card_of_injective g' hinj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  have hm0 : 3*b-2*b ≤ M.card := many_middle x y
  omega

lemma comap_edge_le {N : ℕ} (f : Fin n ↪ Fin N) (D : SimpleGraph (Fin N)) :
    (D.comap f).edgeSet.ncard ≤ D.edgeSet.ncard := by
  have he : (D.comap f).edgeSet ⊆ f.sym2Map ⁻¹' D.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h
      exact (mem_edgeSet D).mpr ((mem_edgeSet (D.comap f)).mp h)
  let g : (D.comap f).edgeSet → D.edgeSet := fun e => ⟨f.sym2Map e.val,he e.property⟩
  have hinj : Function.Injective g :=
    fun e₁ e₂ eq => Subtype.ext (f.sym2Map.injective (congrArg Subtype.val eq))
  have hc := Nat.card_le_card_of_injective g hinj
  simpa only [Nat.card_coe_set_eq] using hc

lemma old_reach_del {t : ℕ} (hb : t < b) (A : Fans (3*b) r) (V : Fans (3*b) j)
    (D : SimpleGraph (Fin (3*b+(r+j)))) (hd : D.edgeSet.ncard ≤ t) (x y : Fin (3*b)) :
    (rest (host (stack A V) \ D) (optional r j (3*b))).Reachable
      (old (3*b) (r+j) x) (old (3*b) (r+j) y) := by
  let D' := D.comap (old (3*b) (r+j))
  have hd' : D'.edgeSet.ncard ≤ t := (comap_edge_le _ D).trans hd
  let φ : graph (grid 3 b) \ D' →g rest (host (stack A V) \ D) (optional r j (3*b)) :=
    ⟨old (3*b) (r+j), fun {_ _} e =>
      ⟨⟨Or.inl (SimpleGraph.map_adj_apply.mpr e.1),e.2⟩,
       old_not_optional _ _ _ _,old_not_optional _ _ _ _⟩⟩
  exact (core_reachable_del hb D' hd' x y).map φ

theorem core_protected {t : ℕ} (hb : t < b) (A : Fans (3*b) r) (V : Fans (3*b) j) :
    Local.Protected (host (stack A V)) (optional r j (3*b)) t := by
  intro v hv x y ex ey D hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨a,_,rfl⟩ := (adj_tip _ _ _ _).mp ex
  obtain ⟨c,_,rfl⟩ := (adj_tip _ _ _ _).mp ey
  exact old_reach_del hb A V D hd a c

theorem core_joined (hb : 0 < b) (A : Fans (3*b) r) (ha : ∀ i, 0 < (A i).card)
    (V : Fans (3*b) j) :
    Joined (host (stack A V)) (optional r j (3*b)) := by
  have hreach (x : Fin (3*b+(r+j))) (hx : x ∉ optional r j (3*b)) :
      ∃ a : Fin (3*b), (rest (host (stack A V)) (optional r j (3*b))).Reachable x
        (old (3*b) (r+j) a) := by
    obtain ⟨a|i,rfl⟩ := (finSumFinEquiv (m:=3*b) (n:=r+j)).surjective x
    · exact ⟨a,Reachable.refl _⟩
    obtain ⟨l|w,rfl⟩ := (finSumFinEquiv (m:=r) (n:=j)).surjective i
    · obtain ⟨a,ha'⟩ := card_pos.mp (ha l)
      have he : (host (stack A V)).Adj (tip (3*b) (r+j) (old r j l)) (old (3*b) (r+j) a) :=
        (adj_tip _ _ _ _).mpr ⟨a,by rwa [on_left],rfl⟩
      exact ⟨a,Adj.reachable ⟨he,hx,old_not_optional _ _ _ _⟩⟩
    exact (hx (mem_image.mpr ⟨w,mem_univ _,rfl⟩)).elim
  intro x hx y hy
  obtain ⟨a,hxa⟩ := hreach x hx
  obtain ⟨c,hyc⟩ := hreach y hy
  have h0 := old_reach_del hb A V ⊥ (by simp) a c
  have hle : rest (host (stack A V) \ ⊥) (optional r j (3*b)) ≤
      rest (host (stack A V)) (optional r j (3*b)) :=
    fun _ _ e => ⟨e.1.1,e.2⟩
  exact hxa.trans ((h0.mono hle).trans hyc.symm)

theorem core_invariant {t : ℕ} (hb : t < b) (A : Fans (3*b) r) (V : Fans (3*b) j)
    (hv : ∀ i, t < (V i).card) :
    Local.Invariant (host (stack A V)) (optional r j (3*b)) t := by
  apply Local.keep_decision (optional_good _ A V hv) (by omega)
  exact core_protected hb A V

theorem global_edge_connected {t : ℕ} (hb : t < b) (A : Fans (3*b) r) (V : Fans (3*b) j)
    (ha : ∀ i, t < (A i).card) (hv : ∀ i, t < (V i).card)
    (D : SimpleGraph (Fin (3*b+(r+j)))) (hd : D.edgeSet.ncard ≤ t) :
    (host (stack A V) \ D).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let o : Fin (3*b) := ⟨0,by omega⟩
  refine ⟨old (3*b) (r+j) o,?_⟩
  intro x
  have hle : rest (host (stack A V) \ D) (optional r j (3*b)) ≤ host (stack A V) \ D :=
    fun _ _ e => e.1
  obtain ⟨a|i,rfl⟩ := (finSumFinEquiv (m:=3*b) (n:=r+j)).surjective x
  · exact (old_reach_del hb A V D hd o a).mono hle
  have hdeg : D.edgeSet.ncard < (host (stack A V)).degree (tip (3*b) (r+j) i) := by
    change _ < (Stars.attach (graph (grid 3 b)) (stack A V)).degree _
    rw [degree_tip]
    apply hd.trans_lt
    unfold stack
    cases finSumFinEquiv.symm i with
    | inl l => exact ha l
    | inr w => exact hv w
  obtain ⟨y,hy⟩ := Local.remaining_edge (host (stack A V)) D _ hdeg
  obtain ⟨a,_,rfl⟩ := (adj_tip _ _ _ _).mp hy.1
  exact ((old_reach_del hb A V D hd o a).mono hle).trans hy.symm.reachable

theorem distinct_markers (hm : 16 ≤ m) (hb : b = 8*m) (hk : k+1 ≤ m) (hj : j ≤ m) :
    ∃ V : Fans (3*b) j, Function.Injective V ∧
      (∀ i, (V i).card = 8*m+1) ∧
      (∀ i, W (grid 3 b) (V i) ≡ 1 [MOD 2^(k+1)]) := by
  let pt (r : Fin 3) (t : Fin b) : Fin (3*b) := finProdFinEquiv (r,t)
  have hpt (r : Fin 3) (t : Fin b) : grid 3 b (pt r t) = r := by
    change (finProdFinEquiv.symm (finProdFinEquiv (r,t))).1 = r
    rw [Equiv.symm_apply_apply]
  have hp : 0 < b := by omega
  let p0 := pt 0 ⟨0,hp⟩
  let p1 := pt 1 ⟨0,hp⟩
  let V : Fans (3*b) j := fun i =>
    insert p0 (insert p1 ((univ.erase ⟨i.val,by omega⟩).image (pt 2)))
  have hfib (i : Fin j) (c : Fin 3) :
      ((V i).filter (fun x => grid 3 b x = c)).card =
        if c = 0 then 1 else if c = 1 then 1 else b-1 := by
    fin_cases c
    · change ((V i).filter (fun x => grid 3 b x = 0)).card = _
      have he : (V i).filter (fun x => grid 3 b x = 0) = {p0} := by
        ext x
        simp only [V,mem_filter,mem_insert,mem_image,mem_erase,mem_univ,and_true,mem_singleton]
        constructor
        · rintro ⟨rfl|rfl|⟨t,_,rfl⟩,hc⟩
          · rfl
          · rw [hpt] at hc; exact (by decide : (1:Fin 3) ≠ 0) hc |>.elim
          · rw [hpt] at hc; exact (by decide : (2:Fin 3) ≠ 0) hc |>.elim
        rintro rfl; exact ⟨Or.inl rfl,hpt 0 _⟩
      rw [he]; simp
    · change ((V i).filter (fun x => grid 3 b x = 1)).card = _
      have he : (V i).filter (fun x => grid 3 b x = 1) = {p1} := by
        ext x
        simp only [V,mem_filter,mem_insert,mem_image,mem_erase,mem_univ,and_true,mem_singleton]
        constructor
        · rintro ⟨rfl|rfl|⟨t,_,rfl⟩,hc⟩
          · rw [hpt] at hc; exact (by decide : (0:Fin 3) ≠ 1) hc |>.elim
          · rfl
          · rw [hpt] at hc; exact (by decide : (2:Fin 3) ≠ 1) hc |>.elim
        rintro rfl; exact ⟨Or.inr (Or.inl rfl),hpt 1 _⟩
      rw [he]; simp
    · change ((V i).filter (fun x => grid 3 b x = 2)).card = _
      have he : (V i).filter (fun x => grid 3 b x = 2) =
          (univ.erase ⟨i.val,by omega⟩).image (pt 2) := by
        ext x
        simp only [V,mem_filter,mem_insert,mem_image,mem_erase,mem_univ,and_true]
        constructor
        · rintro ⟨rfl|rfl|h,hc⟩
          · rw [hpt] at hc; exact (by decide : (0:Fin 3) ≠ 2) hc |>.elim
          · rw [hpt] at hc; exact (by decide : (1:Fin 3) ≠ 2) hc |>.elim
          · exact h
        rintro ⟨t,ht,rfl⟩; exact ⟨Or.inr (Or.inr ⟨t,ht,rfl⟩),hpt 2 _⟩
      have hi : Function.Injective (pt 2) :=
        fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2
      rw [he,card_image_of_injective _ hi,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      simp
  refine ⟨V,?_,?_,?_⟩
  · intro i l eq
    have hmem : pt 2 ⟨i.val,by omega⟩ ∉ V i := by
      simp only [V,mem_insert,mem_image,mem_erase,mem_univ,and_true]
      rintro (e|e|⟨t,ht,e⟩)
      · have := congrArg (grid 3 b) e; rw [hpt,hpt] at this; exact (by decide : (2:Fin 3) ≠ 0) this
      · have := congrArg (grid 3 b) e; rw [hpt,hpt] at this; exact (by decide : (2:Fin 3) ≠ 1) this
      exact ht (Prod.mk.inj (finProdFinEquiv.injective e)).2
    rw [eq] at hmem
    by_contra hne
    apply hmem
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨⟨i.val,by omega⟩,mem_erase.mpr ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)),mem_univ _⟩,rfl⟩
  · intro i
    rw [card_eq_sum_card_fiberwise (f:=grid 3 b) (s:=V i) (t:=univ) (fun _ _ => mem_univ _),
      Fin.sum_univ_three,hfib i 0,hfib i 1,hfib i 2]
    simp; omega
  intro i
  have hc := collapse (grid 3 b) (V i)
  rw [Fin.sum_univ_three,hfib i 0,hfib i 1,hfib i 2] at hc
  simp only [↓reduceIte,Fin.isValue,show (1:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide,pow_one] at hc
  have hw : W (grid 3 b) (V i) = 1 + 2^(b-1) := by unfold W; omega
  rw [hw,Nat.add_modEq_left_iff]
  exact Nat.pow_dvd_pow 2 (by omega)

#print axioms optional_size
#print axioms optional_good
#print axioms changes_bound
#print axioms core_protected
#print axioms core_joined
#print axioms core_invariant
#print axioms global_edge_connected
#print axioms distinct_markers
end OMA.S_half_connected_spanning_subgraphs.Dense
