import DenseFamily
import StableArrays

/-! Adversarial near-half families satisfying all local fault-tolerance,
all-sublist integer proximity, high minimum degree, global edge-connectivity,
and prescribed even low binary digits simultaneously, while missing exact half
on every sublist. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dense
open SimpleGraph Finset Stars Tests Multi Tune Bags Colors FairStates Dom Retain
open scoped Classical
variable {n r j : ℕ}

def liftFan (r : ℕ) (V : Fans n j) : Fans (n+r) j :=
  fun i => (V i).image (old n r)

lemma liftFan_card (r : ℕ) (V : Fans n j) (i : Fin j) :
    (liftFan r V i).card = (V i).card :=
  card_image_of_injective _ (old n r).injective

lemma liftFan_comp {j' : ℕ} (r : ℕ) (V : Fans n j) (f : Fin j' ↪ Fin j) :
    (liftFan r V) ∘ f = liftFan r (V ∘ f) := rfl

def assocEquiv (n r j : ℕ) : Fin ((n+r)+j) ≃ Fin (n+(r+j)) :=
  (finSumFinEquiv (m:=n+r) (n:=j)).symm.trans
    (((Equiv.sumCongr (finSumFinEquiv (m:=n) (n:=r)).symm (Equiv.refl (Fin j))).trans
      (Equiv.sumAssoc (Fin n) (Fin r) (Fin j))).trans
      ((Equiv.sumCongr (Equiv.refl (Fin n)) (finSumFinEquiv (m:=r) (n:=j))).trans
        (finSumFinEquiv (m:=n) (n:=r+j))))

lemma assoc_old_old (x : Fin n) :
    assocEquiv n r j (old (n+r) j (old n r x)) = old n (r+j) x := by
  change finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _
    (Sum.map finSumFinEquiv.symm id (finSumFinEquiv.symm (Fin.castAdd j (Fin.castAdd r x)))))) =
    Fin.castAdd (r+j) x
  rw [finSumFinEquiv_symm_apply_castAdd]
  simp only [Sum.map_inl,finSumFinEquiv_symm_apply_castAdd,Equiv.sumAssoc_apply_inl_inl,id_eq,
    finSumFinEquiv_apply_left]

lemma assoc_old_tip (i : Fin r) :
    assocEquiv n r j (old (n+r) j (tip n r i)) = tip n (r+j) (old r j i) := by
  change finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _
    (Sum.map finSumFinEquiv.symm id (finSumFinEquiv.symm (Fin.castAdd j (Fin.natAdd n i)))))) =
    Fin.natAdd n (Fin.castAdd j i)
  rw [finSumFinEquiv_symm_apply_castAdd]
  simp only [Sum.map_inl,finSumFinEquiv_symm_apply_natAdd,Equiv.sumAssoc_apply_inl_inr,
    Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]

lemma assoc_tip (l : Fin j) :
    assocEquiv n r j (tip (n+r) j l) = tip n (r+j) (tip r j l) := by
  change finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _
    (Sum.map finSumFinEquiv.symm id (finSumFinEquiv.symm (Fin.natAdd (n+r) l))))) =
    Fin.natAdd n (Fin.natAdd r l)
  rw [finSumFinEquiv_symm_apply_natAdd]
  simp only [Sum.map_inr,id_eq,Equiv.sumAssoc_apply_inr,finSumFinEquiv_apply_right]

lemma assoc_attach (G : SimpleGraph (Fin n)) (A : Fans n r) (V : Fans n j) :
    (Stars.attach G (stack A V)).comap (assocEquiv n r j) =
      Stars.attach (Stars.attach G A) (liftFan r V) := by
  ext u v
  simp only [comap_adj]
  obtain ⟨u'|l,rfl⟩ := (finSumFinEquiv (m:=n+r) (n:=j)).surjective u
  · obtain ⟨x|i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=r)).surjective u'
    · obtain ⟨v'|w,rfl⟩ := (finSumFinEquiv (m:=n+r) (n:=j)).surjective v
      · obtain ⟨y|k,rfl⟩ := (finSumFinEquiv (m:=n) (n:=r)).surjective v'
        · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (old n r x)))
              (assocEquiv n r j (old (n+r) j (old n r y))) ↔
            (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (old n r x)) (old (n+r) j (old n r y))
          rw [assoc_old_old,assoc_old_old]
          have hlhs : (Stars.attach G (stack A V)).Adj (old n (r+j) x) (old n (r+j) y) ↔
              G.Adj x y := by
            constructor
            · rintro (he|he)
              · exact SimpleGraph.map_adj_apply.mp he
              obtain ⟨z,_,h|h⟩ := Bundle.at_link he
              · exact (apart _ _ h.2).elim
              exact (apart _ _ h.2).elim
            exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)
          have hrhs : (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (old n r x)) (old (n+r) j (old n r y)) ↔ G.Adj x y := by
            constructor
            · rintro (he|he)
              · rcases SimpleGraph.map_adj_apply.mp he with h1|h1
                · exact SimpleGraph.map_adj_apply.mp h1
                obtain ⟨z,_,h|h⟩ := Bundle.at_link h1
                · exact (apart _ _ h.2).elim
                exact (apart _ _ h.2).elim
              obtain ⟨z,_,h|h⟩ := Bundle.at_link he
              · exact (apart _ _ h.2).elim
              exact (apart _ _ h.2).elim
            exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr
              (Or.inl (SimpleGraph.map_adj_apply.mpr he)))
          exact hlhs.trans hrhs.symm
        · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (old n r x)))
              (assocEquiv n r j (old (n+r) j (tip n r k))) ↔
            (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (old n r x)) (old (n+r) j (tip n r k))
          rw [assoc_old_old,assoc_old_tip,adj_comm,adj_tip,on_left,adj_comm]
          have hrhs : (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (tip n r k)) (old (n+r) j (old n r x)) ↔
              (Stars.attach G A).Adj (tip n r k) (old n r x) := by
            constructor
            · rintro (he|he)
              · exact SimpleGraph.map_adj_apply.mp he
              obtain ⟨z,_,h|h⟩ := Bundle.at_link he
              · exact (apart _ _ h.2).elim
              exact (apart _ _ h.2).elim
            exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)
          rw [hrhs,adj_tip]
          constructor
          · rintro ⟨a,ha,e⟩
            exact ⟨a,ha,congrArg (old n r) ((old n (r+j)).injective e)⟩
          rintro ⟨a,ha,e⟩
          exact ⟨a,ha,congrArg (old n (r+j)) ((old n r).injective e)⟩
      · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (old n r x)))
            (assocEquiv n r j (tip (n+r) j w)) ↔
          (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
            (old (n+r) j (old n r x)) (tip (n+r) j w)
        rw [assoc_old_old,assoc_tip,adj_comm,adj_tip,on_right,adj_comm,adj_tip]
        constructor
        · rintro ⟨a,ha,e⟩
          have ax : a = x := (old n (r+j)).injective e
          exact ⟨old n r x,mem_image.mpr ⟨x,ax ▸ ha,rfl⟩,rfl⟩
        rintro ⟨z,hz,e⟩
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact ⟨a,ha,congrArg (old n (r+j)) ((old n r).injective ((old (n+r) j).injective e))⟩
    · obtain ⟨v'|w,rfl⟩ := (finSumFinEquiv (m:=n+r) (n:=j)).surjective v
      · obtain ⟨y|k,rfl⟩ := (finSumFinEquiv (m:=n) (n:=r)).surjective v'
        · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (tip n r i)))
              (assocEquiv n r j (old (n+r) j (old n r y))) ↔
            (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (tip n r i)) (old (n+r) j (old n r y))
          rw [assoc_old_tip,assoc_old_old,adj_tip,on_left]
          have hrhs : (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (tip n r i)) (old (n+r) j (old n r y)) ↔
              (Stars.attach G A).Adj (tip n r i) (old n r y) := by
            constructor
            · rintro (he|he)
              · exact SimpleGraph.map_adj_apply.mp he
              obtain ⟨z,_,h|h⟩ := Bundle.at_link he
              · exact (apart _ _ h.2).elim
              exact (apart _ _ h.2).elim
            exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)
          rw [hrhs,adj_tip]
          constructor
          · rintro ⟨a,ha,e⟩
            exact ⟨a,ha,congrArg (old n r) ((old n (r+j)).injective e)⟩
          rintro ⟨a,ha,e⟩
          exact ⟨a,ha,congrArg (old n (r+j)) ((old n r).injective e)⟩
        · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (tip n r i)))
              (assocEquiv n r j (old (n+r) j (tip n r k))) ↔
            (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
              (old (n+r) j (tip n r i)) (old (n+r) j (tip n r k))
          rw [assoc_old_tip,assoc_old_tip,adj_tip]
          constructor
          · rintro ⟨a,_,e⟩; exact (apart a _ e).elim
          rintro (he|he)
          · obtain ⟨a,_,e⟩ := (adj_tip _ _ _ _).mp (SimpleGraph.map_adj_apply.mp he)
            exact (apart a _ e).elim
          obtain ⟨z,_,h|h⟩ := Bundle.at_link he
          · exact (apart _ _ h.2).elim
          exact (apart _ _ h.2).elim
      · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (old (n+r) j (tip n r i)))
            (assocEquiv n r j (tip (n+r) j w)) ↔
          (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
            (old (n+r) j (tip n r i)) (tip (n+r) j w)
        rw [assoc_old_tip,assoc_tip,adj_tip,adj_comm,adj_tip]
        constructor
        · rintro ⟨a,_,e⟩; exact (apart a _ e).elim
        rintro ⟨z,hz,e⟩
        obtain ⟨a,_,rfl⟩ := mem_image.mp hz
        exact (apart a _ ((old (n+r) j).injective e)).elim
  · obtain ⟨v'|w,rfl⟩ := (finSumFinEquiv (m:=n+r) (n:=j)).surjective v
    · obtain ⟨y|k,rfl⟩ := (finSumFinEquiv (m:=n) (n:=r)).surjective v'
      · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (tip (n+r) j l))
            (assocEquiv n r j (old (n+r) j (old n r y))) ↔
          (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
            (tip (n+r) j l) (old (n+r) j (old n r y))
        rw [assoc_tip,assoc_old_old,adj_tip,on_right,adj_tip]
        constructor
        · rintro ⟨a,ha,e⟩
          have ay : a = y := (old n (r+j)).injective e
          exact ⟨old n r y,mem_image.mpr ⟨y,ay ▸ ha,rfl⟩,rfl⟩
        rintro ⟨z,hz,e⟩
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact ⟨a,ha,congrArg (old n (r+j)) ((old n r).injective ((old (n+r) j).injective e))⟩
      · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (tip (n+r) j l))
            (assocEquiv n r j (old (n+r) j (tip n r k))) ↔
          (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
            (tip (n+r) j l) (old (n+r) j (tip n r k))
        rw [assoc_tip,assoc_old_tip,adj_tip,adj_tip]
        constructor
        · rintro ⟨a,_,e⟩; exact (apart a _ e).elim
        rintro ⟨z,hz,e⟩
        obtain ⟨a,_,rfl⟩ := mem_image.mp hz
        exact (apart a _ ((old (n+r) j).injective e)).elim
    · change (Stars.attach G (stack A V)).Adj (assocEquiv n r j (tip (n+r) j l))
          (assocEquiv n r j (tip (n+r) j w)) ↔
        (Stars.attach (Stars.attach G A) (liftFan r V)).Adj
          (tip (n+r) j l) (tip (n+r) j w)
      rw [assoc_tip,assoc_tip,adj_tip,adj_tip]
      constructor
      · rintro ⟨a,_,e⟩; exact (apart a _ e).elim
      rintro ⟨z,_,e⟩; exact (apart z _ e).elim

lemma rel_comap {N : ℕ} (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) :
    rel (G.comap e) = rel G := by
  unfold rel pr
  change (connectingCount (G.comap e) : ℝ) / (2:ℝ)^(G.comap e).edgeSet.ncard =
    (connectingCount G : ℝ) / (2:ℝ)^G.edgeSet.ncard
  rw [Decompose.relabel_count,Decompose.relabel_edges]

theorem choose_param (p j d t q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 16 ≤ m ∧ p+1 ≤ m ∧ j ≤ m ∧ d < m ∧ t < m ∧
      step m < ε ∧ step m < 1/(2*(q:ℝ)) := by
  obtain ⟨m₁,hm₁⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ) < 1 by norm_num)
  let m := max (max (max 16 (p+1)) (max j (max (d+1) (t+1)))) (max m₁ (2*q))
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmq : 2*q ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmp : p+1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmj : j ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdt : max (d+1) (t+1) ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨m,hm16,hmp,hmj,by omega,by omega,?_,?_⟩
  · exact (step_mono hm1).trans_lt (by simpa only [step,one_div_pow] using hm₁)
  have hlt : 2*q < 2^m := (Nat.lt_two_pow_self (n:=2*q)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hmq)
  have hltR : 2*(q:ℝ) < (2:ℝ)^m := by exact_mod_cast hlt
  have hpos : (0:ℝ) < 2*(q:ℝ) := by positivity
  simpa only [step,one_div_pow] using one_div_lt_one_div_of_lt hpos hltR

theorem simultaneous_family (p j d t q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε)
    (y : ℝ) (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ (m r : ℕ) (a : Fin (8*m)) (T : Fans (3*(8*m)) r) (V : Fans (3*(8*m)) j),
      16 ≤ m ∧ p+1 ≤ m ∧ j ≤ m ∧ d < m ∧ t < m ∧
      step m < ε ∧ step m < 1/(2*(q:ℝ)) ∧
      Function.Injective V ∧ (∀ i, (V i).card = 8*m+1) ∧
      ∀ z : ℕ, ∃ U : Fans (3*(8*m)) p, Fixed U (8*m) ∧
        let b := 8*m
        let r' := 3*b*2*(p+1)+(r+p)
        let A := batch (p+1) (grid 3 b) (point a) (stack T U)
        let Hcore := host A
        let H := host (stack A V)
        let I := optional r' j (3*b)
        let L := liftFan r' V
        j < 3*b+(r'+j) ∧ Hcore.Connected ∧ (∀ i, d < (L i).card) ∧
        Good H d j I ∧ Joined H I ∧ Local.Protected H I t ∧ Local.Invariant H I t ∧
        pr H (Dom.changes I) < ε ∧
        (∀ D : SimpleGraph (Fin (3*b+(r'+j))), D.edgeSet.ncard ≤ t → (H \ D).Connected) ∧
        ∀ (j' : ℕ) (f : Fin j' ↪ Fin j),
          let W := L ∘ f
          let HW := Stars.attach Hcore W
          d < HW.minDegree ∧ y-step m ≤ rel HW ∧ rel HW < y+step m ∧
          connectingCount HW ≡ 2*z [MOD 2^(p+1)] ∧
          2*score Hcore (freq W) ≠ stateCount Hcore W ∧
          ¬IsHalfConnected HW := by
  obtain ⟨m,hm,hp,hj,hd,ht,hstepε,hstepq⟩ := choose_param p j d t q hq ε hε
  let b := 8*m
  let s := max 2 (max (d+1) (t+1))
  have hs : 2 ≤ s := le_max_left _ _
  have hsm : s ≤ m := by omega
  have hb : 8*m ≤ b := le_rfl
  have hb' : b ≤ 8*m*m := by
    change 8*m ≤ 8*m*m
    exact Nat.le_mul_of_pos_right _ (by omega)
  let a : Fin b := ⟨0,by omega⟩
  obtain ⟨r,T,hr,hselect⟩ := select_data a hm hb hb' hp hs hsm hy hy'
  obtain ⟨V,hVinj,hVcard,hVmod⟩ := distinct_markers hm rfl hp hj
  refine ⟨m,r,a,T,V,hm,hp,hj,hd,ht,hstepε,hstepq,hVinj,hVcard,?_⟩
  intro z
  obtain ⟨U,hU,hdata⟩ := hselect z
  let r' := 3*b*2*(p+1)+(r+p)
  let A := batch (p+1) (grid 3 b) (point a) (stack T U)
  let Hcore := host A
  let H := host (stack A V)
  let I := optional r' j (3*b)
  let L := liftFan r' V
  have hVge : ∀ i, 8*m ≤ (V i).card := fun i => by rw [hVcard i]; omega
  have hAdeg : ∀ i : Fin r', s ≤ (A i).card := by
    let V0 : Fans (3*b) 0 := Fin.elim0
    have h0 := (hdata 0 (Nat.zero_le m) V0 (fun i => i.elim0) (fun i => i.elim0)).1
    intro i
    have hd := SimpleGraph.minDegree_le_degree
      (host (combined (p+1) (grid 3 b) (point a) T U V0)) (tip (3*b) (r'+0) (old r' 0 i))
    have hdeg_eq : (host (combined (p+1) (grid 3 b) (point a) T U V0)).degree
        (tip (3*b) (r'+0) (old r' 0 i)) = (A i).card := by
      unfold host combined
      rw [degree_tip,on_left]
    exact h0.trans (hd.trans_eq hdeg_eq)
  have hAgt : ∀ i : Fin r', t < (A i).card := fun i => (by omega : t < s).trans_le (hAdeg i)
  have hVgt_d : ∀ i : Fin j, d < (V i).card := fun i => by rw [hVcard i]; omega
  have hVgt_t : ∀ i : Fin j, t < (V i).card := fun i => by rw [hVcard i]; omega
  have hHcore_conn : Hcore.Connected := by
    have h0 := global_edge_connected (t:=0) (by omega) A (Fin.elim0 : Fans (3*b) 0)
      (fun i => (by omega : 0 < s).trans_le (hAdeg i)) (fun i => i.elim0) ⊥ (by simp)
    have hconn0 : (host (stack A (Fin.elim0 : Fans (3*b) 0))).Connected :=
      h0.mono (show host (stack A (Fin.elim0 : Fans (3*b) 0)) \ ⊥ ≤
        host (stack A (Fin.elim0 : Fans (3*b) 0)) from fun _ _ f => f.1)
    have hconn1 : (Stars.attach Hcore (liftFan r' (Fin.elim0 : Fans (3*b) 0))).Connected := by
      have heq : (host (stack A (Fin.elim0 : Fans (3*b) 0))).comap (assocEquiv (3*b) r' 0) =
          Stars.attach Hcore (liftFan r' (Fin.elim0 : Fans (3*b) 0)) :=
        assoc_attach (graph (grid 3 b)) A (Fin.elim0 : Fans (3*b) 0)
      rw [← heq]
      exact (Iso.comap (assocEquiv (3*b) r' 0) _).connected_iff.mpr hconn0
    have hcast : ∀ (G : SimpleGraph (Fin (3*b+r'))) (W : Fans (3*b+r') 0),
        (Stars.attach G W).comap (finCongr (by omega : 3*b+r' = 3*b+r'+0)) = G := by
      intro G W
      ext u v
      simp only [comap_adj]
      have hfc (x : Fin (3*b+r')) : finCongr (by omega : 3*b+r' = 3*b+r'+0) x = old (3*b+r') 0 x := by
        ext; rfl
      rw [hfc,hfc]
      constructor
      · rintro (he|he)
        · exact SimpleGraph.map_adj_apply.mp he
        obtain ⟨z,_,h|h⟩ := Bundle.at_link he
        · exact (apart _ _ h.2).elim
        exact (apart _ _ h.2).elim
      exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)
    rw [← hcast Hcore (liftFan r' (Fin.elim0 : Fans (3*b) 0))]
    exact (Iso.comap (finCongr (by omega : 3*b+r' = 3*b+r'+0)) _).connected_iff.mpr hconn1
  refine ⟨U,hU,?_⟩
  dsimp only
  refine ⟨by omega,hHcore_conn,fun i => by rw [liftFan_card]; exact hVgt_d i,
    optional_good _ A V hVgt_d,
    core_joined (by omega) A (fun i => (by omega : 0 < s).trans_le (hAdeg i)) V,
    core_protected (by omega) A V,
    core_invariant (by omega) A V hVgt_t,
    (changes_bound hm hb hb' hj (point a 0) A V hVge).trans_lt hstepε,
    global_edge_connected (by omega) A V hAgt hVgt_t,?_⟩
  intro j' f
  have hj' : j' ≤ m := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective f f.injective).trans (by simpa using hj)
  have hsub := hdata j' hj' (V ∘ f) (fun i => hVge (f i)) (fun i => hVmod (f i))
  dsimp only at hsub
  have hiso : (host (combined (p+1) (grid 3 b) (point a) T U (V ∘ f))).comap
      (assocEquiv (3*b) r' j') = Stars.attach Hcore (L ∘ f) :=
    assoc_attach (graph (grid 3 b)) A (V ∘ f)
  have hcount : connectingCount (Stars.attach Hcore (L ∘ f)) =
      connectingCount (host (combined (p+1) (grid 3 b) (point a) T U (V ∘ f))) := by
    rw [← hiso,Decompose.relabel_count]
  have hrel : rel (Stars.attach Hcore (L ∘ f)) =
      rel (host (combined (p+1) (grid 3 b) (point a) T U (V ∘ f))) := by
    rw [← hiso,rel_comap]
  have hnhalf : ¬IsHalfConnected (Stars.attach Hcore (L ∘ f)) := by
    rw [← hiso,Decompose.relabel_half]
    exact hsub.2.2.2.2
  have hmin : d < (Stars.attach Hcore (L ∘ f)).minDegree := by
    let e := assocEquiv (3*b) r' j'
    let G₁ := Stars.attach Hcore (L ∘ f)
    let G₂ := host (combined (p+1) (grid 3 b) (point a) T U (V ∘ f))
    let φ : G₁ ≃g G₂ :=
      { toEquiv := e
        map_rel_iff' := fun {u v} => by
          have hh := congrArg (fun K => K.Adj u v) hiso
          exact Iff.of_eq hh }
    have hd_ge : G₂.minDegree ≤ G₁.minDegree := by
      let : Nonempty (Fin ((3*b+r')+j')) := ⟨old (3*b+r') j' (old (3*b) r' (point a 0))⟩
      apply SimpleGraph.le_minDegree_of_forall_le_degree
      intro v
      exact (SimpleGraph.minDegree_le_degree G₂ (φ v)).trans_eq (φ.degree_eq v)
    exact ((by omega : d < s).trans_le hsub.1).trans_le hd_ge
  have hneq : 2 * score Hcore (freq (L ∘ f)) ≠ stateCount Hcore (L ∘ f) := by
    intro he
    apply hnhalf
    unfold IsHalfConnected
    have hcv := count_value (old (3*b) r' (point a 0)) Hcore (L ∘ f)
    have hsv := size_value Hcore (L ∘ f)
    dsimp only [stateCount] at he
    rw [← hcv,← hsv] at he
    exact_mod_cast he
  refine ⟨hmin,hrel ▸ hsub.2.1,hrel ▸ hsub.2.2.1,hcount ▸ hsub.2.2.2.1,hneq,hnhalf⟩

theorem misses_all_conditions (p j d t q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m n : ℕ) (Hcore : SimpleGraph (Fin n)) (L : Fans n j)
      (H : SimpleGraph (Fin (n+j))) (I : Finset (Fin (n+j))),
      16 ≤ m ∧ j < n+j ∧ Hcore.Connected ∧ (∀ i, d < (L i).card) ∧
      (∀ i, d < (H.degree (tip n j i))) ∧
      Good H d j I ∧ Joined H I ∧ Local.Protected H I t ∧ Local.Invariant H I t ∧
      pr H (Dom.changes I) < ε ∧
      (∀ D : SimpleGraph (Fin (n+j)), D.edgeSet.ncard ≤ t → (H \ D).Connected) ∧
      (∀ j' (f : Fin j' ↪ Fin j),
        let W := L ∘ f
        let HW := Stars.attach Hcore W
        d < HW.minDegree ∧
        |rel HW - 1/2| ≤ step m ∧
        (q:ℤ) * |2 * score Hcore (freq W) - stateCount Hcore W| < stateCount Hcore W ∧
        (2:ℤ)^(p+2) ∣ 2 * score Hcore (freq W) ∧
        (2:ℤ)^(p+2) ∣ stateCount Hcore W ∧
        2 * score Hcore (freq W) ≠ stateCount Hcore W ∧
        ¬IsHalfConnected HW) ∧
      ¬IsHalfConnected H := by
  obtain ⟨m,r,a,T,V,hm,hp,hj,hd,ht,hstepε,hstepq,_,hVcard,hgen⟩ :=
    simultaneous_family p j d t q hq ε hε (1/2) (by norm_num) (by norm_num)
  obtain ⟨U,hU,hprops⟩ := hgen 0
  let b := 8*m
  let r' := 3*b*2*(p+1)+(r+p)
  let A := batch (p+1) (grid 3 b) (point a) (stack T U)
  let Hcore := host A
  let Hraw := host (stack A V)
  let L := liftFan r' V
  let H := Stars.attach Hcore L
  let e := assocEquiv (3*b) r' j
  have hiso : Hraw.comap e = H := assoc_attach (graph (grid 3 b)) A V
  let I : Finset (Fin ((3*b+r')+j)) := (optional r' j (3*b)).map e.symm.toEmbedding
  have hI_eq : I = univ.image (fun i : Fin j => tip (3*b+r') j i) := by
    ext x
    simp only [I,optional,mem_map,mem_image,mem_univ,true_and,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      refine ⟨i,?_⟩
      have := assoc_tip (n:=3*b) (r:=r') (j:=j) i
      exact e.injective (by rw [e.apply_symm_apply,this])
    rintro ⟨i,rfl⟩
    refine ⟨tip (3*b) (r'+j) (tip r' j i),⟨i,rfl⟩,?_⟩
    exact e.injective (by rw [e.apply_symm_apply,assoc_tip])
  have hmap_adj (u v) : H.Adj u v ↔ Hraw.Adj (e u) (e v) := by
    rw [← hiso,comap_adj]
  have hI_mem (x) : x ∈ I ↔ e x ∈ optional r' j (3*b) := by
    simp only [I,mem_map,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y,hy,rfl⟩; rwa [e.apply_symm_apply]
    intro hx; exact ⟨e x,hx,e.symm_apply_apply x⟩
  have hIcard : I.card = j := by rw [hI_eq,card_image_of_injective _ (tip _ _).injective,card_univ,Fintype.card_fin]
  obtain ⟨hord,hconn,hLdeg,hgood,hjoin,hprot,hinv,hpr,heconn,hsuball⟩ := hprops
  have hgoodH : Good H d j I := by
    refine ⟨fun x hx y hy he => hgood.1 _ ((hI_mem x).mp hx) _ ((hI_mem y).mp hy) ((hmap_adj x y).mp he),
      hIcard,fun x hx => ?_⟩
    have hd_eq : H.degree x = Hraw.degree (e x) := by
      let φ : H ≃g Hraw :=
        { toEquiv := e
          map_rel_iff' := fun {u v} => (hmap_adj u v).symm }
      exact (φ.degree_eq x).symm
    rw [hd_eq]; exact hgood.2.2 _ ((hI_mem x).mp hx)
  have hrest_reach (D : SimpleGraph (Fin ((3*b+r')+j))) (u v) :
      (rest (H \ D) I).Reachable u v ↔
        (rest (Hraw \ D.comap e.symm) (optional r' j (3*b))).Reachable (e u) (e v) := by
    let φ : rest (H \ D) I ≃g rest (Hraw \ D.comap e.symm) (optional r' j (3*b)) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} => by
          change (Hraw.Adj (e x) (e y) ∧ ¬D.Adj (e.symm (e x)) (e.symm (e y))) ∧
              e x ∉ optional r' j (3*b) ∧ e y ∉ optional r' j (3*b) ↔
            (H.Adj x y ∧ ¬D.Adj x y) ∧ x ∉ I ∧ y ∉ I
          rw [e.symm_apply_apply,e.symm_apply_apply,hmap_adj,hI_mem,hI_mem] }
    exact φ.reachable_iff.symm
  have hjoinH : Joined H I := by
    intro x hx y hy
    have he := hjoin _ (fun h => hx ((hI_mem x).mpr h)) _ (fun h => hy ((hI_mem y).mpr h))
    have h1 := (hrest_reach ⊥ x y).mpr (by simpa using he)
    exact h1.mono (show rest (H \ ⊥) I ≤ rest H I from fun _ _ f => ⟨f.1.1,f.2⟩)
  have hprotH : Local.Protected H I t := by
    intro v hv x y ex ey D hd
    have hd' : (D.comap e.symm).edgeSet.ncard ≤ t :=
      (Decompose.relabel_edges D e.symm).trans_le hd
    exact (hrest_reach D x y).mpr (hprot _ ((hI_mem v).mp hv) _ _
      ((hmap_adj v x).mp ex) ((hmap_adj v y).mp ey) (D.comap e.symm) hd')
  have hinvH : Local.Invariant H I t := by
    apply Local.keep_decision (by
      refine ⟨hgoodH.1,hgoodH.2.1,fun x hx => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hI_eq ▸ hx)
      rw [degree_tip,liftFan_card,hVcard i]; omega) (by omega) hprotH
  have hprH : pr H (Dom.changes I) < ε := by
    have heq : pr H (Dom.changes I) = pr Hraw (Dom.changes (optional r' j (3*b))) := by
      unfold pr Join.ways
      rw [← hiso,Decompose.relabel_edges]
      congr 1
      norm_cast
      refine Set.ncard_congr (fun (F : SimpleGraph _) _ => F.comap e.symm) ?_ ?_ ?_
      · rintro F ⟨hle,⟨J,hJ,hne⟩⟩
        refine ⟨fun u v h => by
          have hh := hle h
          simpa only [comap_adj,e.apply_symm_apply] using hh,J.map e.toEmbedding,?_,?_⟩
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
          exact (hI_mem x).mp (hJ hx)
        · let φ : F ≃g F.comap e.symm := (Iso.comap e.symm F).symm
          have hrc : F.Connected ↔ (F.comap e.symm).Connected := φ.connected_iff
          have hrj : Joined F J ↔ Joined (F.comap e.symm) (J.map e.toEmbedding) := by
            let ψ : rest F J ≃g rest (F.comap e.symm) (J.map e.toEmbedding) :=
              { toEquiv := e
                map_rel_iff' := fun {x y} => by
                  change (F.Adj (e.symm (e x)) (e.symm (e y))) ∧
                      e x ∉ J.map e.toEmbedding ∧ e y ∉ J.map e.toEmbedding ↔
                    F.Adj x y ∧ x ∉ J ∧ y ∉ J
                  simp [e.symm_apply_apply] }
            constructor
            · intro h u hu v hv
              obtain ⟨x,rfl⟩ := e.surjective u
              obtain ⟨y,rfl⟩ := e.surjective v
              exact ψ.reachable_iff.mpr (h x (fun hx => hu (mem_map.mpr ⟨x,hx,rfl⟩))
                y (fun hy => hv (mem_map.mpr ⟨y,hy,rfl⟩)))
            · intro h x hx y hy
              exact ψ.reachable_iff.mp (h (e x) (by simp [hx]) (e y) (by simp [hy]))
          intro hc; exact hne (hrc.trans (hc.trans hrj.symm))
      · intro F₁ F₂ _ _ h; rw [← Decompose.back F₁ e.symm,← Decompose.back F₂ e.symm,h]
      · rintro F ⟨hle,⟨J,hJ,hne⟩⟩
        refine ⟨F.comap e,⟨fun _ _ h => hle h,J.map e.symm.toEmbedding,?_,?_⟩,
          Decompose.back F e⟩
        · intro x hx
          obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
          exact (hI_mem _).mpr (by change e (e.symm y) ∈ _; rw [e.apply_symm_apply]; exact hJ hy)
        · have hrc : (F.comap e).Connected ↔ F.Connected := (Iso.comap e F).connected_iff
          have hrj : Joined (F.comap e) (J.map e.symm.toEmbedding) ↔ Joined F J := by
            let ψ : rest (F.comap e) (J.map e.symm.toEmbedding) ≃g rest F J :=
              { toEquiv := e
                map_rel_iff' := fun {x y} => by
                  change F.Adj (e x) (e y) ∧ e x ∉ J ∧ e y ∉ J ↔
                    F.Adj (e x) (e y) ∧ x ∉ J.map e.symm.toEmbedding ∧ y ∉ J.map e.symm.toEmbedding
                  simp only [mem_map,Equiv.coe_toEmbedding]
                  constructor
                  · rintro ⟨hf,hx,hy⟩
                    exact ⟨hf,fun ⟨u,hu,eu⟩ => hx (by rwa [← eu,e.apply_symm_apply]),
                      fun ⟨v,hv,ev⟩ => hy (by rwa [← ev,e.apply_symm_apply])⟩
                  rintro ⟨hf,hx,hy⟩
                  exact ⟨hf,fun h => hx ⟨e x,h,e.symm_apply_apply x⟩,
                    fun h => hy ⟨e y,h,e.symm_apply_apply y⟩⟩ }
            constructor
            · intro h u hu v hv
              obtain ⟨x,rfl⟩ := e.surjective u
              obtain ⟨y,rfl⟩ := e.surjective v
              exact ψ.reachable_iff.mpr (h x (by
                simp only [mem_map,Equiv.coe_toEmbedding]
                rintro ⟨w,hw,ew⟩; exact hu (by rwa [← ew,e.apply_symm_apply]))
                y (by
                simp only [mem_map,Equiv.coe_toEmbedding]
                rintro ⟨w,hw,ew⟩; exact hv (by rwa [← ew,e.apply_symm_apply])))
            · intro h x hx y hy
              exact ψ.reachable_iff.mp (h (e x) (fun h' => hx (mem_map.mpr ⟨e x,h',e.symm_apply_apply x⟩))
                (e y) (fun h' => hy (mem_map.mpr ⟨e y,h',e.symm_apply_apply y⟩)))
          intro hc; exact hne (hrc.symm.trans (hc.trans hrj))
    rw [heq]; exact hpr
  have heconnH : ∀ D : SimpleGraph (Fin ((3*b+r')+j)), D.edgeSet.ncard ≤ t → (H \ D).Connected := by
    intro D hd
    have hd' : (D.comap e.symm).edgeSet.ncard ≤ t :=
      (Decompose.relabel_edges D e.symm).trans_le hd
    let φ : H \ D ≃g Hraw \ D.comap e.symm :=
      { toEquiv := e
        map_rel_iff' := fun {x y} => by
          change Hraw.Adj (e x) (e y) ∧ ¬D.Adj (e.symm (e x)) (e.symm (e y)) ↔
            H.Adj x y ∧ ¬D.Adj x y
          rw [e.symm_apply_apply,e.symm_apply_apply,hmap_adj] }
    exact φ.connected_iff.mpr (heconn (D.comap e.symm) hd')
  have hcore_edges : 2*(p+1)+1 ≤ Hcore.edgeSet.ncard := by
    have hb0 := big_graph (point a 0) (p+1) (grid 3 b) (point_right a) T U
    have hre := (exact_reorder (point a 0) (p+1) (grid 3 b) (point a) T U (Fin.elim0 : Fans (3*b) 0)).2
    have hst : (host (combined (p+1) (grid 3 b) (point a) T U (Fin.elim0 : Fans (3*b) 0))).edgeSet.ncard =
        Hcore.edgeSet.ncard := by
      have h0 : (host (stack A (Fin.elim0 : Fans (3*b) 0))).comap (assocEquiv (3*b) r' 0) =
          Stars.attach Hcore (liftFan r' (Fin.elim0 : Fans (3*b) 0)) :=
        assoc_attach (graph (grid 3 b)) A (Fin.elim0 : Fans (3*b) 0)
      calc (host (combined (p+1) (grid 3 b) (point a) T U (Fin.elim0 : Fans (3*b) 0))).edgeSet.ncard
          = ((host (stack A (Fin.elim0 : Fans (3*b) 0))).comap (assocEquiv (3*b) r' 0)).edgeSet.ncard :=
            (Decompose.relabel_edges _ (assocEquiv (3*b) r' 0)).symm
        _ = (Stars.attach Hcore (liftFan r' (Fin.elim0 : Fans (3*b) 0))).edgeSet.ncard := by rw [h0]
        _ = Hcore.edgeSet.ncard := by rw [size_value]; simp [edges,freq]
    have heq_as : (assembled (p+1) (grid 3 b) (point a) (stack T (Fin.elim0 : Fans (3*b) 0)) U).edgeSet.ncard =
        (assembled (p+1) (grid 3 b) (point a) T U).edgeSet.ncard := by
      unfold assembled
      apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
      dsimp only
      rw [total,total,
        batch_prod _ _ _ _ (fun S => (2:ℕ)^S.card),
        batch_prod _ _ _ _ (fun S => (2:ℕ)^S.card),
        stack_prod _ _ (fun S => (2:ℕ)^S.card),
        stack_prod _ _ (fun S => (2:ℕ)^S.card),
        stack_prod _ _ (fun S => (2:ℕ)^S.card)]
      simp
    rw [← hst]
    exact (hb0.trans_eq heq_as.symm).trans_eq hre.symm
  refine ⟨m,3*b+r',Hcore,L,H,I,hm,by omega,hconn,hLdeg,
    fun i => by rw [degree_tip,liftFan_card,hVcard i]; omega,
    hgoodH,hjoinH,hprotH,hinvH,hprH,heconnH,?_,?_⟩
  · intro j' f
    obtain ⟨hmin,hlo,hhi,hmod,hneq,hnh⟩ := hsuball j' f
    have habs : |rel (Stars.attach Hcore (L ∘ f)) - 1/2| ≤ step m :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hq_err : (q:ℤ) * |2 * score Hcore (freq (L ∘ f)) - stateCount Hcore (L ∘ f)| <
        stateCount Hcore (L ∘ f) := by
      have h1 := integer_error (habs.trans_lt hstepq) hq
      dsimp only [stateCount]
      rw [← count_value (old (3*b) r' (point a 0)),← size_value]
      exact h1
    have hdvd1 : (2:ℤ)^(p+2) ∣ 2 * score Hcore (freq (L ∘ f)) := by
      rw [mul_zero] at hmod
      have h0 : 2^(p+1) ∣ connectingCount (Stars.attach Hcore (L ∘ f)) :=
        Nat.modEq_zero_iff_dvd.mp hmod
      have h1 : 2^(p+2) ∣ 2 * connectingCount (Stars.attach Hcore (L ∘ f)) := by
        rw [pow_succ' 2 (p+1)]
        exact Nat.mul_dvd_mul_left 2 h0
      rw [← count_value (old (3*b) r' (point a 0))]
      exact_mod_cast h1
    have hdvd2 : (2:ℤ)^(p+2) ∣ stateCount Hcore (L ∘ f) := by
      dsimp only [stateCount]
      have hle : p+2 ≤ Hcore.edgeSet.ncard + edges (freq (L ∘ f)) := by omega
      exact_mod_cast Nat.pow_dvd_pow 2 hle
    exact ⟨hmin,habs,hq_err,hdvd1,hdvd2,hneq,hnh⟩
  · have hfull := (hsuball j (Function.Embedding.refl (Fin j))).2.2.2.2.2
    exact hfull

#print axioms assoc_attach
#print axioms choose_param
#print axioms simultaneous_family
#print axioms misses_all_conditions
end OMA.S_half_connected_spanning_subgraphs.Dense
