import StarFormula

/-! Exact preservation of proper chromatic partition counts under joining a
graph with a nonempty independent set, yielding an infinite family of
non-half-connected graphs H ∨ I_k whenever χ(H) = 2^s - 1 and H has an odd
number of unlabeled proper (2^s - 1)-colorings. Concrete families include
K_{2^s - 1} ∨ I_k (for all s ≥ 2, k ≥ 1) and odd-cycle joins C_{2t+1} ∨ I_k
(for all t ≥ 1, k ≥ 1). -/
namespace OMA.S_half_connected_spanning_subgraphs.Joins
open SimpleGraph Finset Colors Stars
open scoped Classical

def joinInd {r : ℕ} (H : SimpleGraph (Fin r)) (k : ℕ) : SimpleGraph (Fin (r + k)) :=
  Stars.attach H (fun _ : Fin k => (univ : Finset (Fin r)))

lemma attach_adj_tip {r k : ℕ} (G : SimpleGraph (Fin r)) (S : Fans r k) (i : Fin k)
    (v : Fin (r + k)) :
    (Stars.attach G S).Adj (tip r k i) v ↔ ∃ x ∈ S i, old r k x = v := by
  constructor
  · rintro (he | he)
    · obtain ⟨x, y, _, hx, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact (apart x i hx).elim
    · obtain ⟨⟨j, x⟩, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := Bundle.at_link he
      · exact (apart x i h1.symm).elim
      · have hij : i = j := (tip r k).injective h2
        subst j
        exact ⟨x, (mem_sigma.mp hz).2, h1.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hp : (Bundle.links base apex (univ.sigma S)).Adj (base ⟨i, x⟩) (apex ⟨i, x⟩) :=
      Bundle.present (mem_sigma.mpr ⟨mem_univ i, hx⟩) (apart x i)
    exact Or.inr hp.symm

lemma joinInd_edge_card {r : ℕ} (H : SimpleGraph (Fin r)) (k : ℕ) :
    (joinInd H k).edgeSet.ncard = H.edgeSet.ncard + k * r := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  dsimp only [joinInd]
  rw [Stars.total, prod_const, card_univ, Fintype.card_fin, card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm r k, ← pow_add]

lemma joinInd_adj_old_old {r k : ℕ} (H : SimpleGraph (Fin r)) (x y : Fin r) :
    (joinInd H k).Adj (old r k x) (old r k y) ↔ H.Adj x y := by
  constructor
  · rintro (he | he)
    · exact SimpleGraph.map_adj_apply.mp he
    obtain ⟨z, _, h | h⟩ := Bundle.at_link he
    · exact (apart _ _ h.2).elim
    · exact (apart _ _ h.2).elim
  exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)

lemma joinInd_adj_tip_old {r k : ℕ} (H : SimpleGraph (Fin r)) (i : Fin k) (x : Fin r) :
    (joinInd H k).Adj (tip r k i) (old r k x) :=
  (attach_adj_tip H (fun _ : Fin k => (univ : Finset (Fin r))) i (old r k x)).mpr
    ⟨x, mem_univ x, rfl⟩

lemma joinInd_not_adj_tip_tip {r k : ℕ} (H : SimpleGraph (Fin r)) (i j : Fin k) :
    ¬ (joinInd H k).Adj (tip r k i) (tip r k j) := by
  rw [joinInd, attach_adj_tip]
  rintro ⟨x, _, he⟩
  exact apart x j he

lemma internal_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p : Partition n) :
    internal G p = 0 ↔ ∀ x y, G.Adj x y → ¬ p.r x y := by
  unfold internal
  rw [Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x y hxy hrel
    exact h s(x, y) ((mem_edgeSet _).mpr ⟨hxy, hrel⟩)
  · intro h e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ⟨hxy, hrel⟩ := (mem_edgeSet _).mp he
      exact h x y hxy hrel

lemma blocks_of_surj {n q : ℕ} (p : Partition n) (c : Fin n → Fin q)
    (hker : Setoid.ker c = p) (hsurj : Function.Surjective c) :
    blocks p = q := by
  have he : ∀ i j, p.r i j ↔ c i = c j := by rw [← hker]; exact fun _ _ => Iff.rfl
  let f : Quotient p → Fin q := Quotient.lift c (fun i j h => (he i j).mp h)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
      exact Quotient.sound ((he i j).mpr hxy)
    · intro y
      obtain ⟨i, rfl⟩ := hsurj y
      exact ⟨Quotient.mk p i, rfl⟩
  unfold blocks
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

lemma joinInd_atLeast {r k a : ℕ} (H : SimpleGraph (Fin r)) (hk : 0 < k)
    (hH : AtLeast H a) : AtLeast (joinInd H k) (a + 1) := by
  intro V hV c hc
  let t0 : Fin (r + k) := tip r k ⟨0, hk⟩
  let W := {v : V // v ≠ c t0}
  have hcW : ∀ x : Fin r, c (old r k x) ≠ c t0 :=
    fun x => (hc _ _ (joinInd_adj_tip_old H ⟨0, hk⟩ x)).symm
  let c' : Fin r → W := fun x => ⟨c (old r k x), hcW x⟩
  have hprop : ∀ x y, H.Adj x y → c' x ≠ c' y := by
    intro x y hxy he
    exact hc _ _ ((joinInd_adj_old_old H x y).mpr hxy) (congrArg Subtype.val he)
  have hle : a ≤ Fintype.card W := hH W c' hprop
  have hcard : Fintype.card W + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v = c t0)
    have h2 : Fintype.card {v : V // v = c t0} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c t0⟩
    change Fintype.card W = _ at h1
    omega
  omega

@[instance_reducible]
def extendPart {r k : ℕ} (p : Partition r) : Partition (r + k) where
  r u v :=
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | .inl x, .inl y => p.r x y
    | .inr _, .inr _ => True
    | _, _ => False
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u; cases finSumFinEquiv.symm u <;> simp
    · intro u v h
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        simp only [hu, hv] at h ⊢
      · exact p.symm h
    · intro u v w h1 h2
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        cases hw : finSumFinEquiv.symm w <;> simp only [hu, hv, hw] at h1 h2 ⊢
      · exact p.trans h1 h2

lemma extendPart_old_old {r k : ℕ} (p : Partition r) (x y : Fin r) :
    (extendPart (k:=k) p).r (old r k x) (old r k y) ↔ p.r x y := by
  change (match finSumFinEquiv.symm (Fin.castAdd k x), finSumFinEquiv.symm (Fin.castAdd k y) with
    | .inl x, .inl y => p.r x y | .inr _, .inr _ => True | _, _ => False) ↔ p.r x y
  simp only [finSumFinEquiv_symm_apply_castAdd]

lemma extendPart_tip_tip {r k : ℕ} (p : Partition r) (i j : Fin k) :
    (extendPart (k:=k) p).r (tip r k i) (tip r k j) := by
  change (match finSumFinEquiv.symm (Fin.natAdd r i), finSumFinEquiv.symm (Fin.natAdd r j) with
    | .inl x, .inl y => p.r x y | .inr _, .inr _ => True | _, _ => False)
  simp only [finSumFinEquiv_symm_apply_natAdd]

lemma extendPart_old_tip {r k : ℕ} (p : Partition r) (x : Fin r) (i : Fin k) :
    ¬ (extendPart (k:=k) p).r (old r k x) (tip r k i) := by
  change ¬ (match finSumFinEquiv.symm (Fin.castAdd k x), finSumFinEquiv.symm (Fin.natAdd r i) with
    | .inl x, .inl y => p.r x y | .inr _, .inr _ => True | _, _ => False)
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, not_false_eq_true]

lemma extendPart_blocks {r k : ℕ} (p : Partition r) (hk : 0 < k) :
    blocks (extendPart (k:=k) p) = blocks p + 1 := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  let : Fintype (Quotient (extendPart (k:=k) p)) := Fintype.ofFinite _
  let g : Quotient p ⊕ Unit → Quotient (extendPart (k:=k) p) :=
    Sum.elim (Quotient.lift (fun x => Quotient.mk _ (old r k x))
      (fun x y h => Quotient.sound ((extendPart_old_old p x y).mpr h)))
      (fun _ => Quotient.mk _ (tip r k ⟨0, hk⟩))
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      rcases a with a | _ <;> rcases b with b | _
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        exact congrArg Sum.inl (Quotient.sound ((extendPart_old_old p x y).mp (Quotient.exact hab)))
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        exact (extendPart_old_tip p x ⟨0, hk⟩ (Quotient.exact hab)).elim
      · obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        exact (extendPart_old_tip p y ⟨0, hk⟩ ((extendPart p).symm (Quotient.exact hab))).elim
      · rfl
    · intro z
      obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
      obtain ⟨x | i, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective u
      · exact ⟨.inl (Quotient.mk p x), rfl⟩
      · exact ⟨.inr (), Quotient.sound (extendPart_tip_tip p ⟨0, hk⟩ i)⟩
  unfold blocks
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]

theorem properCount_join {r k a : ℕ} (H : SimpleGraph (Fin r)) (hk : 0 < k)
    (hH : AtLeast H a) :
    properCount (joinInd H k) (a + 1) = properCount H a := by
  unfold properCount
  symm
  refine Set.ncard_congr (fun (p : Partition r) _ => extendPart (k:=k) p) ?_ ?_ ?_
  · intro p ⟨hpb, hpi⟩
    refine ⟨by rw [extendPart_blocks p hk, hpb], ?_⟩
    rw [internal_eq_zero_iff] at hpi ⊢
    intro u v huv hrel
    obtain ⟨x | i, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective u <;>
    obtain ⟨y | j, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective v
    · exact hpi x y ((joinInd_adj_old_old H x y).mp huv) ((extendPart_old_old p x y).mp hrel)
    · exact extendPart_old_tip p x j hrel
    · exact extendPart_old_tip p y i ((extendPart p).symm hrel)
    · exact joinInd_not_adj_tip_tip H i j huv
  · intro p1 p2 _ _ he
    apply Setoid.ext
    intro x y
    have hxy := Setoid.ext_iff.mp he (old r k x) (old r k y)
    rwa [extendPart_old_old, extendPart_old_old] at hxy
  · intro q ⟨hqb, hqi⟩
    rw [internal_eq_zero_iff] at hqi
    let p : Partition r :=
      { r := fun x y => q.r (old r k x) (old r k y)
        iseqv := ⟨fun x => q.refl _, fun h => q.symm h, fun h1 h2 => q.trans h1 h2⟩ }
    have hpi : internal H p = 0 := by
      rw [internal_eq_zero_iff]
      intro x y hxy hrel
      exact hqi _ _ ((joinInd_adj_old_old H x y).mpr hxy) hrel
    let : Fintype (Quotient p) := Fintype.ofFinite _
    let : Fintype (Quotient q) := Fintype.ofFinite _
    have hp_ge : a ≤ blocks p := by
      unfold blocks
      rw [Nat.card_eq_fintype_card]
      exact hH (Quotient p) (Quotient.mk p) (fun x y hxy hrel =>
        hqi _ _ ((joinInd_adj_old_old H x y).mpr hxy) (Quotient.exact (s:=p) hrel))
    let t0 : Fin (r + k) := tip r k ⟨0, hk⟩
    let qt0 : Quotient q := Quotient.mk q t0
    let emb : Quotient p → {z : Quotient q // z ≠ qt0} :=
      Quotient.lift
        (fun x => ⟨Quotient.mk q (old r k x), fun he =>
          hqi t0 (old r k x) (joinInd_adj_tip_old H ⟨0, hk⟩ x) (q.symm (Quotient.exact he))⟩)
        (fun x y h => Subtype.ext (Quotient.sound h))
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective v
      have hqeq : Quotient.mk q (old r k x) = Quotient.mk q (old r k y) := congrArg Subtype.val huv
      exact Quotient.sound (show p.r x y from Quotient.exact (s:=q) hqeq)
    have hcard_rest : Fintype.card {z : Quotient q // z ≠ qt0} = a := by
      have h1 := Fintype.card_subtype_compl (fun z : Quotient q => z = qt0)
      have h2 : Fintype.card {z : Quotient q // z = qt0} = 1 := Fintype.card_unique
      have hqcard : Fintype.card (Quotient q) = a + 1 := by
        unfold blocks at hqb; rwa [Nat.card_eq_fintype_card] at hqb
      change Fintype.card {z : Quotient q // z ≠ qt0} = Fintype.card (Quotient q) -
        Fintype.card {z : Quotient q // z = qt0} at h1
      rw [h2, hqcard] at h1; exact h1
    have hp_le : blocks p ≤ a := by
      unfold blocks
      rw [Nat.card_eq_fintype_card, ← hcard_rest]
      exact Fintype.card_le_of_injective emb hemb_inj
    have hpb : blocks p = a := le_antisymm hp_le hp_ge
    have hemb_surj : Function.Surjective emb := by
      have hcard_eq : Fintype.card (Quotient p) = Fintype.card {z : Quotient q // z ≠ qt0} := by
        rw [hcard_rest]; unfold blocks at hpb; rwa [Nat.card_eq_fintype_card] at hpb
      exact ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩).2
    have htip_eq (i : Fin k) : q.r (tip r k i) t0 := by
      by_contra hne
      obtain ⟨u, hu⟩ := hemb_surj ⟨Quotient.mk q (tip r k i), fun h => hne (Quotient.exact h)⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      exact hqi (tip r k i) (old r k x) (joinInd_adj_tip_old H i x)
        (q.symm (Quotient.exact (congrArg Subtype.val hu)))
    refine ⟨p, ⟨hpb, hpi⟩, ?_⟩
    apply Setoid.ext
    intro u v
    obtain ⟨x | i, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective u <;>
    obtain ⟨y | j, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective v
    · exact extendPart_old_old p x y
    · refine ⟨fun h => (extendPart_old_tip p x j h).elim, fun h => ?_⟩
      exact (hqi (tip r k j) (old r k x) (joinInd_adj_tip_old H j x) (q.symm h)).elim
    · refine ⟨fun h => (extendPart_old_tip p y i ((extendPart p).symm h)).elim, fun h => ?_⟩
      exact (hqi (tip r k i) (old r k y) (joinInd_adj_tip_old H i y) h).elim
    · exact ⟨fun _ => q.trans (htip_eq i) (q.symm (htip_eq j)),
        fun _ => extendPart_tip_tip p i j⟩

theorem odd_join_not_half {r k a s : ℕ} (H : SimpleGraph (Fin r))
    (hs : 0 < s) (hk : 0 < k) (ha : a + 1 = 2 ^ s) (hH : AtLeast H a)
    (hodd : Odd (properCount H a))
    (hedge : cost a + 2 ≤ H.edgeSet.ncard + k * r) :
    ¬ IsHalfConnected (joinInd H k) := by
  intro hc
  have hG : AtLeast (joinInd H k) (a + 1) := joinInd_atLeast H hk hH
  have hdiv : 2 ^ (cost a + 1) ∣ connectingCount (joinInd H k) := by
    have h2 : 2 ^ (cost a + 2) ∣ 2 * connectingCount (joinInd H k) := by
      rw [hc, joinInd_edge_card]
      exact Nat.pow_dvd_pow 2 hedge
    rwa [pow_succ' 2 (cost a + 1), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
  have h2p : 2 ∣ properCount (joinInd H k) (a + 1) :=
    (more_bit (tip r k ⟨0, hk⟩) hs ha hG).mp hdiv
  rw [properCount_join H hk hH] at h2p
  rw [Nat.odd_iff] at hodd
  omega

lemma top_properCount (a : ℕ) : properCount (⊤ : SimpleGraph (Fin a)) a = 1 := by
  unfold properCount
  have he : {p : Partition a | blocks p = a ∧ internal (⊤ : SimpleGraph (Fin a)) p = 0} =
      {(⊥ : Partition a)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hpi⟩
      rw [internal_eq_zero_iff] at hpi
      apply Setoid.ext
      intro x y
      exact ⟨fun h => by by_contra hne; exact hpi x y hne h, fun h => h ▸ p.refl x⟩
    · rintro rfl
      refine ⟨?_, ?_⟩
      · unfold blocks
        let e : Quotient (⊥ : Partition a) ≃ Fin a :=
          ⟨Quotient.lift id (fun _ _ h => h), Quotient.mk _,
            fun z => by obtain ⟨x, rfl⟩ := Quotient.mk_surjective z; rfl, fun _ => rfl⟩
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [internal_eq_zero_iff]
        exact fun _ _ hne h => hne h
  rw [he, Set.ncard_singleton]

lemma top_edge_card (a : ℕ) : (⊤ : SimpleGraph (Fin a)).edgeSet.ncard = a * (a - 1) / 2 := by
  have hd : ∀ v : Fin a, (⊤ : SimpleGraph (Fin a)).degree v = a - 1 := by
    intro v
    have h := (⊤ : SimpleGraph (Fin a)).card_neighborFinset_eq_degree (v:=v)
    have hs : (⊤ : SimpleGraph (Fin a)).neighborFinset v = univ.erase v := by
      ext u; simp [ne_comm]
    rw [← h, hs, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hsum := (⊤ : SimpleGraph (Fin a)).sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, edgeFinset_card] at hsum
  have hsum' : a * (a - 1) = 2 * (⊤ : SimpleGraph (Fin a)).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact hsum
  have hev : Even (a * (a - 1)) := by
    rcases Nat.even_or_odd a with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]; exact ⟨u * (u + u - 1), by ring⟩
    · rw [hu, show 2 * u + 1 - 1 = 2 * u by omega]; exact ⟨(2 * u + 1) * u, by ring⟩
  obtain ⟨w, hw⟩ := hev
  omega

/-- No complete split graph K_{2^s - 1} ∨ I_k is half-connected for any s ≥ 2 and k ≥ 1. -/
theorem complete_odd_pow2_join_not_half {s k : ℕ} (hs : 2 ≤ s) (hk : 0 < k) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin (2 ^ s - 1))) k) := by
  let a := 2 ^ s - 1
  have ha3 : 3 ≤ a := by
    have : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
    omega
  have ha_eq : a + 1 = 2 ^ s := by
    have := Nat.two_pow_pos s; omega
  have hcost : cost a + 2 ≤ (⊤ : SimpleGraph (Fin a)).edgeSet.ncard + k * a := by
    have hcp := cost_peak ha_eq
    have he := top_edge_card a
    have hkm : a ≤ k * a := Nat.le_mul_of_pos_left a hk
    omega
  exact odd_join_not_half (⊤ : SimpleGraph (Fin a)) (by omega) hk ha_eq
    (clique_atLeast id (fun _ _ h => h))
    (by rw [top_properCount]; exact ⟨0, rfl⟩)
    hcost

/-- Odd cycle C_n with n = 2t + 1 (t ≥ 1). -/
def oddCycle (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) where
  Adj i j := i ≠ j ∧ (j.val = (i.val + 1) % (2 * t + 1) ∨ i.val = (j.val + 1) % (2 * t + 1))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma oddCycle_atLeast (t : ℕ) (ht : 1 ≤ t) : AtLeast (oddCycle t) 3 := by
  intro V hV c hc
  by_contra! hlt
  have hcard : Fintype.card V ≤ 2 := by omega
  let v0 : Fin (2 * t + 1) := ⟨0, by omega⟩
  have hstep : ∀ m : ℕ, (hm : m < 2 * t + 1) →
      (Even m → c ⟨m, hm⟩ = c v0) ∧ (Odd m → c ⟨m, hm⟩ ≠ c v0) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ => rfl, fun h => by obtain ⟨u, hu⟩ := h; omega⟩
    | succ m ih =>
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have hadj : (oddCycle t).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
        ⟨fun he => by have := congrArg Fin.val he; dsimp only at this; omega,
          Or.inl (by simp [Nat.mod_eq_of_lt hm])⟩
      have hne : c ⟨m + 1, hm⟩ ≠ c ⟨m, by omega⟩ := (hc _ _ hadj).symm
      constructor
      · intro hme
        have hmo : Odd m := by obtain ⟨u, hu⟩ := hme; exact ⟨u - 1, by omega⟩
        have hneq := iho hmo
        by_contra hbad
        let f : Fin 3 → V := ![c v0, c ⟨m, by omega⟩, c ⟨m + 1, hm⟩]
        have hfinj : Function.Injective f := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by
            dsimp only [f]
            first | exact hneq.symm | exact Ne.symm hbad | exact hneq | exact hne.symm
                  | exact hbad | exact hne)
        have := Fintype.card_le_of_injective f hfinj
        simp only [Fintype.card_fin] at this
        omega
      · intro hmo
        have hme : Even m := by obtain ⟨u, hu⟩ := hmo; exact ⟨u, by omega⟩
        rw [← ihe hme]; exact hne
  have heq : c ⟨2 * t, by omega⟩ = c v0 := (hstep (2 * t) (by omega)).1 ⟨t, by omega⟩
  have hadj : (oddCycle t).Adj ⟨2 * t, by omega⟩ v0 :=
    ⟨fun he => by have := congrArg Fin.val he; dsimp only [v0] at this; omega,
      Or.inl (by change 0 = (2 * t + 1) % (2 * t + 1); simp)⟩
  exact hc _ _ hadj heq

mutual
def pathSame : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 * pathDiff (m + 1)
def pathDiff : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => pathSame (m + 1) + pathDiff (m + 1)
end

lemma pathDiff_odd : ∀ m : ℕ, 2 ≤ m → Odd (pathDiff m)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => ⟨0, by simp [pathDiff, pathSame]⟩
  | m + 3, _ => by
    have ih := pathDiff_odd (m + 2) (by omega)
    rw [pathDiff, pathSame]
    obtain ⟨u, hu⟩ := ih
    rw [hu]
    exact ⟨pathDiff (m + 1) + u, by ring⟩

lemma oddCycle_path_card (m : ℕ) (hm : 1 ≤ m) (target : Fin 3) :
    {c : Fin m → Fin 3 | c ⟨0, hm⟩ = 0 ∧ c ⟨m - 1, by omega⟩ = target ∧
      ∀ i : ℕ, (hi : i + 1 < m) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}.ncard =
    if target = 0 then pathSame m else pathDiff m := by
  induction m generalizing target with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases target
      · have hset : {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 0 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩} =
            {fun _ => (0 : Fin 3)} := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h0, _, _⟩; funext i; fin_cases i; exact h0
          · rintro rfl; exact ⟨rfl, rfl, fun _ hi => by omega⟩
        change {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 0 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}.ncard = _
        rw [hset, Set.ncard_singleton]; simp [pathSame]
      · have hset : {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 1 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩} = ∅ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, h1, _⟩; rw [h0] at h1; exact absurd h1 (by decide)
        change {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 1 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}.ncard = _
        rw [hset, Set.ncard_empty]; simp [pathDiff]
      · have hset : {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 2 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩} = ∅ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, h1, _⟩; rw [h0] at h1; exact absurd h1 (by decide)
        change {c : Fin 1 → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨0, by omega⟩ = 2 ∧
            ∀ i : ℕ, (hi : i + 1 < 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}.ncard = _
        rw [hset, Set.ncard_empty]; simp [pathDiff]
    | succ m =>
      let S (x : Fin 3) := {c : Fin (m + 1) → Fin 3 | c ⟨0, by omega⟩ = 0 ∧
        c ⟨m, by omega⟩ = x ∧ ∀ i : ℕ, (hi : i + 1 < m + 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}
      let T := {c : Fin (m + 2) → Fin 3 | c ⟨0, by omega⟩ = 0 ∧
        c ⟨m + 1, by omega⟩ = target ∧
        ∀ i : ℕ, (hi : i + 1 < m + 2) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}
      let Tsplit (x : Fin 3) := {c : Fin (m + 2) → Fin 3 | c ∈ T ∧ c ⟨m, by omega⟩ = x}
      have hdisj (x y : Fin 3) (hxy : x ≠ y) : Disjoint (Tsplit x) (Tsplit y) :=
        Set.disjoint_left.mpr fun _ hx hy => hxy (hx.2.symm.trans hy.2)
      have hunion : T = (Tsplit 0 ∪ Tsplit 1) ∪ Tsplit 2 := by
        ext c; simp only [Tsplit, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hc
          rcases (show c ⟨m, by omega⟩ = 0 ∨ c ⟨m, by omega⟩ = 1 ∨ c ⟨m, by omega⟩ = 2 by
            generalize c ⟨m, by omega⟩ = v; fin_cases v <;> simp) with h | h | h
          · exact Or.inl (Or.inl ⟨hc, h⟩)
          · exact Or.inl (Or.inr ⟨hc, h⟩)
          · exact Or.inr ⟨hc, h⟩
        · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
      have hcard_split (x : Fin 3) :
          (Tsplit x).ncard = if x = target then 0 else (S x).ncard := by
        split_ifs with hxt
        · subst x
          have hempty : Tsplit target = ∅ := by
            ext c; simp only [Tsplit, T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, ht, hp⟩, hm'⟩
            exact hp m (by omega) (hm'.trans ht.symm)
          rw [hempty, Set.ncard_empty]
        · refine Set.ncard_congr (fun c _ => fun i : Fin (m + 1) => c ⟨i.val, by omega⟩)
            ?_ ?_ ?_
          · intro c ⟨⟨h0, _, hp⟩, hmx⟩
            exact ⟨h0, hmx, fun i hi => hp i (by omega)⟩
          · intro c1 c2 ⟨⟨_, ht1, _⟩, _⟩ ⟨⟨_, ht2, _⟩, _⟩ heq
            funext i
            by_cases hi : i.val < m + 1
            · exact congrFun heq ⟨i.val, hi⟩
            · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
              rw [hi_eq, ht1, ht2]
          · intro c' ⟨h0, hmx, hp⟩
            let c : Fin (m + 2) → Fin 3 := fun i =>
              if hi : i.val < m + 1 then c' ⟨i.val, hi⟩ else target
            refine ⟨c, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
            · simp only [c, show 0 < m + 1 by omega, ↓reduceDIte]; exact h0
            · simp only [c, show ¬(m + 1 < m + 1) by omega, ↓reduceDIte]
            · intro j hj
              by_cases hjm : j + 1 < m + 1
              · simp only [c, show j < m + 1 by omega, hjm, ↓reduceDIte]; exact hp j hjm
              · have hjeq : j = m := by omega
                subst hjeq
                have hc1 : c ⟨j, by omega⟩ = x := by
                  simp only [c, Nat.lt_succ_self, ↓reduceDIte]; exact hmx
                have hc2 : c ⟨j + 1, hj⟩ = target := by
                  simp only [c, Nat.lt_irrefl, ↓reduceDIte]
                rw [hc1, hc2]; exact hxt
            · simp only [c, show m < m + 1 by omega, ↓reduceDIte]; exact hmx
            · funext i; simp only [c, i.isLt, ↓reduceDIte]
      have htot : T.ncard = (Tsplit 0).ncard + (Tsplit 1).ncard + (Tsplit 2).ncard := by
        rw [hunion, Set.ncard_union_eq (Disjoint.union_left (hdisj 0 2 (by decide))
            (hdisj 1 2 (by decide))) (Set.toFinite _) (Set.toFinite _),
          Set.ncard_union_eq (hdisj 0 1 (by decide)) (Set.toFinite _) (Set.toFinite _)]
      change T.ncard = _
      rw [htot, hcard_split 0, hcard_split 1, hcard_split 2]
      have h0 := ih (by omega) 0
      have h1 := ih (by omega) 1
      have h2 := ih (by omega) 2
      change (S 0).ncard = _ at h0
      change (S 1).ncard = _ at h1
      change (S 2).ncard = _ at h2
      rw [h0, h1, h2]
      rcases (show target = 0 ∨ target = 1 ∨ target = 2 by
        fin_cases target <;> simp) with rfl | rfl | rfl
      · simp only [show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, pathSame]
        omega
      · simp only [show (0 : Fin 3) ≠ 1 by decide,
          show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, pathDiff]
        omega
      · simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, pathDiff]
        omega

lemma cycle_surj_of_proper {t : ℕ} (ht : 1 ≤ t) {c : Fin (2 * t + 1) → Fin 3}
    (h0 : c ⟨0, by omega⟩ = 0) (h1 : c ⟨2 * t, by omega⟩ = 1)
    (hp : ∀ i : ℕ, (hi : i + 1 < 2 * t + 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩) :
    (∀ i j, (oddCycle t).Adj i j → c i ≠ c j) ∧ Function.Surjective c := by
  have hprop : ∀ i j, (oddCycle t).Adj i j → c i ≠ c j := by
    intro i j hij
    rcases hij.2 with h | h
    · by_cases hi : i.val < 2 * t
      · have e2 : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by rw [h, Nat.mod_eq_of_lt (by omega)])
        rw [e2]; exact hp i.val (by omega)
      · have hi' : i = ⟨2 * t, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [h, show i.val + 1 = 2 * t + 1 by have := i.isLt; omega, Nat.mod_self])
        rw [hi', hj', h1, h0]; decide
    · by_cases hj : j.val < 2 * t
      · have e1 : i = ⟨j.val + 1, by omega⟩ := Fin.ext (by rw [h, Nat.mod_eq_of_lt (by omega)])
        rw [e1]; exact (hp j.val (by omega)).symm
      · have hj' : j = ⟨2 * t, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [h, show j.val + 1 = 2 * t + 1 by have := j.isLt; omega, Nat.mod_self])
        rw [hi', hj', h0, h1]; decide
  have hsurj : Function.Surjective c := by
    by_contra hns
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨w, hw⟩ := hns
    let W := {v : Fin 3 // v ≠ w}
    have := oddCycle_atLeast t ht W (fun i => ⟨c i, hw i⟩)
      (fun i j hij he => hprop i j hij (congrArg Subtype.val he))
    have hcW : Fintype.card W = 2 := by
      have h1 := Fintype.card_subtype_compl (fun v : Fin 3 => v = w)
      have h2 : Fintype.card {v : Fin 3 // v = w} = 1 := Fintype.card_unique
      change Fintype.card W = Fintype.card (Fin 3) - Fintype.card {v : Fin 3 // v = w} at h1
      rw [h2, Fintype.card_fin] at h1; exact h1
    omega
  exact ⟨hprop, hsurj⟩

lemma oddCycle_properCount (t : ℕ) (ht : 1 ≤ t) :
    properCount (oddCycle t) 3 = pathDiff (2 * t + 1) := by
  let S := {c : Fin (2 * t + 1) → Fin 3 | c ⟨0, by omega⟩ = 0 ∧ c ⟨2 * t, by omega⟩ = 1 ∧
    ∀ i : ℕ, (hi : i + 1 < 2 * t + 1) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩}
  have hS : S.ncard = pathDiff (2 * t + 1) := by
    have h := oddCycle_path_card (2 * t + 1) (by omega) 1
    simpa only [show (2 * t + 1) - 1 = 2 * t by omega,
      show (1 : Fin 3) ≠ 0 by decide, if_false] using h
  rw [← hS]
  unfold properCount
  symm
  refine Set.ncard_congr (fun c _ => Setoid.ker c) ?_ ?_ ?_
  · intro c ⟨h0, h1, hp⟩
    obtain ⟨hprop, hsurj⟩ := cycle_surj_of_proper ht h0 h1 hp
    exact ⟨blocks_of_surj _ c rfl hsurj, (internal_eq_zero_iff _ _).mpr hprop⟩
  · intro c1 c2 ⟨h10, h11, _⟩ ⟨h20, h21, _⟩ hker
    have heq (i j) : c1 i = c1 j ↔ c2 i = c2 j := Setoid.ext_iff.mp hker i j
    have hv (i : Fin (2 * t + 1)) : c1 i = c2 i := by
      rcases (show c1 i = 0 ∨ c1 i = 1 ∨ c1 i = 2 by
        generalize c1 i = v; fin_cases v <;> simp) with h | h | h
      · rw [h, ((heq i ⟨0, by omega⟩).mp (h.trans h10.symm)).trans h20]
      · rw [h, ((heq i ⟨2 * t, by omega⟩).mp (h.trans h11.symm)).trans h21]
      · have hne0 : c2 i ≠ 0 := fun hc => by
          have := (heq i ⟨0, by omega⟩).mpr (hc.trans h20.symm)
          rw [h, h10] at this; exact absurd this (by decide)
        have hne1 : c2 i ≠ 1 := fun hc => by
          have := (heq i ⟨2 * t, by omega⟩).mpr (hc.trans h21.symm)
          rw [h, h11] at this; exact absurd this (by decide)
        rw [h]
        generalize c2 i = v at hne0 hne1 ⊢
        fin_cases v <;> simp_all
    funext i; exact hv i
  · intro p ⟨hpb, hpi⟩
    rw [internal_eq_zero_iff] at hpi
    let : Fintype (Quotient p) := Fintype.ofFinite _
    have hqcard : Fintype.card (Quotient p) = 3 := by
      unfold blocks at hpb; rwa [Nat.card_eq_fintype_card] at hpb
    let e0 : Quotient p ≃ Fin 3 := Fintype.equivFinOfCardEq hqcard
    let a0 := e0 (Quotient.mk p ⟨0, by omega⟩)
    let a1 := e0 (Quotient.mk p ⟨2 * t, by omega⟩)
    have hne01 : a0 ≠ a1 := by
      intro he
      have hrel := Quotient.exact (e0.injective he)
      exact hpi ⟨0, by omega⟩ ⟨2 * t, by omega⟩
        ⟨fun he => by have := congrArg Fin.val he; dsimp only at this; omega,
          Or.inr (by change 0 = (2 * t + 1) % (2 * t + 1); simp)⟩ hrel
    let a2 : Fin 3 := if a0 ≠ 0 ∧ a1 ≠ 0 then 0 else if a0 ≠ 1 ∧ a1 ≠ 1 then 1 else 2
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := fun x => if x = a0 then 0 else if x = a1 then 1 else 2
        invFun := ![a0, a1, a2]
        left_inv := fun x => by
          have hfin : ∀ u v y : Fin 3, u ≠ v →
              (![u, v, if u ≠ 0 ∧ v ≠ 0 then (0 : Fin 3) else if u ≠ 1 ∧ v ≠ 1 then 1 else 2])
                (if y = u then 0 else if y = v then 1 else 2) = y := by decide
          exact hfin a0 a1 x hne01
        right_inv := fun y => by
          have hfin : ∀ u v z : Fin 3, u ≠ v →
              (let w := (![u, v, if u ≠ 0 ∧ v ≠ 0 then (0 : Fin 3) else if u ≠ 1 ∧ v ≠ 1 then 1 else 2]) z
               if w = u then (0 : Fin 3) else if w = v then 1 else 2) = z := by decide
          exact hfin a0 a1 y hne01 }
    let c : Fin (2 * t + 1) → Fin 3 := fun i => σ (e0 (Quotient.mk p i))
    refine ⟨c, ⟨?_, ?_, ?_⟩, ?_⟩
    · show σ a0 = 0; simp [σ]
    · show σ a1 = 1; simp [σ, hne01.symm]
    · intro i hi hc
      have hrel : p.r ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
        Quotient.exact (e0.injective (σ.injective hc))
      exact hpi ⟨i, by omega⟩ ⟨i + 1, hi⟩
        ⟨fun he => by have := congrArg Fin.val he; dsimp only at this; omega,
          Or.inl (by simp [Nat.mod_eq_of_lt hi])⟩ hrel
    · apply Setoid.ext
      intro x y
      change σ (e0 (Quotient.mk p x)) = σ (e0 (Quotient.mk p y)) ↔ p.r x y
      rw [σ.injective.eq_iff, e0.injective.eq_iff]
      exact ⟨Quotient.exact, Quotient.sound⟩

lemma oddCycle_edges_ge (t : ℕ) (ht : 1 ≤ t) :
    3 ≤ (oddCycle t).edgeSet.ncard := by
  have he : ∀ i : Fin 3,
      (oddCycle t).Adj ⟨i.val, by omega⟩ ⟨(i.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩ :=
    fun i => ⟨fun he => by
      have hv : i.val = (i.val + 1) % (2 * t + 1) := congrArg Fin.val he
      by_cases hi : i.val + 1 < 2 * t + 1
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · rw [show i.val + 1 = 2 * t + 1 by omega, Nat.mod_self] at hv; omega, Or.inl rfl⟩
  let g : Fin 3 → (oddCycle t).edgeSet := fun i =>
    ⟨s(⟨i.val, by omega⟩, ⟨(i.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩),
      (mem_edgeSet _).mpr (he i)⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hs : s((⟨i.val, by omega⟩ : Fin (2 * t + 1)),
        ⟨(i.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩) =
        s(⟨j.val, by omega⟩, ⟨(j.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩) :=
      congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have v1 : i.val = j.val := by simpa using congrArg Fin.val h1
      exact Fin.ext v1
    · have v1 : i.val = (j.val + 1) % (2 * t + 1) := by simpa using congrArg Fin.val h1
      have v2 : (i.val + 1) % (2 * t + 1) = j.val := by simpa using congrArg Fin.val h2
      by_cases hi : i.val + 1 < 2 * t + 1
      · rw [Nat.mod_eq_of_lt hi] at v2
        by_cases hj : j.val + 1 < 2 * t + 1
        · rw [Nat.mod_eq_of_lt hj] at v1; omega
        · rw [show j.val + 1 = 2 * t + 1 by omega, Nat.mod_self] at v1; omega
      · rw [show i.val + 1 = 2 * t + 1 by omega, Nat.mod_self] at v2
        rw [← v2, show (0 : ℕ) + 1 = 1 by omega, Nat.mod_eq_of_lt (by omega)] at v1
        omega
  have hc := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hc
  exact hc

/-- No odd-cycle join C_{2t+1} ∨ I_k is half-connected for any t ≥ 1 and k ≥ 1. -/
theorem odd_cycle_join_not_half {t k : ℕ} (ht : 1 ≤ t) (hk : 0 < k) :
    ¬ IsHalfConnected (joinInd (oddCycle t) k) := by
  refine odd_join_not_half (oddCycle t) (by decide : 0 < 2) hk (by decide : 3 + 1 = 2 ^ 2)
    (oddCycle_atLeast t ht) ?_ ?_
  · rw [oddCycle_properCount t ht]
    exact pathDiff_odd (2 * t + 1) (by omega)
  · have he := oddCycle_edges_ge t ht
    have hc : cost 3 = 1 := by
      have h1 := cost_odd 1
      have h0 : cost 1 = 0 := by
        have := cost_odd 0
        simp [cost] at this ⊢
      exact h1.trans (by rw [h0])
    rw [hc]
    exact he.trans (Nat.le_add_right _ _)

#print axioms properCount_join
#print axioms odd_join_not_half
#print axioms complete_odd_pow2_join_not_half
#print axioms odd_cycle_join_not_half
end OMA.S_half_connected_spanning_subgraphs.Joins
