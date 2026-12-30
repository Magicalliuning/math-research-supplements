import BabaiSeressFivePointAction

/-!
# 从每个局部作用的阶数得到短关系

若五点标记在某个局部作用的核上非平凡，就在标记群和该局部作用的直积中
寻找同一个像。代价只计算一个局部作用的阶数。随后合并不同局部的关系。
-/

namespace BabaiSeressOrbitQuotients

open Equiv Equiv.Perm Finset BabaiSeressMarkedKernels BabaiSeressFivePointAction
  BabaiSeressDiameterTransfer BabaiSeressConjectures
open scoped Classical

variable {H G : Type*} [Group H] [Group G] {S : Set G} {T : Set H}

theorem map_short_word (act : H →* G) {D R : ℕ}
    (letters : ∀ t ∈ T, Short S D (act t)) {h : H} (hc : Short T R h) :
    Short S (D*R) (act h) := by
  let Γ := cayleyGraph T
  have d : Γ.edist 1 h≤R := by simpa [Γ] using hc 1
  have reach : Γ.Reachable 1 h := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) d)
  obtain ⟨w,hw⟩ := reach.exists_walk_length_eq_dist
  rw [← reach.coe_dist_eq_edist,← hw] at d
  have len : w.length≤R := by exact_mod_cast d
  have path {u v : H} (q : Γ.Walk u v) : Short S (D*q.length) (act (u⁻¹*v)) := by
    induction q with
    | nil => intro x; simp
    | @cons u v z e _ ih =>
      change (cayleyGraph T).Adj u v at e
      rw [cayleyGraph,SimpleGraph.fromRel_adj] at e
      have step : Short S D (act (u⁻¹*v)) := by
        rcases e.2 with fwd|rev
        · exact letters _ fwd
        · simpa using short_inv (letters _ rev)
      rw [SimpleGraph.Walk.length_cons,Nat.mul_succ,Nat.add_comm]
      simpa only [← map_mul,mul_assoc,mul_inv_cancel_left] using short_mul step ih
  exact short_mono (Nat.mul_le_mul_left _ len) (by simpa using path w)

/-- Recording the marker along with just one other action takes at most
`|A₅| |Q|` states, even if the actual group has many other actions. -/
theorem short_local_relation (act : H →* G) (mark : H →* Mark)
    {Q : Type*} [Group Q] [Fintype Q] (model : H →* Q)
    (gen : Subgroup.closure T=⊤) {D : ℕ} (letters : ∀ t ∈ T, Short S D (act t))
    (mismatch : ¬ model.ker ≤ mark.ker) :
    ∃ w : H, model w=1 ∧ mark w≠1 ∧ Short S (D*(Fintype.card Mark*Fintype.card Q)) (act w) := by
  classical
  obtain ⟨u,hu,marked⟩ := Set.not_subset.mp mismatch
  let f := mark.prod model
  let : MulAction H (Mark × Q) := MulAction.compHom (Mark × Q) f
  obtain ⟨w,wc,same⟩ := short_transporter gen (1 : Mark × Q) u
  change f w*1=f u*1 at same
  rw [mul_one,mul_one] at same
  have eqQ := congrArg Prod.snd same
  have eqM := congrArg Prod.fst same
  change model w=model u at eqQ
  change mark w=mark u at eqM
  exact ⟨w,eqQ.trans hu,fun e => marked (eqM.symm.trans e),
    by simpa only [Fintype.card_prod] using map_short_word act letters wc⟩

/-- A short section replaces the order bound, even if the marked quotient
is smaller than the local group. Only one local Cayley edge is traversed. -/
theorem local_relation_of_section (act : H →* G) (mark : H →* Mark)
    {Q : Type*} [Group Q] (model : H →* Q)
    (gen : Subgroup.closure T=⊤) {K R : ℕ} (letters : ∀ t ∈ T, Short S K (act t))
    (represent : ∀ q, ∃ h : H, model h=q ∧ Short S R (act h))
    (mismatch : ¬ model.ker ≤ mark.ker) :
    ∃ w : H, model w=1 ∧ mark w≠1 ∧ Short S (2*R+K) (act w) := by
  classical
  choose rep image rc using represent
  have edge : ∃ q, ∃ t ∈ T, mark (rep q)*mark t≠mark (rep (q*model t)) := by
    by_contra! flat
    obtain ⟨w,hw,wn⟩ := Set.not_subset.mp mismatch
    have mem : w∈Subgroup.closure T := gen ▸ Subgroup.mem_top w
    have transport : ∀ q, mark (rep q)*mark w=mark (rep (q*model w)) := by
      clear hw wn
      induction mem using Subgroup.closure_induction with
      | mem t ht => exact fun q => flat q t ht
      | one => simp
      | mul u v _ _ iu iv =>
        intro q
        rw [map_mul,← mul_assoc,iu,iv,map_mul,mul_assoc]
      | inv u _ ih =>
        intro q
        rw [map_inv,map_inv,mul_inv_eq_iff_eq_mul]
        simpa [mul_assoc] using (ih (q*(model u)⁻¹)).symm
    have kill : model w=1 := hw
    have eq := transport 1
    rw [kill,mul_one] at eq
    exact wn (mul_left_cancel (show mark (rep 1)*mark w=mark (rep 1)*1 by simpa using eq))
  obtain ⟨q,t,ht,ne⟩ := edge
  let b := rep (q*model t)
  refine ⟨rep q*t*b⁻¹,by simp [b,image],fun e => ne (mul_inv_eq_one.mp (by simpa only [map_mul,map_inv] using e)),?_⟩
  simp only [map_mul,map_inv]
  exact short_mono (by omega) (short_mul (short_mul (rc q) (letters t ht)) (short_inv (rc _)))

/-- After one local discrepancy has been found, every marked value occurs
in the same normal subgroup, still with cost in the original generators. -/
theorem prescribe_in_kernel (act : H →* G) (mark : H →* Mark) (N : Subgroup H) [N.Normal]
    {D L : ℕ} (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (act h)) {w : H}
    (wm : w∈N) (wn : mark w≠1) (wc : Short S L (act w)) (a : Mark) :
    ∃ z ∈ N, mark z=a ∧ Short S ((L+2*D)*Fintype.card Mark) (act z) := by
  let V := {u : H | u∈N ∧ Short S (L+2*D) (act u)}
  let J := Subgroup.closure V
  let f := mark.comp J.subtype
  have : IsSimpleGroup Mark := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have all := BabaiSeressConjugateGrowth.short_conjugates_generate
    (S := Set.univ) Subgroup.closure_univ wn (Nat.card Mark) (Nat.card Mark).lt_two_pow_self
  have onto : f.range=⊤ := by
    apply top_unique
    rw [← all,Subgroup.closure_le]
    rintro b ⟨g,_,rfl⟩
    obtain ⟨h,hh,hc⟩ := lifts g
    have inV : h*w*h⁻¹∈V := ⟨(inferInstance : N.Normal).conj_mem w wm h,by
      simp only [map_mul,map_inv]
      exact short_mono (by omega) (short_mul (short_mul hc wc) (short_inv hc))⟩
    exact ⟨⟨_,Subgroup.subset_closure inV⟩,by change mark (h*w*h⁻¹)=_; simp [hh]⟩
  obtain ⟨u,hu⟩ := MonoidHom.range_eq_top.mp onto a
  let : MulAction J Mark := MulAction.compHom Mark f
  obtain ⟨z,zc,same⟩ := short_transporter (Subgroup.closure_preimage_eq_top V) (1 : Mark) u
  change f z*1=f u*1 at same
  have le : J≤N := (Subgroup.closure_le _).mpr (fun _ hz => hz.1)
  exact ⟨z.val,le z.property,(by simpa using same : f z=f u).trans hu,
    map_short_word (act.comp J.subtype) (fun _ hz => hz.2) zc⟩

variable {X : Type*} [Fintype X] [DecidableEq X] {S₀ : Set (Alt X)}

/-- Each local group may be nonsolvable. Its size is bounded individually.
Their product can be much larger. -/
theorem quarter_of_local_quotients (act : H →* Alt X) (mark : H →* Mark)
    (faith : ∀ z, act z=1 → mark z=1) {D K b m : ℕ} (pos : 0 < m)
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S₀ D (act h))
    (gen : Subgroup.closure T=⊤) (letters : ∀ t ∈ T, Short S₀ K (act t))
    (Q : Fin m → Type*) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)]
    (model : ∀ i, H →* Q i) (small : ∀ i, Fintype.card (Q i)≤b)
    (separate : ∀ i, ¬ (model i).ker ≤ mark.ker) (B : Fin m → Finset X)
    (covers : 4*(univ.filter (fun x => ∀ i, x∉B i)).card≤Fintype.card X)
    (fixes : ∀ i (z : H), model i z=1 → ∀ x ∈ B i, (act z : Perm X) x=x) :
    ∃ z : Alt X, z≠1 ∧ Short S₀ (4*m^2*(K*(Fintype.card Mark*b)+2*D)) z ∧
      4*(z : Perm X).support.card≤Fintype.card X := by
  apply quarter_of_regions act mark faith pos lifts B covers
  intro i
  obtain ⟨w,kill,wn,wc⟩ := short_local_relation act mark (model i) gen letters (separate i)
  refine ⟨w,wn,short_mono (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ (small i))) wc,?_⟩
  intro h x hx
  have conj : model i (h⁻¹*w*h)=1 := by simp [kill]
  have fixed := fixes i _ conj x hx
  have same := congrArg (fun y => (act h : Perm X) y) fixed
  simpa [mul_apply] using same

/-- On `A`, every element of `N` acts trivially. On `B`, it suffices that
the action of `N` factors through its marked value. A prescribed involution
then yields either a small square or an involution with many fixed points. -/
theorem seed_of_factored_action (act : H →* Alt X) (mark : H →* Mark) (N : Subgroup H) [N.Normal]
    (faith : ∀ z, act z=1 → mark z=1) {D L : ℕ}
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S₀ D (act h)) {w : H}
    (wm : w∈N) (wn : mark w≠1) (wc : Short S₀ L (act w))
    (a : Mark) (an : a≠1) (aa : a*a=1) (A B : Finset X)
    (fixed : ∀ u ∈ N, ∀ x ∈ A, (act u : Perm X) x=x)
    (factor : ∀ u ∈ N, mark u=1 → ∀ x ∈ B, (act u : Perm X) x=x)
    (dense : Fintype.card X≤16*A.card) (most : 4*Bᶜ.card≤Fintype.card X) :
    ∃ z : Alt X, z≠1 ∧ Short S₀ (2*((L+2*D)*Fintype.card Mark)) z ∧
      (4*(z : Perm X).support.card≤Fintype.card X ∨
        z*z=1 ∧ 16*(z : Perm X).support.card+Fintype.card X≤16*Fintype.card X) := by
  obtain ⟨u,um,eq,uc⟩ := prescribe_in_kernel act mark N lifts wm wn wc a
  by_cases sq : act u*act u=1
  · have small : (act u : Perm X).support⊆Aᶜ := fun x hx =>
      mem_compl.mpr (fun h => mem_support.mp hx (fixed _ um x h))
    have cap := card_le_card small
    have total := card_compl_add_card A
    exact ⟨act u,fun e => an (eq.symm.trans (faith _ e)),short_mono (by omega) uc,Or.inr ⟨sq,by omega⟩⟩
  · have zero : mark (u*u)=1 := by rw [map_mul,eq,aa]
    refine ⟨act u*act u,sq,short_mono (by omega) (short_mul uc uc),Or.inl ?_⟩
    apply (Nat.mul_le_mul_left 4 (card_le_card ?_)).trans most
    intro x hx
    exact mem_compl.mpr (fun h => mem_support.mp hx (by
      simpa only [map_mul] using factor _ (N.mul_mem um um) zero x h))

end BabaiSeressOrbitQuotients

#print axioms BabaiSeressOrbitQuotients.short_local_relation
#print axioms BabaiSeressOrbitQuotients.local_relation_of_section
#print axioms BabaiSeressOrbitQuotients.prescribe_in_kernel
#print axioms BabaiSeressOrbitQuotients.quarter_of_local_quotients
#print axioms BabaiSeressOrbitQuotients.seed_of_factored_action
