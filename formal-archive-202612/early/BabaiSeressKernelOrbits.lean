import BabaiSeressNonabelianDiscrepancies

/-! # Ordered-tuple orbits of the kernel of the five-point action -/

namespace BabaiSeressKernelOrbits

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressFivePointAction BabaiSeressNonabelianDiscrepancies BabaiSeressOrbitQuotients
open scoped Classical commutatorElement

variable {X Y : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark} {k : ℕ}

abbrev sampleLabel (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) := (label v).comp (sampleGroup F dp four).subtype

/-- Every action on a tail tuple is realized with trivial label by appending
a bounded correction to the original word. -/
theorem same_tuple_orbits (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (x : Fin k → BabaiSeressIsolatedCycles.Rest v) (h : sampleGroup F dp four) :
    ∃ u ∈ (sampleLabel F dp four).ker,
      Short S (letterCost (Fintype.card X) k*59) (action v (h⁻¹*u).val) ∧
      ∀ j, (action v u.val).val (x j).val=(action v h.val).val (x j).val := by
  obtain ⟨w,wm,wa,wc,wf⟩ := lifts_fixing_tuple F dp four dc gen x ((label v h.val)⁻¹)
  refine ⟨h*⟨w,wm⟩,?_,?_,?_⟩
  · change label v (h.val*w)=1
    rw [map_mul,wa,mul_inv_cancel]
  · simpa only [inv_mul_cancel_left] using wc
  · intro j
    change (action v (h.val*w)).val (x j).val=_
    rw [map_mul,Subgroup.coe_mul,mul_apply,wf]

/-- A permutation group is `k`-closed when agreement on every ordered
`k`-tuple forces membership. -/
def TupleClosed (M : Subgroup (Perm Y)) (k : ℕ) : Prop :=
  ∀ p : Perm Y, (∀ x : Fin k → Y, ∃ u ∈ M, ∀ j, u (x j)=p (x j)) → p∈M

/-- If the local image of the marker kernel is `k`-closed, the whole sample
group has exactly that same local image. This does not assume a bound on
the order or the base size of the image. -/
theorem kernel_image_eq (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (embed : Y ↪ BabaiSeressIsolatedCycles.Rest v) (model : sampleGroup F dp four →* Perm Y)
    (acts : ∀ h y, (action v h.val).val (embed y).val=(embed (model h y)).val)
    (closed : TupleClosed ((sampleLabel F dp four).ker.map model) k) :
    (sampleLabel F dp four).ker.map model = model.range := by
  apply le_antisymm
  · rintro _ ⟨h,_,rfl⟩
    exact ⟨h,rfl⟩
  rintro _ ⟨h,rfl⟩
  apply closed
  intro x
  obtain ⟨u,um,_,same⟩ := same_tuple_orbits F dp four dc gen (fun j => embed (x j)) h
  refine ⟨model u,⟨u,um,rfl⟩,fun j => embed.injective (Subtype.ext ?_)⟩
  rw [← acts u,← acts h]
  exact same j

/-- Every tail permutation commuting with the marker kernel also commutes
with the entire sample group. Two tail coordinates suffice. -/
theorem centralizer_transfer (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) (two : 2≤k)
    (embed : Y ↪ BabaiSeressIsolatedCycles.Rest v) (model : sampleGroup F dp four →* Perm Y)
    (acts : ∀ h y, (action v h.val).val (embed y).val=(embed (model h y)).val)
    (p : Perm Y) (central : ∀ u ∈ (sampleLabel F dp four).ker, Commute p (model u)) :
    ∀ h, Commute p (model h) := by
  intro h
  change p*model h=model h*p
  ext y
  let x (j : Fin k) := if j.val=0 then y else p y
  obtain ⟨u,um,_,same⟩ := same_tuple_orbits F dp four dc gen (fun j => embed (x j)) h
  have hit (j : Fin k) : model u (x j)=model h (x j) := by
    apply embed.injective
    apply Subtype.ext
    simpa only [acts] using same j
  have hy : model u y=model h y := by simpa only [x,if_pos rfl] using hit ⟨0,by omega⟩
  have hpy : model u (p y)=model h (p y) := by simpa [x] using hit ⟨1,by omega⟩
  change p (model h y)=model h (p y)
  rw [← hy,← hpy]
  exact congrArg (fun g : Perm Y => g y) (central u um).eq

/-- A marked word and a kernel word inducing the same conjugation on the
local kernel image give a short local relation, without a diameter bound on
that image. The two original words can have different lengths. -/
theorem relation_of_inner_action [Nonempty Y] (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) (two : 2≤k)
    (embed : Y ↪ BabaiSeressIsolatedCycles.Rest v) (model : sampleGroup F dp four →* Perm Y)
    (acts : ∀ h y, (action v h.val).val (embed y).val=(embed (model h y)).val)
    (w u : sampleGroup F dp four) (wn : sampleLabel F dp four w≠1) (um : u∈(sampleLabel F dp four).ker)
    {L R : ℕ} (wc : Short S L (action v w.val)) (uc : Short S R (action v u.val))
    (central : ∀ a∈(sampleLabel F dp four).ker, Commute (model (w*u⁻¹)) (model a)) :
    ∃ z : sampleGroup F dp four, model z=1 ∧ sampleLabel F dp four z≠1 ∧
      Short S (2*(L+R+letterCost (Fintype.card X) k*59)) (action v z.val) := by
  let act := (action v).comp (sampleGroup F dp four).subtype
  let mark := sampleLabel F dp four
  obtain ⟨a,_,nc⟩ := BabaiSeressBlockProjection.other_letter (S := Set.univ)
    Subgroup.closure_univ (by decide) _ wn
  obtain ⟨h,hm,ha,hc,_⟩ := lifts_fixing_tuple F dp four dc gen
    (fun _ => embed (Classical.choice ‹Nonempty Y›)) a
  let g : sampleGroup F dp four := ⟨h,hm⟩
  have mg : mark g=a := ha
  have mu : mark u=1 := um
  let q := w*u⁻¹
  have mq : mark q=mark w := by simp [q,mu]
  have qc : Short S (L+R) (act q) := by
    change Short S _ (act (w*u⁻¹))
    rw [map_mul,map_inv]
    exact short_mul wc (short_inv uc)
  have gc : Short S (letterCost (Fintype.card X) k*59) (act g) := hc
  refine ⟨⁅q,g⁆,?_,?_,?_⟩
  · rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact centralizer_transfer F dp four dc gen two embed model acts _ central g
  · intro eq
    change mark ⁅q,g⁆=1 at eq
    rw [map_commutatorElement,mq,mg,commutatorElement_eq_one_iff_commute] at eq
    exact nc eq
  · change Short S _ (act ⁅q,g⁆)
    rw [map_commutatorElement,commutatorElement_def]
    exact short_mono (by omega) (short_mul (short_mul (short_mul qc gc) (short_inv qc)) (short_inv gc))

private theorem lift_short_image {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (T : Set G) {R : ℕ} {q : Q} (cost : Short (f '' T) R q) :
    ∃ h : G, f h=q ∧ Short T R h := by
  let Γ := BabaiSeressConjectures.cayleyGraph (f '' T)
  have dist : Γ.edist 1 q ≤ R := by simpa [Γ] using cost 1
  have reach : Γ.Reachable 1 q := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) dist)
  obtain ⟨p,len⟩ := reach.exists_walk_length_eq_dist
  rw [← reach.coe_dist_eq_edist,← len] at dist
  have build {x y : Q} (w : Γ.Walk x y) :
      ∃ h : G, f h=x⁻¹*y ∧ Short T w.length h := by
    induction w with
    | nil => exact ⟨1,by simp,fun _ => by simp⟩
    | @cons x y z edge tail ih =>
      obtain ⟨u,hu,uc⟩ := ih
      change (BabaiSeressConjectures.cayleyGraph _).Adj x y at edge
      rw [BabaiSeressConjectures.cayleyGraph,SimpleGraph.fromRel_adj] at edge
      have step : ∃ s, f s=x⁻¹*y ∧ Short T 1 s := by
        rcases edge.2 with ⟨s,hs,eq⟩ | ⟨s,hs,eq⟩
        · exact ⟨s,eq,short_generator hs⟩
        · exact ⟨s⁻¹,by simp [eq],short_inv (short_generator hs)⟩
      obtain ⟨s,eq,sc⟩ := step
      exact ⟨s*u,by simp [eq,hu,mul_assoc],by
        simpa only [SimpleGraph.Walk.length_cons,Nat.add_comm 1] using short_mul sc uc⟩
  obtain ⟨h,eq,hc⟩ := build p
  exact ⟨h,by simpa using eq,short_mono (by exact_mod_cast dist) hc⟩

/-- For a `k`-closed kernel image the local loss is linear in its diameter.
The image can have superpolynomial order. -/
theorem short_kernel_of_closed_image [Fintype Y] [Nonempty Y]
    (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (embed : Y ↪ BabaiSeressIsolatedCycles.Rest v) (model : sampleGroup F dp four →* Perm Y)
    (acts : ∀ h y, (action v h.val).val (embed y).val=(embed (model h y)).val)
    (closed : TupleClosed ((sampleLabel F dp four).ker.map model) k) {R : ℕ}
    (diam : BabaiSeressConjectures.groupDiam model.range ≤ R) :
    ∃ w : sampleGroup F dp four, model w=1 ∧ sampleLabel F dp four w≠1 ∧
      Short S ((2*R+1)*letterCost (Fintype.card X) k) (action v w.val) := by
  classical
  let H := sampleGroup F dp four
  let act := (action v).comp H.subtype
  let mark := sampleLabel F dp four
  let letters := Set.range (fun p : (t : Mark) × Fin (F t).count => (F p.1).letter dp four p.2)
  let T : Set H := H.subtype ⁻¹' letters
  have generates : Subgroup.closure T=⊤ := Subgroup.closure_preimage_eq_top letters
  let L := letterCost (Fintype.card X) k
  have cheap : ∀ s∈T, Short S L (act s) := by
    rintro s ⟨⟨t,i⟩,eq⟩
    change (F t).letter dp four i=s.val at eq
    change Short S L (action v s.val)
    rw [← eq]; exact (F t).short_letter dp four dc i
  let f := model.rangeRestrict
  have gq : Subgroup.closure (f '' T)=⊤ := by
    rw [← MonoidHom.map_closure,generates]
    exact Subgroup.map_top_of_surjective _ model.rangeRestrict_surjective
  have sectionWord (q : model.range) : ∃ w : H, f w=q ∧ Short S (L*R) (act w) := by
    obtain ⟨w,eq,c⟩ := lift_short_image f T (BabaiSeressOrderWindow.short_of_global_diameter gq diam q)
    exact ⟨w,eq,map_short_word act cheap c⟩
  have different : ¬ f.ker ≤ mark.ker := by
    have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
    obtain ⟨a,an⟩ := exists_ne (1 : Mark)
    obtain ⟨w,wm,wa,_,_⟩ := lifts_fixing_tuple F dp four dc gen
      (fun _ => embed (Classical.choice ‹Nonempty Y›)) a
    let h : H := ⟨w,wm⟩
    have localImg : model h ∈ mark.ker.map model := by
      rw [show mark.ker.map model=model.range from kernel_image_eq F dp four dc gen embed model acts closed]
      exact ⟨h,rfl⟩
    obtain ⟨u,um,eq⟩ := localImg
    intro inclusion
    have trivial : h*u⁻¹∈f.ker := by
      apply Subtype.ext
      change model (h*u⁻¹)=1
      simp [eq]
    have hit : mark (h*u⁻¹)=1 := inclusion trivial
    have one : mark u=1 := um
    have wh : mark h=1 := by simpa only [map_mul,map_inv,one,inv_one,mul_one] using hit
    exact an (wa.symm.trans wh)
  obtain ⟨w,eq,non,wc⟩ := local_relation_of_section act mark f generates cheap sectionWord different
  exact ⟨w,congrArg Subtype.val eq,non,short_mono (le_of_eq (by dsimp only [L]; ring)) wc⟩

end BabaiSeressKernelOrbits
