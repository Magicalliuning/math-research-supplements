import BabaiSeressPureProduct

/-! # Separate pairs of powers on the orbits of a marked subgroup -/

namespace BabaiSeressOrbitCommutators

open Equiv BabaiSeressMarkedKernels BabaiSeressDiameterTransfer
  BabaiSeressOrbitQuotients BabaiSeressPureProduct
open scoped Classical commutatorElement

variable {H G X : Type*} [Group H] [Group G]

abbrev Orbit (tail : H →* Perm X) (x : X) : Set X :=
  letI := MulAction.compHom X tail
  MulAction.orbit H x

def onOrbit (tail : H →* Perm X) (x : X) : H →* Perm (Orbit tail x) :=
  letI := MulAction.compHom X tail
  MulAction.toPermHom H (MulAction.orbit H x)

private theorem fixes_of_kernel (tail : H →* Perm X) (x : X) {w : H}
    (hw : w ∈ (onOrbit tail x).ker) : ∀ y ∈ Orbit tail x, tail w y=y := by
  intro y hy
  exact congrArg Subtype.val (Equiv.congr_fun (show onOrbit tail x w=1 from hw) ⟨y,hy⟩)

private theorem power_cost {S : Set G} {w : G} {L : ℕ} (hw : Short S L w) (j : ℕ) :
    Short S (L*j) (w^j) := by
  induction j with
  | zero => intro x; simp
  | succ j ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih hw

/-- Record the orbit of each listed base point. Different orbits may use different
powers. The resulting element fixes the union of those orbits pointwise. -/
theorem fix_orbits (actual : H →* G) (mark : H →* Mark) (tail : H →* Perm X)
    {S : Set G} {u v : H} {L B D r : ℕ} (pos : 0<r) (base : Fin r → X)
    (uc : Short S L (actual u)) (vc : Short S L (actual v))
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (actual h))
    (test : ∀ i, ∃ e ≤ B, ∃ f ≤ B, ¬ Commute (mark u^e) (mark v^f) ∧
      Commute (onOrbit tail (base i) u^e) (onOrbit tail (base i) v^f)) :
    ∃ w : H, mark w≠1 ∧ Short S (4*r^2*(4*(L*B)+2*D)) (actual w) ∧
      ∀ i y, y ∈ Orbit tail (base i) → tail w y=y := by
  let N (i : Fin r) := (onOrbit tail (base i)).ker
  let : ∀ i, (N i).Normal := fun i => inferInstanceAs (onOrbit tail (base i)).ker.Normal
  have localWord (i : Fin r) : ∃ w∈N i, mark w≠1 ∧ Short S (4*(L*B)) (actual w) := by
    obtain ⟨e,he,f,hf,nc,cm⟩ := test i
    have a := short_mono (Nat.mul_le_mul_left L he) (power_cost uc e)
    have b := short_mono (Nat.mul_le_mul_left L hf) (power_cost vc f)
    refine ⟨⁅u^e,v^f⁆,?_,?_,?_⟩
    · change onOrbit tail (base i) ⁅u^e,v^f⁆=1
      rwa [map_commutatorElement,map_pow,map_pow,commutatorElement_eq_one_iff_commute]
    · intro eq
      exact nc (commutatorElement_eq_one_iff_commute.mp (by simpa only [map_commutatorElement,map_pow] using eq))
    · rw [map_commutatorElement,map_pow,map_pow,commutatorElement_def]
      exact short_mono (by omega) (short_mul (short_mul (short_mul a b) (short_inv a)) (short_inv b))
  obtain ⟨w,hw,wn,wc⟩ := intersect_kernels actual mark pos lifts N localWord
  exact ⟨w,wn,wc,fun i => fixes_of_kernel tail (base i) (hw i)⟩

abbrev PairGroup {m : ℕ} (u v : Mark × A m) :=
  Subgroup.closure ({u,v} : Set (Mark × A m))

abbrev tailAction {m : ℕ} (u v : Mark × A m) : PairGroup u v →* Perm (Fin m) :=
  (A m).subtype.comp ((MonoidHom.snd Mark (A m)).comp (PairGroup u v).subtype)

abbrev firstLetter {m : ℕ} (u v : Mark × A m) : PairGroup u v :=
  ⟨u,Subgroup.subset_closure (Set.mem_insert ..)⟩

abbrev secondLetter {m : ℕ} (u v : Mark × A m) : PairGroup u v :=
  ⟨v,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

def Passes {m : ℕ} (u v : Mark × A m) (B : ℕ) (x : Fin m) : Prop :=
  ∃ e ≤ B, ∃ f ≤ B, ¬ Commute (u.1^e) (v.1^f) ∧
    Commute (onOrbit (tailAction u v) x (firstLetter u v)^e)
      (onOrbit (tailAction u v) x (secondLetter u v)^f)

/-- Lengths are measured in the given ambient alphabet. Surjectivity on the
mark only needs to hold for the chosen pair. -/
theorem pair_fixes_orbits {m r B L : ℕ} {S : Set (Mark × A m)}
    {u v : Mark × A m} (uc : Short S L u) (vc : Short S L v)
    (generates : Subgroup.closure ({u.1,v.1} : Set Mark)=⊤)
    (pos : 0<r) (base : Fin r → Fin m) (test : ∀ i, Passes u v B (base i)) :
    ∃ w : Mark × A m, w.1≠1 ∧ Short S (4*r^2*(4*(L*B)+2*(L*59))) w ∧
      ∀ i y, y ∈ Orbit (tailAction u v) (base i) → w.2.val y=y := by
  let H := PairGroup u v
  let mark := (MonoidHom.fst Mark (A m)).comp H.subtype
  let T := H.subtype ⁻¹' ({u,v} : Set (Mark × A m))
  have gen : Subgroup.closure T=⊤ := Subgroup.closure_preimage_eq_top _
  have onto : Function.Surjective mark := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← generates,Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact ⟨firstLetter u v,rfl⟩
    · obtain rfl : a=v.1 := ha
      exact ⟨secondLetter u v,rfl⟩
  have letters : ∀ t∈T, Short S L (H.subtype t) := by
    intro t ht
    change Short S L t.val
    rcases (show t.val=u ∨ t.val=v from ht) with h|h
    · rwa [h]
    · rwa [h]
  let : MulAction H Mark := MulAction.compHom Mark mark
  have lifts (a : Mark) : ∃ h : H, mark h=a ∧ Short S (L*59) h.val := by
    obtain ⟨t,ht⟩ := onto a
    obtain ⟨h,hc,eq⟩ := short_transporter_pred gen (1 : Mark) t
    change mark h*1=mark t*1 at eq
    have card : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
    rw [card] at hc
    exact ⟨h,(mul_right_cancel eq).trans ht,map_short_word H.subtype letters hc⟩
  obtain ⟨w,wn,wc,wf⟩ := fix_orbits H.subtype mark (tailAction u v)
    (u := firstLetter u v) (v := secondLetter u v) pos base uc vc lifts test
  exact ⟨w.val,wn,wc,wf⟩

theorem pure_of_all_orbits {m B L : ℕ} {S : Set (Mark × A m)} (pos : 0 < m)
    {u v : Mark × A m} (uc : Short S L u) (vc : Short S L v)
    (generates : Subgroup.closure ({u.1,v.1} : Set Mark)=⊤) (test : ∀ x, Passes u v B x) :
    ∃ a : Mark, a≠1 ∧ Short S (4*m^2*(4*(L*B)+2*(L*59))) (a,(1 : A m)) := by
  obtain ⟨w,wn,wc,wf⟩ := pair_fixes_orbits uc vc generates pos id test
  have ht : w.2=1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact wf x x ⟨1,rfl⟩
  exact ⟨w.1,wn,(show w=(w.1,1) from Prod.ext rfl ht) ▸ wc⟩

end BabaiSeressOrbitCommutators
