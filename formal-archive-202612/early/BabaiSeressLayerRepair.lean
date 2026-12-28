import BabaiSeressStablePeriods
import BabaiSeressSquareSurgery
import Mathlib.Logic.Equiv.Fintype

/-! # Correcting a permutation on the edges that cross a partition -/

namespace BabaiSeressLayerRepair

open Equiv Equiv.Perm Finset Function BabaiSeressSquareSurgery BabaiSeressDiameterTransfer
  BabaiSeressMarkedKernels BabaiSeressFivePointAction BabaiSeressConjectures
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {I : Type*} [DecidableEq I]

noncomputable def crossings (r : X → I) (h : Perm X) : Finset X :=
  univ.filter fun x => r (h x)≠r x

/-- Change exactly those arrows that have endpoints of different colors.
The corrected permutation need not have the same sign. -/
theorem repair (r : X → I) (h : Perm X) :
    ∃ b : Perm X, (∀ x, r (b x)=r x) ∧ distance h b=(crossings r h).card := by
  classical
  let F (i : I) := {x : X // r x=i}
  let G (i : I) := {x : F i // r (h x.val)=i}
  let src (i : I) (x : G i) : F i := x.val
  let dst (i : I) (x : G i) : F i := ⟨h x.val.val,x.2⟩
  have choice (i : I) : ∃ t : Perm (F i), ∀ x : G i, t (src i x)=dst i x := by
    apply Perm.exists_extending_pair
    · exact Subtype.val_injective
    · intro x y eq
      exact Subtype.ext (Subtype.ext (h.injective (congrArg Subtype.val eq)))
  choose t agrees using choice
  let b := Equiv.ofFiberEquiv (f := r) (g := r) t
  have stable (x : X) : r (b x)=r x := Equiv.ofFiberEquiv_map t x
  refine ⟨b,stable,?_⟩
  rw [distance_eq_card_filter]
  congr 1; ext x
  simp only [crossings,mem_filter,mem_univ,true_and]
  apply not_congr
  constructor
  · intro eq; rw [eq,stable]
  · intro same
    let j : G (r x) := ⟨⟨x,rfl⟩,same⟩
    exact (congrArg Subtype.val (agrees (r x) j)).symm

private theorem inverse_distance (u v : Perm X) : distance u⁻¹ v⁻¹=distance u v := by
  unfold distance
  have eq : (u⁻¹)⁻¹*v⁻¹=u*(u⁻¹*v)⁻¹*u⁻¹ := by group
  rw [eq,card_support_conj,Perm.support_inv]

variable {H : Type*} [Group H] {T : Set H}

theorem short_comparison (f g : H →* Perm X) {e L : ℕ}
    (oneStep : ∀ t ∈ T, distance (f t) (g t)≤e) {w : H} (wc : Short T L w) :
    distance (f w) (g w)≤L*e := by
  let Γ := cayleyGraph T
  have dist : Γ.edist 1 w≤L := by simpa [Γ] using wc 1
  have reach := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top L) dist)
  obtain ⟨q,hq⟩ := reach.exists_walk_length_eq_dist
  rw [←reach.coe_dist_eq_edist,←hq] at dist
  have len : q.length≤L := by exact_mod_cast dist
  have path {u v : H} (p : Γ.Walk u v) : distance (f (u⁻¹*v)) (g (u⁻¹*v))≤p.length*e := by
    induction p with
    | nil => simp [distance]
    | @cons u v z edge p ih =>
      change (cayleyGraph T).Adj u v at edge
      rw [cayleyGraph,SimpleGraph.fromRel_adj] at edge
      have step : distance (f (u⁻¹*v)) (g (u⁻¹*v))≤e := by
        rcases edge.2 with forward|reverse
        · exact oneStep _ forward
        · have cost := oneStep _ reverse
          rwa [show u⁻¹*v=(v⁻¹*u)⁻¹ by group,map_inv,map_inv,inverse_distance]
      have both := (distance_mul (f (u⁻¹*v)) (g (u⁻¹*v)) (f (v⁻¹*z)) (g (v⁻¹*z))).trans
        (Nat.add_le_add step ih)
      simpa only [←map_mul,mul_assoc,mul_inv_cancel_left,SimpleGraph.Walk.length_cons,
        Nat.succ_mul,Nat.add_comm (p.length*e)] using both
  exact (by simpa using path q : distance (f w) (g w)≤q.length*e).trans (Nat.mul_le_mul_right _ len)

private def layerAction (g : H →* Perm X) (r : X → I) (keep : ∀ w x, r (g w x)=r x) (q : I) :
    H →* Perm {x : X // r x=q} where
  toFun w := (g w).subtypePerm (fun x => by rw [keep])
  map_one' := by ext x; change g 1 x.val=x.val; rw [map_one]; rfl
  map_mul' u v := by ext x; change g (u*v) x.val=g u (g v x.val); rw [map_mul]; rfl

/-- The same word is evaluated on the real points, the model points and the
five marks. Bounds for length and discrepancies are kept separately. -/
theorem approximate_layers (f : H →* Alt X) (g : H →* Perm X) (mark : H →* Mark)
    {S : Set (Alt X)} {K e L : ℕ} (gen : Subgroup.closure T=⊤) (onto : Function.Surjective mark)
    (faith : ∀ w, f w=1 → mark w=1)
    (cost : ∀ t ∈ T, Short S K (f t)) (error : ∀ t ∈ T, distance (f t).val (g t)≤e)
    (r : X → I) (Q : Finset I) (some : Q.Nonempty) (keep : ∀ w x, r (g w x)=r x)
    (localWords : ∀ q ∈ Q, ∃ w : H, Short T L w ∧ mark w≠1 ∧ ∀ x, r x=q → g w x=x) :
    let B := 4*Q.card^2*(L+2*Fintype.card Mark)
    ∃ w : H, mark w≠1 ∧ f w≠1 ∧ Short S (K*B) (f w) ∧
      (∀ x, r x∈Q → g w x=x) ∧ (f w).val.support.card≤(univ.filter fun x => r x∉Q).card+B*e := by
  classical
  let idx := (Fintype.equivFin (↥Q)).symm
  let J (i : Fin (Fintype.card Q)) := (layerAction g r keep (idx i).val).ker
  have lifts (a : Mark) : ∃ w : H, mark w=a ∧ Short T (Fintype.card Mark) ((MonoidHom.id H) w) := by
    obtain ⟨h,hh⟩ := onto a
    let : MulAction H Mark := MulAction.compHom Mark mark
    obtain ⟨w,wc,hw⟩ := short_transporter gen (1 : Mark) h
    change mark w*1=mark h*1 at hw
    exact ⟨w,(by simpa using hw : mark w=mark h).trans hh,wc⟩
  have leaves (i : Fin (Fintype.card Q)) :
      ∃ w ∈ J i, mark w≠1 ∧ Short T L ((MonoidHom.id H) w) := by
    obtain ⟨w,wc,non,fix⟩ := localWords _ (idx i).2
    refine ⟨w,?_,non,wc⟩
    change layerAction g r keep (idx i).val w=1
    ext x; exact fix x.val x.2
  obtain ⟨w,kernel,non,wc⟩ := intersect_kernels (MonoidHom.id H) mark
    (show 0<Fintype.card Q by simpa using card_pos.mpr some) lifts J leaves
  simp only [Fintype.card_coe,MonoidHom.id_apply] at wc
  have fixed (x : X) (hx : r x∈Q) : g w x=x := by
    let q : Q := ⟨r x,hx⟩
    let i := idx.symm q
    have eq : r x=(idx i).val := by simp [i,q]
    have z : layerAction g r keep (idx i).val w=1 := kernel i
    exact congrArg Subtype.val (DFunLike.congr_fun z ⟨x,eq⟩)
  have budget := short_comparison ((alternatingGroup X).subtype.comp f) g error wc
  rw [distance_eq_card_filter] at budget
  have sub : (f w).val.support⊆(univ.filter fun x => r x∉Q) ∪
      (univ.filter fun x => (f w).val x≠g w x) := by
    intro x hx; by_cases good : r x∈Q
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,fun same => (Perm.mem_support.mp hx) (same.trans (fixed x good))⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  exact ⟨w,non,fun eq => non (faith w eq),BabaiSeressOrbitQuotients.map_short_word f cost wc,
    fixed,(card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left budget _))⟩

end BabaiSeressLayerRepair

#print axioms BabaiSeressLayerRepair.repair
#print axioms BabaiSeressLayerRepair.short_comparison
#print axioms BabaiSeressLayerRepair.approximate_layers
