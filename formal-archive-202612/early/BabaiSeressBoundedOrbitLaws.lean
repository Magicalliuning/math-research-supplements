import BabaiSeressProjectedSeeds
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # A common relation on small permutation orbits of a sampled subgroup -/

namespace BabaiSeressBoundedOrbitLaws

open Equiv Equiv.Perm Finset BabaiSeressMarkedKernels BabaiSeressPureProduct
  BabaiSeressOrbitQuotients BabaiSeressOrbitCommutators BabaiSeressProjectedSeeds
  BabaiSeressDiameterTransfer
open scoped Classical

/-- At most `q^k` representations into a group of order `q` are possible.
The sampled group order is compared with the order of their joint image. -/
theorem short_common_law {H : Type*} [Group H] [Finite H] {k : ℕ}
    (s : Fin k → H) (gen : Subgroup.closure (Set.range s)=⊤)
    (Q : Type*) [Group Q] [Fintype Q]
    (large : (Fintype.card Q)^(Fintype.card Q^k) < Nat.card H) :
    ∃ h : H, h≠1 ∧ (∀ f : H →* Q, f h=1) ∧
      Short (Set.range s) (2*(Fintype.card Q)^(Fintype.card Q^k)-1) h := by
  classical
  let eval (f : H →* Q) : Fin k → Q := fun i => f (s i)
  have inj : Function.Injective eval := by
    intro f g eq
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨i,rfl⟩
    exact congrFun eq i
  let _ := Fintype.ofInjective eval inj
  let F : H →* ((H →* Q) → Q) := MonoidHom.pi (fun f => f)
  have count : Fintype.card (H →* Q) ≤ Fintype.card Q^k := by
    simpa using Fintype.card_le_of_injective eval inj
  have size : Nat.card ((H →* Q) → Q) ≤ Fintype.card Q^(Fintype.card Q^k) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun]
    exact Nat.pow_le_pow_right Fintype.card_pos count
  have non : F.ker≠⊥ := fun h => (Nat.not_lt_of_ge
    ((Nat.card_le_card_of_injective F (F.ker_eq_bot_iff.mp h)).trans size)) large
  have index : F.ker.index ≤ Fintype.card Q^(Fintype.card Q^k) := by
    rw [Subgroup.index_ker]
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans size
  let U := {u : F.ker | Short (Set.range s) (2*F.ker.index-1) u.val}
  have gg : Subgroup.closure U=⊤ := BabaiSeressOddGirth.short_subgroup_generators gen F.ker
  have existsWord : ∃ u∈U, u.val≠1 := by
    by_contra! no
    have le : Subgroup.closure U ≤ ⊥ := (Subgroup.closure_le _).mpr (fun u hu =>
      (Subgroup.mem_bot.mpr (Subtype.ext (no u hu))))
    apply non
    apply bot_unique
    intro h hh
    have eq : (⟨h,hh⟩ : F.ker)∈(⊥ : Subgroup F.ker) := le (gg ▸ trivial)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp eq))
  obtain ⟨w,hw,wn⟩ := existsWord
  exact ⟨w.val,wn,fun f => congrFun (show F w.val=1 from w.property) f,
    short_mono (by omega) hw⟩

/-- If the sampled subgroup is large enough, the same nonidentity word fixes
every point in every orbit of size at most `d`, including mutually inequivalent
actions on arbitrarily many disjoint orbits. -/
theorem short_word_fixing_small_orbits {H X : Type*} [Group H] [Finite H] [Finite X]
    {k d : ℕ} (s : Fin k → H) (gen : Subgroup.closure (Set.range s)=⊤)
    (tail : H →* Perm X) (large : d.factorial^(d.factorial^k) < Nat.card H) :
    ∃ w : H, w≠1 ∧ Short (Set.range s) (2*d.factorial^(d.factorial^k)-1) w ∧
      ∀ x : X, Nat.card (Orbit tail x) ≤ d → tail w x=x := by
  classical
  have q : Fintype.card (Perm (Fin d))=d.factorial := by rw [Fintype.card_perm,Fintype.card_fin]
  obtain ⟨w,wn,law,wc⟩ := short_common_law s gen (Perm (Fin d)) (by rwa [q])
  refine ⟨w,wn,by rwa [q] at wc,fun x small => ?_⟩
  let _ := Fintype.ofFinite (Orbit tail x)
  obtain ⟨emb⟩ : Nonempty (Orbit tail x ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card]; exact small)
  let f := viaEmbeddingHom emb
  have kill := law (f.comp (onOrbit tail x))
  have orbitEq : onOrbit tail x w=1 :=
    viaEmbeddingHom_injective emb ((show f (onOrbit tail x w)=1 from kill).trans f.map_one.symm)
  have member : x∈Orbit tail x := ⟨1,show tail 1 x=x by rw [map_one]; rfl⟩
  exact congrArg Subtype.val (Equiv.congr_fun orbitEq ⟨x,member⟩)

/-- For fixed `k,d`, this is a polynomial bound in the ambient degree and in
the length of each sampled letter. The marks of the letters are unrestricted. -/
theorem pure_of_small_orbit_majority {m k d L : ℕ} (largeDegree : 400 ≤ m)
    {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤)
    (H : Subgroup (Mark × A m)) (s : Fin k → H) (sample : Subgroup.closure (Set.range s)=⊤)
    (cheap : ∀ i, Short T L (s i).val)
    (large : d.factorial^(d.factorial^k) < Nat.card H)
    (few : 4*(univ.filter (fun x : Fin m =>
      d < Nat.card (Orbit ((A m).subtype.comp ((MonoidHom.snd Mark (A m)).comp H.subtype)) x))).card ≤ m) :
    ∃ a : Mark, a≠1 ∧ Short T (seedCost m (L*(2*d.factorial^(d.factorial^k)-1))) (a,(1 : A m)) := by
  let tail := (A m).subtype.comp ((MonoidHom.snd Mark (A m)).comp H.subtype)
  obtain ⟨w,wn,wc,fixes⟩ := short_word_fixing_small_orbits s sample tail large
  have letters : ∀ t∈Set.range s, Short T L (H.subtype t) := by
    rintro _ ⟨i,rfl⟩
    exact cheap i
  apply pure_of_sparse_tail largeDegree gen (fun h => wn (Subtype.ext h)) (map_short_word H.subtype letters wc)
  apply (Nat.mul_le_mul_left _ (card_le_card ?_)).trans few
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun small => mem_support.mp hx (fixes x small))⟩

/-- A marked lift may agree with an involution on most points while having
longer cycles elsewhere. Squaring handles those cycles in a separate branch. -/
theorem pure_of_sparse_square {m F D : ℕ} (degree : 3 ≤ m) (fp : 0 < F)
    {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤) {w : Mark × A m}
    (wn : w≠1) (wc : Short T (m^D) w)
    (square : 4*(w.2*w.2).val.support.card ≤ m)
    (fixed : F*w.2.val.support.card+m ≤ F*m) :
    ∃ a : Mark, a≠1 ∧ Short T (2*m^(D+1+262144*F+400)+1) (a,(1 : A m)) := by
  let f := MonoidHom.snd Mark (A m)
  let U := f '' T
  have gu : Subgroup.closure U=⊤ := by
    rw [show U=f '' T from rfl,← MonoidHom.map_closure,gen]
    exact Subgroup.map_top_of_surjective _ (fun q => ⟨(1,q),rfl⟩)
  have proj : Short U (m^D) w.2 := by
    change Short (f '' T) (m^D) (f w)
    simpa only [one_mul] using map_short_word f
      (fun t ht => short_generator (Set.mem_image_of_mem f ht)) wc
  have dbl : m^D+m^D ≤ m^(D+1) := by
    rw [pow_succ,← Nat.mul_two]
    gcongr
    omega
  by_cases id : w.2=1
  · have bound := Nat.pow_le_pow_right (show 0 < m by omega)
      (show D ≤ D+1+262144*F+400 by omega)
    exact ⟨w.1,fun h => wn (Prod.ext h id),short_mono (by omega)
      ((show w=(w.1,1) from Prod.ext rfl id) ▸ wc)⟩
  have seed : ∃ z : A m, z≠1 ∧ Short U (m^(D+1)) z ∧
      (4*z.val.support.card ≤ m ∨ z*z=1 ∧ F*z.val.support.card+m ≤ F*m) := by
    by_cases sq : w.2*w.2=1
    · exact ⟨w.2,id,short_mono (by omega) proj,Or.inr ⟨sq,fixed⟩⟩
    · exact ⟨w.2*w.2,sq,short_mono dbl (short_mul proj proj),Or.inl square⟩
  obtain ⟨z,zn,zc,zs⟩ := seed
  apply pure_of_projected_diameter gen
  simpa only [Fintype.card_fin] using BabaiSeressBlockDiameter.linear_density_diameter
    (F := F) (D := D+1) gu fp (by simp; omega) zn (by simpa using zc) (by simpa using zs)

/-- Disjoint synchronized natural five-point actions covering three quarters
of the tail suffice. Every block contributes a fixed point of the lift. -/
theorem pure_of_five_point_blocks {m r D : ℕ} (degree : 3 ≤ m) {T : Set (Mark × A m)}
    (gen : Subgroup.closure T=⊤) {w : Mark × A m} (wn : w≠1) (wc : Short T (m^D) w)
    (chart : Fin r × Fin 5 ↪ Fin m) (cover : 3*m ≤ 20*r) (invol : w.1*w.1=1)
    (j : Fin 5) (atJ : w.1.val j=j)
    (agrees : ∀ i t, w.2.val (chart (i,t))=chart (i,w.1.val t)) :
    ∃ a : Mark, a≠1 ∧ Short T (2*m^(D+1+262144*7+400)+1) (a,(1 : A m)) := by
  classical
  let blocks := univ.map chart
  let fixedChart : Fin r ↪ Fin m :=
    ⟨fun i => chart (i,j),fun _ _ h => congrArg Prod.fst (chart.injective h)⟩
  let fixed := univ.map fixedChart
  have sb : (w.2*w.2).val.support ⊆ blocksᶜ := by
    intro x hx
    apply mem_compl.mpr
    rintro h
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_map.mp h
    apply mem_support.mp hx
    change w.2.val (w.2.val (chart (i,t)))=_
    rw [agrees,agrees]
    have two := DFunLike.congr_fun (congrArg Subtype.val invol) t
    exact congrArg (fun z => chart (i,z)) two
  have sf : w.2.val.support ⊆ fixedᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_support.mp hx (by change w.2.val (chart (i,j))=chart (i,j); rw [agrees,atJ])
  have nb := card_compl_add_card blocks
  have nf := card_compl_add_card fixed
  simp only [blocks,fixed,card_map,card_univ,Fintype.card_prod,Fintype.card_fin] at nb nf
  have sb' := card_le_card sb
  have sf' := card_le_card sf
  dsimp only [blocks] at sb'
  dsimp only [fixed] at sf'
  exact pure_of_sparse_square degree (F := 7) (by decide) gen wn wc (by omega) (by omega)

end BabaiSeressBoundedOrbitLaws
