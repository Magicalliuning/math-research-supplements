import BabaiSeressCrossingValues
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Short words with specified marks and excluded crossing counts

The finite-dimensional span argument is the short distinguishing-word
argument for weighted automata (Kiefer et al., FOSSACS 2012). We apply it
to the original Cayley graph and a polynomial in a crossing count.
-/

namespace BabaiSeressMarkedObservations

open Module Submodule Finset Function Equiv BabaiSeressDiameterTransfer BabaiSeressLayerRepair
open scoped Classical

variable {G : Type*} [Group G] {S : Set G}

theorem short_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (gen : Subgroup.closure S=⊤) (v : G → V) (shift : G → V →ₗ[K] V)
    (right : ∀ h g, shift h (v g)=v (g*h)) (u : G) :
    v u∈Submodule.span K {b | ∃ g, Short S (finrank K V) g ∧ v g=b} := by
  classical
  let points (j : ℕ) : Set V := {b | ∃ g, Short S j g ∧ v g=b}
  let W (j : ℕ) := Submodule.span K (points j)
  have inc {i j : ℕ} (ij : i≤j) : W i≤W j := by
    apply Submodule.span_mono
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,short_mono ij hg,rfl⟩
  obtain ⟨d,dc,stationary⟩ : ∃ d≤finrank K V, W d=W (d+1) := by
    by_contra! grows
    have lower (j : ℕ) (hj : j≤finrank K V+1) : j≤finrank K (W j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have strict := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (inc (Nat.le_succ j)) (grows j (by omega)))
        exact (Nat.succ_le_succ (ih (by omega))).trans strict
    have bound := (W (finrank K V+1)).finrank_le
    have big := lower _ (le_refl _)
    omega
  have step {h : G} (hc : Short S 1 h) : W d≤(W d).comap (shift h) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change shift h (v g)∈W d
    rw [right,stationary]
    exact Submodule.subset_span ⟨g*h,short_mul hg hc,rfl⟩
  have invariant (h : G) (hg : h∈Subgroup.closure S) :
      ∀ g, v g∈W d ↔ v (g*h)∈W d := by
    induction hg using Subgroup.closure_induction with
    | mem h hh =>
      intro g
      constructor
      · intro hm; simpa only [right] using (show shift h (v g)∈W d from step (short_generator hh) hm)
      · intro hm
        simpa only [right,mul_inv_cancel_right] using
          (show shift h⁻¹ (v (g*h))∈W d from step (short_inv (short_generator hh)) hm)
    | one => simp
    | mul a b _ _ ha hb => intro g; simpa only [mul_assoc] using (ha g).trans (hb (g*a))
    | inv a _ ha => intro g; simpa using (ha (g*a⁻¹)).symm
  have first : v 1∈W d := Submodule.subset_span ⟨1,(by intro x; simp : Short S d 1),rfl⟩
  have last : v u∈W d := by simpa using (invariant u (gen ▸ Subgroup.mem_top _) 1).mp first
  exact inc dc last

/-- The input positions and observations may be unrelated. All summands are
evaluated on a single word from the original generating set. -/
theorem short_observation {I Y K : Type*} [Fintype I] [Fintype Y] [MulAction G Y] [Field K]
    (gen : Subgroup.closure S=⊤) (start : I → Y) (F : I → Y → K) {u : G}
    (hit : (∑ i, F i (u • start i))≠0) :
    ∃ w, Short S (Fintype.card I * Fintype.card Y) w ∧ (∑ i, F i (w • start i))≠0 := by
  let V := (I × Y) → K
  let v (g : G) : V := fun t => F t.1 (g • t.2)
  let shift (h : G) : V →ₗ[K] V :=
    { toFun := fun b t => b (t.1,h • t.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let test : V →ₗ[K] K :=
    { toFun := fun b => ∑ i, b (i,start i)
      map_add' := by intro _ _; exact sum_add_distrib
      map_smul' := by intro _ _; exact (mul_sum ..).symm }
  have member := short_span gen v shift (fun h g => funext fun t => by simp [v,shift,mul_smul]) u
  by_contra! no
  apply hit
  change v u∈LinearMap.ker test
  apply (Submodule.span_le.mpr ?_) member
  rintro _ ⟨g,gc,rfl⟩
  exact no g (by simpa [V,Module.finrank_fintype_fun_eq_card] using gc)

/-- Exclude any finite list of joint local tests. Different factors may
test different observables over the same field. -/
theorem short_factors {I Y K : Type*} [Fintype I] [Fintype Y] [MulAction G Y] [Field K]
    (gen : Subgroup.closure S=⊤) {k : ℕ} (start : Fin k → I → Y) (F : Fin k → I → Y → K)
    {u : G} (good : ∀ i, (∑ x, F i x (u • start i x))≠0) :
    ∃ h, Short S ((Fintype.card I*Fintype.card Y)^k) h ∧
      ∀ i, (∑ x, F i x (h • start i x))≠0 := by
  classical
  let s (x : Fin k → I) (i : Fin k) := start i (x i)
  let f (x : Fin k → I) (y : Fin k → Y) := ∏ i, F i (x i) (y i)
  have expand (g : G) : (∑ x, f x (g • s x))=∏ i, ∑ z, F i z (g • start i z) :=
    (Fintype.prod_sum (fun i z => F i z (g • start i z))).symm
  have hit : (∑ x, f x (u • s x))≠0 := by
    rw [expand]; exact prod_ne_zero_iff.mpr (fun i _ => good i)
  obtain ⟨h,hc,yes⟩ := short_observation gen s f hit
  rw [expand] at yes
  exact ⟨h,by simpa [Fintype.card_fun,mul_pow] using hc,fun i => prod_ne_zero_iff.mp yes i (mem_univ i)⟩

variable {X C : Type*} [Fintype X] [Nonempty X] [DecidableEq C] [MulAction G X]

/-- Simultaneous original-word bound for `m` marked images and exclusion of
`k` crossing counts. The five-mark case costs at most `n^(5+2k)`. -/
theorem marked_avoid (gen : Subgroup.closure S=⊤) (r : X → C) (m k : ℕ)
    (pin : Fin m → X) (bad : Fin k → ℕ) (u : G)
    (ok : ∀ i, (crossings r (MulAction.toPerm u)).card≠bad i) :
    ∃ g, Short S (Fintype.card X^(m+2*k)) g ∧ (∀ i, g • pin i=u • pin i) ∧
      ∀ i, (crossings r (MulAction.toPerm g)).card≠bad i := by
  classical
  let I := Fin k → X
  let Y := (Fin m → X) × I
  let start (x : I) : Y := (pin,x)
  let entry (i : Fin k) (x y : X) : ℚ := (if r y≠r x then 1 else 0)-(bad i : ℚ)/Fintype.card X
  let F (x : I) (y : Y) : ℚ :=
    if y.1=u • pin then ∏ i, entry i (x i) (y.2 i) else 0
  have eval (g : G) : (∑ x, F x (g • start x))=
      if g • pin=u • pin then ∏ i, (((crossings r (MulAction.toPerm g)).card : ℚ)-bad i) else 0 := by
    by_cases good : g • pin=u • pin
    · rw [if_pos good]
      have col (i : Fin k) : (∑ x, entry i x (g • x))=((crossings r (MulAction.toPerm g)).card : ℚ)-bad i := by
        have hn : (Fintype.card X : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
        simp only [entry,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,crossings,card_filter,
          Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,MulAction.toPerm_apply]
        rw [mul_comm (Fintype.card X : ℚ),div_mul_cancel₀ _ hn]
      change (∑ x : I, if g • pin=u • pin then ∏ i, entry i (x i) (g • x i) else 0)=_
      simp only [if_pos good,←col]
      exact (Fintype.prod_sum (fun i x => entry i x (g • x))).symm
    · change (∑ x : I, if g • pin=u • pin then ∏ i, entry i (x i) (g • x i) else 0)=_
      simp [good]
  have win : (∑ x, F x (u • start x))≠0 := by
    rw [eval,if_pos rfl]
    exact prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (by exact_mod_cast ok i))
  obtain ⟨g,cost,hit⟩ := short_observation gen start F win
  rw [eval] at hit
  by_cases good : g • pin=u • pin
  · rw [if_pos good] at hit
    refine ⟨g,?_,fun i => congrFun good i,fun i eq => (prod_ne_zero_iff.mp hit i (mem_univ i)) (by rw [eq,sub_self])⟩
    apply short_mono _ cost
    simp only [I,Y,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,
      Nat.mul_comm 2 k,pow_mul]
    exact (by ring : Fintype.card X^k*(Fintype.card X^m*Fintype.card X^k)=
      Fintype.card X^m*(Fintype.card X^k)^2).le
  · exact (hit (if_neg good)).elim

end BabaiSeressMarkedObservations

#print axioms BabaiSeressMarkedObservations.short_span
#print axioms BabaiSeressMarkedObservations.short_observation
#print axioms BabaiSeressMarkedObservations.short_factors
#print axioms BabaiSeressMarkedObservations.marked_avoid
