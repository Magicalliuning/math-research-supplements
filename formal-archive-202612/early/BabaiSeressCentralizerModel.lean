import BabaiSeressLinearPins
import BabaiSeressBrayEven
import Mathlib.Data.ZMod.Basic

/-!
# 可固定任意 `k` 个指定点的线性对合族

在向量空间的四个副本上，`t` 交换第二个布尔坐标，线性变换在每个副本
上的作用相同。取奇特征域和维数 `2k+2`。小固定空间的线性对合可以
固定任意指定的 `k` 个点，整个模型子群中的非恒等词至多固定 `1/q`
比例的点，其中 `q` 是域的大小。
-/

namespace BabaiSeressCentralizerModel

open Equiv Equiv.Perm Finset Function Module BabaiSeressBrayEven BabaiSeressLinearPins

abbrev Points (V : Type*) := Bool × Bool × V

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]

private def act : Perm Bool × (V ≃ₗ[K] V) →* alternatingGroup (Points V) where
  toFun bg := ⟨prodCongrRight (fun _ : Bool => bg.1.prodCongr bg.2.toEquiv), by
    rw [mem_alternatingGroup,sign_prodCongrRight]
    rcases Int.units_eq_one_or (sign (bg.1.prodCongr bg.2.toEquiv)) with h|h <;> simp [h]⟩
  map_one' := by apply Subtype.ext; ext x <;> rfl
  map_mul' _ _ := by apply Subtype.ext; ext x <;> rfl

private abbrev fixed {A : Type*} [Fintype A] [DecidableEq A] (p : Perm A) :=
  Fintype.card {x : A // p x=x}

private theorem fixed_le (b : Perm Bool) (a : V ≃ₗ[K] V) :
    fixed ((act (b,a) : alternatingGroup (Points V)) : Perm (Points V)) ≤
      4*Fintype.card {v : V // a v=v} := by
  let f (x : {y : Points V // ((act (b,a) : alternatingGroup _) : Perm (Points V)) y=y}) :
      Bool × Bool × {v : V // a v=v} :=
    (x.val.1,x.val.2.1,⟨x.val.2.2,congrArg (fun y : Points V => y.2.2) x.2⟩)
  have inj : Injective f := by
    intro x y eq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Bool × Bool × {v : V // a v=v} => z.1) eq)
      (Prod.ext (congrArg (fun z : Bool × Bool × {v : V // a v=v} => z.2.1) eq)
      (congrArg (fun z : Bool × Bool × {v : V // a v=v} => z.2.2.val) eq))
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_bool] at bound
  dsimp only [fixed]
  omega

private theorem moved_bit {b : Perm Bool} (hb : b≠1) (j : Bool) : b j≠j := by
  have all : ∀ g : Perm Bool, g≠1 → ∀ i : Bool, g i≠i := by decide
  exact all b hb j

variable [Fintype K] [FiniteDimensional K V]

private theorem fixed_in_model (w : alternatingGroup (Points V))
    (hw : w ∈ (act (K := K) (V := V)).range) (ne : w≠1) :
    Fintype.card K*fixed (w : Perm (Points V)) ≤ Fintype.card (Points V) := by
  classical
  obtain ⟨⟨b,a⟩,rfl⟩ := hw
  by_cases hb : b=1
  · subst b
    have ha : a≠1 := by
      intro e
      apply ne
      rw [e]
      exact map_one act
    have bound := fixed_bound ha
    have small := Nat.mul_le_mul_left (Fintype.card K) (fixed_le 1 a)
    have total : Fintype.card (Points V)=4*Fintype.card V := by simp [Points]; omega
    rw [total]
    exact small.trans (by nlinarith only [Nat.mul_le_mul_left 4 bound])
  · have empty : IsEmpty {x : Points V // ((act (b,a) : alternatingGroup _) : Perm (Points V)) x=x} :=
      ⟨fun x => moved_bit hb x.val.2.1 (congrArg (fun y : Points V => y.2.1) x.2)⟩
    simp [fixed]

theorem linear_model {k : ℕ} (three : 3 ≤ Fintype.card K) (two : (2 : K)≠0)
    (dimension : finrank K V=2*k+2) :
    let n := Fintype.card (Points V)
    let F := 4*Fintype.card K^k
    ∃ (H : Subgroup (alternatingGroup (Points V))) (t : alternatingGroup (Points V))
      (x₀ : Points V) (U : Finset (alternatingGroup (Points V))),
      F^2<n ∧ t ∈ H ∧ t*t=1 ∧ (∀ x, (t : Perm (Points V)) x≠x) ∧
      n^k ≤ U.card*F^k ∧
      (∀ u ∈ U, u ∈ H ∧ u≠1 ∧ u*u=1 ∧ Commute t u ∧ (u : Perm (Points V)) x₀=x₀ ∧
        Fintype.card {x : Points V // (u : Perm (Points V)) x=x} ≤ F) ∧
      (∀ v : Fin k → Points V, ∃ u ∈ U, ∀ i, (u : Perm (Points V)) (v i)=v i) ∧
      (∀ w ∈ H, w≠1 → Fintype.card K*Fintype.card {x : Points V // (w : Perm (Points V)) x=x} ≤ n) := by
  classical
  let q := Fintype.card K
  let F := 4*q^k
  let H := (act (K := K) (V := V)).range
  let t := act (Equiv.boolNot,(1 : V ≃ₗ[K] V))
  let x₀ : Points V := (false,false,0)
  let Good (u : alternatingGroup (Points V)) := u ∈ H ∧ u≠1 ∧ u*u=1 ∧ Commute t u ∧
    (u : Perm (Points V)) x₀=x₀ ∧ fixed (u : Perm (Points V)) ≤ F
  let U := univ.filter Good
  have pins (v : Fin k → Points V) : ∃ u : U, ∀ i, (u.val : Perm (Points V)) (v i)=v i := by
    obtain ⟨a,ne,aa,fix,small⟩ := reflect_span (K := K) two (by omega : k<finrank K V)
      (fun i => (v i).2.2)
    let u := act ((1 : Perm Bool),a)
    have un : u≠1 := by
      intro e
      apply ne
      ext y
      exact congrArg (fun g : alternatingGroup (Points V) => ((g : Perm (Points V)) (false,false,y)).2.2) e
    have uu : u*u=1 := by
      rw [show u*u=act ((1 : Perm Bool),a*a) by rfl,aa]
      exact map_one act
    have cen : Commute t u := by apply Subtype.ext; ext x <;> rfl
    have fx : (u : Perm (Points V)) x₀=x₀ := by
      change (false,false,a 0)=(false,false,0)
      rw [map_zero]
    refine ⟨⟨u,mem_filter.mpr ⟨mem_univ _,⟨⟨_,rfl⟩,un,uu,cen,fx,
      (fixed_le 1 a).trans (Nat.mul_le_mul_left 4 small)⟩⟩⟩,fun i => ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (fix i))
  have fbound := tuple_cover_bound (F := F) U (fun u hu => (mem_filter.mp hu).2.2.2.2.2.2) pins
  have size : Fintype.card (Points V)=4*q^(2*k+2) := by
    simp only [Points,Fintype.card_prod,Fintype.card_bool,Module.card_eq_pow_finrank (K := K) (V := V),
      dimension]
    dsimp [q]; ring
  have limit : F^2<Fintype.card (Points V) := by
    rw [size,show 2*k+2=k*2+2 by omega,pow_add,pow_mul]
    have factor : 16 < 4*q^2 := by dsimp [q]; nlinarith
    have positive : 0<(q^k)^2 := by dsimp [q]; positivity
    dsimp [F]
    nlinarith only [Nat.mul_lt_mul_of_pos_right factor positive]
  refine ⟨H,t,x₀,U,limit,⟨_,rfl⟩,?_,?_,fbound,fun u hu => (mem_filter.mp hu).2,?_,fixed_in_model⟩
  · apply Subtype.ext
    ext ⟨i,b,x⟩ <;> cases b <;> rfl
  · rintro ⟨i,b,x⟩ e
    have bits := congrArg (fun y : Points V => y.2.1) e
    cases b <;> contradiction
  · intro v
    obtain ⟨u,hu⟩ := pins v
    exact ⟨u.val,u.2,hu⟩

theorem projected_agreement_bound {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℕ} (H : Subgroup (alternatingGroup X))
    (cap : ∀ w ∈ H, w≠1 → q*Fintype.card {x : X // (w : Perm X) x=x} ≤ Fintype.card X)
    {t u v : alternatingGroup X} (ht : t ∈ H) (hu : u ∈ H) (hv : v ∈ H)
    (diff : u≠v) (x₀ : X) (moved : (t : Perm X) x₀≠x₀)
    (ux : (u : Perm X) x₀=x₀) (vx : (v : Perm X) x₀=x₀)
    (A : Finset X) (hit : ∀ x ∈ A, (v : Perm X) x=(u : Perm X) x ∨
      (v : Perm X) x=(t : Perm X) ((u : Perm X) x)) :
    q*A.card ≤ 2*Fintype.card X := by
  classical
  have avoid : t*u≠v := by
    intro e
    have eq := congrArg (fun g : alternatingGroup X => (g : Perm X) x₀) e
    change (t : Perm X) ((u : Perm X) x₀)=(v : Perm X) x₀ at eq
    exact moved (by simpa only [ux,vx] using eq)
  let E (a : alternatingGroup X) := univ.filter (fun x : X => (v : Perm X) x=(a : Perm X) x)
  have size (a : alternatingGroup X) (mem : a ∈ H) (ne : a≠v) : q*(E a).card ≤ Fintype.card X := by
    have bound := cap (a⁻¹*v) (H.mul_mem (H.inv_mem mem) hv) (fun eq => ne (inv_mul_eq_one.mp eq))
    have e : E a=univ.filter (fun x : X => ((a⁻¹*v : alternatingGroup X) : Perm X) x=x) := by
      ext x
      simp only [E,mem_filter,mem_univ,true_and]
      exact (show (v : Perm X) x=(a : Perm X) x ↔ (a : Perm X).symm ((v : Perm X) x)=x
        from (a : Perm X).symm_apply_eq.symm)
    rwa [e,← Fintype.card_subtype] 
  have sub : A ⊆ E u ∪ E (t*u) := by
    intro x hx
    exact (hit x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have sum := Nat.mul_le_mul_left q ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.mul_add] at sum
  have b₁ := size u hu diff
  have b₂ := size (t*u) (H.mul_mem ht hu) avoid
  omega

/-- There are arbitrarily large prime fields for every prescribed tuple size
and every proposed positive density `1/C`. The bound covers the whole subgroup. -/
theorem obstruction (k C N : ℕ) :
    ∃ (p : ℕ) (prime : p.Prime),
      letI : NeZero p := ⟨prime.ne_zero⟩
      N≤p ∧ C<p ∧
      let X := Points (Fin (2*k+2) → ZMod p)
      ∃ (F : ℕ) (H : Subgroup (alternatingGroup X)) (t : alternatingGroup X)
        (x₀ : X) (U : Finset (alternatingGroup X)),
        F^2<Fintype.card X ∧ t ∈ H ∧ t*t=1 ∧ (∀ x, (t : Perm X) x≠x) ∧
        Fintype.card X^k ≤ U.card*F^k ∧
        (∀ u ∈ U, u ∈ H ∧ u≠1 ∧ u*u=1 ∧ Commute t u ∧ (u : Perm X) x₀=x₀ ∧
          Fintype.card {x : X // (u : Perm X) x=x} ≤ F) ∧
        (∀ v : Fin k → X, ∃ u ∈ U, ∀ i, (u : Perm X) (v i)=v i) ∧
        ∀ w ∈ H, w≠1 → C*Fintype.card {x : X // (w : Perm X) x=x}<Fintype.card X := by
  obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (max (max N (C+1)) 3)
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero p := ⟨prime.ne_zero⟩
  have two : (2 : ZMod p)≠0 := by
    intro eq
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eq)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  let V := Fin (2*k+2) → ZMod p
  have rank : finrank (ZMod p) V=2*k+2 := by simp [V]
  obtain ⟨H,t,x₀,U,low,th,tt,move,count,good,pin,bound⟩ := linear_model
    (by rw [ZMod.card]; omega) two rank
  refine ⟨p,prime,by omega,by omega,4*Fintype.card (ZMod p)^k,H,t,x₀,U,
    low,th,tt,move,count,good,pin,?_⟩
  intro w hw ne
  have le := bound w hw ne
  rw [ZMod.card] at le
  let j := Fintype.card {x : Points V // (w : Perm (Points V)) x=x}
  change p*j ≤ _ at le
  change C*j < _
  by_cases zero : j=0
  · rw [zero,Nat.mul_zero]; exact Fintype.card_pos
  · exact (Nat.mul_lt_mul_of_pos_right (by omega : C<p) (by omega : 0<j)).trans_le le

end BabaiSeressCentralizerModel

#print axioms BabaiSeressCentralizerModel.linear_model
#print axioms BabaiSeressCentralizerModel.projected_agreement_bound
#print axioms BabaiSeressCentralizerModel.obstruction
