import BabaiSeressAffineColors
import BabaiSeressPowerBarrier
import Mathlib.NumberTheory.Bertrand

/-! # A simultaneous obstruction to power searches on balanced coarsenings -/

namespace BabaiSeressCoarsenedPowers

open Equiv Equiv.Perm Finset BabaiSeressLayerRepair
open scoped Classical

private theorem disagreements {K C : Type*} [Fintype K] [DecidableEq C] (c : K → C)
    (balanced : ∀ i, 2*(univ.filter fun t => c t=i).card≤Fintype.card K) :
    Fintype.card K^2≤2*(univ.filter fun z : K × K => c z.1≠c z.2).card := by
  classical
  let row (x : K) := (univ.filter fun y => c y≠c x).card
  have each (x : K) : Fintype.card K≤2*row x := by
    have split := univ.card_filter_add_card_filter_not (fun y => c y=c x)
    have small := balanced (c x)
    change (univ.filter fun y => c y=c x).card + row x=Fintype.card K at split
    omega
  have count : (univ.filter fun z : K × K => c z.1≠c z.2).card=∑ x, row x := by
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    unfold row; rw [card_filter]
    apply sum_congr rfl; intro y _
    exact if_congr ne_comm rfl rfl
  have add := sum_le_sum (s := (univ : Finset K)) (fun x _ => each x)
  simpa only [count,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sq] using add

/-- Every positive polynomially bounded power of the same alternating
permutation crosses a positive fraction of the points, for every balanced
coarsening of a single coloring. The power and coarsening may both vary. -/
theorem all_short_powers (D N : ℕ) :
    ∃ (n p : ℕ) (_ : Fact p.Prime), N≤n ∧ n<p ∧ p≤2*n ∧
      ∃ (h : alternatingGroup (Fin n × (ZMod p × ZMod p))) (r : Fin n × (ZMod p × ZMod p) → ZMod p),
      (∀ v, (univ.filter fun x => r x=v).card=n*p) ∧
      ∀ e : ℕ, 0<e → e≤(n*p^2)^D → ∀ c : ZMod p → ℕ,
        (∀ i, 2*(univ.filter fun t => c t=i).card≤p) →
        n*p^2≤4*(crossings (c ∘ r) (h.val^e)).card := by
  classical
  obtain ⟨n,large,g,_,_,hard⟩ :=
    BabaiSeressPowerBarrier.polynomial_powers_few_fixed (4*D) (max 4 N) 2
  have four : 4≤n := (le_max_left ..).trans large
  obtain ⟨p,prime,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let : Fact p.Prime := ⟨prime⟩
  have sz : Fintype.card (ZMod p)=p := ZMod.card _
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n)≤Fintype.card (ZMod p) by rw [Fintype.card_fin,sz]; omega)
  let u := g.val.prodCongr (Equiv.refl (ZMod p × ZMod p))
  have even : u∈alternatingGroup (Fin n × (ZMod p × ZMod p)) := by
    rw [mem_alternatingGroup]
    change sign (prodCongrLeft (fun _ : ZMod p × ZMod p => g.val))=1
    simp [sign_prodCongrLeft,mem_alternatingGroup.mp g.2]
  let h : alternatingGroup (Fin n × (ZMod p × ZMod p)) := ⟨u,even⟩
  let r (v : Fin n × (ZMod p × ZMod p)) := v.2.1*code v.1+v.2.2
  refine ⟨n,p,⟨prime⟩,(le_max_right ..).trans large,lower,upper,h,r,?_,?_⟩
  · intro v
    rw [card_filter,Fintype.sum_prod_type]
    have fibers (x : Fin n) : (∑ w : ZMod p × ZMod p, if r (x,w)=v then 1 else 0)=p := by
      rw [Fintype.sum_prod_type]
      have hit (a b : ZMod p) : r (x,(a,b))=v ↔ b=v-a*code x := by
        change a*code x+b=v ↔ _
        rw [add_comm,eq_sub_iff_add_eq]
      have inner (a : ZMod p) : (∑ b : ZMod p, if r (x,(a,b))=v then 1 else 0)=(1:ℕ) := by
        simp_rw [hit]
        exact Finset.sum_ite_eq' _ _ _ |>.trans (by simp)
      simp only [inner,sum_const,card_univ,nsmul_eq_mul,mul_one,sz,Nat.cast_id]
    calc
      _ = ∑ _ : Fin n, p := sum_congr rfl (fun x _ => fibers x)
      _ = n*p := by simp
  · intro e pos bound c bal
    have size : n*p^2≤n^4 := calc
      _ ≤ n*(2*n)^2 := by gcongr
      _ = 4*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ four
      _ = _ := by ring
    have limit := (Nat.pow_le_pow_left size D).trans_eq (pow_mul n 4 D).symm
    have few := hard e pos (bound.trans (limit.trans (Nat.le_mul_of_pos_left _ (by decide : 0<255))))
    have full : (g.val^e).support.card≤n := by simpa using (card_le_univ (g.val^e).support)
    have moved : n≤2*(g.val^e).support.card := by omega
    have diff := disagreements (K := ZMod p) c (by simpa only [ZMod.card] using bal)
    rw [ZMod.card] at diff
    have eq := BabaiSeressAffineColors.exact_crossings code g.val e c
    change (crossings (c ∘ r) (h.val^e)).card=_ at eq
    rw [eq]
    have arithmetic (u v : ℕ) : (2*u)*(2*v)=4*(u*v) := by ring
    have product := Nat.mul_le_mul moved diff
    rw [arithmetic] at product
    convert! product using 1
    all_goals congr!

end BabaiSeressCoarsenedPowers

#print axioms BabaiSeressCoarsenedPowers.all_short_powers
