import BabaiSeressTranslationLift

/-! # Keeping the marked triple in the word obtained from local translations -/

namespace BabaiSeressAnchoredLift

open Equiv Equiv.Perm Finset Function BabaiSeressConjectures BabaiSeressDiameterTransfer
  BabaiSeressConjugacyProfiles BabaiSeressDiscrepancySpan BabaiSeressTranslationLift
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem on_triple {l : ℕ} (a : Fin l → Alt X) (z : Alt X) (x : X)
    (cube : z.val^3=1) (moved : x∈z.val.support)
    (same : ∀ i y, y∈z.val.support → (a i).val y=z.val y) :
    agreesAt (p := 3) a z x := by
  classical
  let b := z.val x
  let c := z.val b
  have last : z.val c=x := by
    change z.val (z.val (z.val x))=x
    simpa only [pow_succ',pow_zero,mul_one,mul_apply,one_apply] using
      DFunLike.congr_fun cube x
  have bx : b≠x := mem_support.mp moved
  have cb : c≠b := fun eq => bx (z.val.injective eq)
  have cx : c≠x := fun eq => bx ((congrArg z.val eq).symm.trans last)
  let B : Finset X := {x,b,c}
  let f (y : X) : ZMod 3 := if y=x then 0 else if y=b then 1 else 2
  have mb : b∈z.val.support := z.val.apply_mem_support.mpr moved
  have mc : c∈z.val.support := z.val.apply_mem_support.mpr mb
  have chart : actsOn a B f (fun _ => 1) := by
    intro i y hy
    simp only [B,mem_insert,mem_singleton] at hy
    rcases hy with hy|hy|hy <;> subst y
    · rw [same i _ moved]
      change b∈B ∧ f b=f x+1
      simp [B,f,bx]
    · rw [same i _ mb]
      change c∈B ∧ f c=f b+1
      simp [B,f,cx,cb,bx]; decide
    · rw [same i _ mc,last]
      change x∈B ∧ f x=f c+1
      simp [B,f,cx,cb]; decide
  refine ⟨B,by simp [B],by change b∈B; simp [B],fun i y hy => (chart i y hy).1,?_⟩
  intro y hy different
  refine ⟨f,fun _ => 1,chart,?_⟩
  change f y≠f b
  simp only [B,mem_insert,mem_singleton] at hy
  rcases hy with hy|hy|hy <;> subst y
  · simp [f,bx]
  · exact (different rfl).elim
  · simp [f,bx,cx,cb]; decide

/-- Every generating set admits one short family of discrepancies and a
nonidentity product. Failure of a polynomial diameter bound forces many
points where the local translation test for this same family fails. -/
theorem diameter_or_failed_lifts : ∃ C : ℕ, ∀ n : ℕ, 500≤n →
    ∀ S : Set (Alt (Fin n)), Subgroup.closure S=⊤ → ∀ v : Fin 5 ↪ Fin n,
    ∃ d u : Alt (Fin n), Short S (n^6) d ∧ Odd (orderOf d) ∧
      (errorWord d (d^4) u).val.support={v 0,v 1,v 2} ∧
      ∃ l≤n^2, ∃ (h : Fin l → Alt (Fin n)) (c : Fin l → ZMod 3),
        (∀ i, Short S (n^8) (h i)) ∧
        let a := fun i => errorWord d (d^4) (h i)
        let z := errorWord d (d^4) u
        (∀ i y, y∈z.val.support → (a i).val y=z.val y) ∧
        (∑ i, c i • graph (ZMod 3) (a i))=graph (ZMod 3) z ∧
        ∃ w, w≠1 ∧ Short S (n^11) w ∧ w.val (v 0)=z.val (v 0) ∧
          w.val.support.card≤3+(univ.filter fun x => ¬agreesAt (p := 3) a z x).card ∧
          ((cayleyGraph S).diam≤n^C ∨ n<4*(3+(univ.filter fun x => ¬agreesAt (p := 3) a z x).card)) := by
  classical
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} 11
  refine ⟨C,fun n large S gen v => ?_⟩
  obtain ⟨d,u,dc,odd,known⟩ := BabaiSeressExactMarker.exact_three_point_error gen v (by simp; omega)
  simp only [Fintype.card_fin] at dc
  let z := errorWord d (d^4) u
  have support : z.val.support={v 0,v 1,v 2} := known
  let P : Fin 3 → Fin n := ![v 0,v 1,v 2]
  let s (j : Fin 3) := u.val.symm (P j)
  let t (j : Fin 3) := d.val (s j)
  obtain ⟨l,lc,h,c,short,eq⟩ := graph_combination (ZMod 3) gen (3+3) (Fin.append s t) d (d^4) u
  simp only [Fintype.card_fin] at lc short
  let a (i : Fin l) := errorWord d (d^4) (h i)
  have pinned (i : Fin l) (j : Fin 3) : (a i).val (P j)=z.val (P j) := by
    have left := (short i).2 (Fin.castAdd 3 j)
    have right := (short i).2 (Fin.natAdd 3 j)
    rw [Fin.append_left] at left
    rw [Fin.append_right] at right
    have back : (h i).val.symm (P j)=s j := (h i).val.symm_apply_eq.mpr (by
      simpa only [s,Equiv.apply_symm_apply] using left.symm)
    change (d^4).val.symm ((h i).val (d.val ((h i).val.symm (P j))))=
      (d^4).val.symm (u.val (d.val (s j)))
    rw [back]; exact congrArg (d^4).val.symm right
  have same (i : Fin l) (y : Fin n) (hy : y∈z.val.support) : (a i).val y=z.val y := by
    rw [support] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact pinned i 0
    · exact pinned i 1
    · exact pinned i 2
  have size : z.val.support.card=3 := by
    rw [support]
    simp [v.injective.eq_iff]
  have three : z.val^3=1 := (card_support_eq_three_iff.mp size).orderOf ▸ pow_orderOf_eq_one z.val
  have moves : v 0∈z.val.support := by simp [support]
  have cert := on_triple a z (v 0) three moves same
  have cost (i : Fin l) : Short S (5*n^6+2*n^8) (a i) := by
    have dp : Short S (4*n^6) (d^4) := by
      simpa only [show d^4=d*d*(d*d) by rw [show 4=2+2 by decide,pow_add,sq],show 4*n^6=(n^6+n^6)+(n^6+n^6) by ring]
        using short_mul (short_mul dc dc) (short_mul dc dc)
    have hcost : Short S (n^8) (h i) := (short i).1
    exact short_mono (by omega) (short_mul (short_inv dp) (short_mul (short_mul hcost dc) (short_inv hcost)))
  obtain ⟨w,wc,agree,sparse⟩ := almost_everywhere a c z cost eq
  rw [size] at sparse
  have ne : w≠1 := fun he => mem_support.mp moves ((agree _ cert).symm.trans (he ▸ rfl))
  have length : Short S (n^11) w := by
    apply short_mono _ wc
    have grow := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤8)
    calc
      _ ≤ n^2*(3*(5*n^8+2*n^8)) := by gcongr
      _ = 21*n^10 := by ring
      _ ≤ n*n^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ⟨d,u,dc,odd,support,l,lc,h,c,fun i => (short i).1,same,eq,w,ne,length,agree _ cert,sparse,?_⟩
  by_cases small : 4*(3+(univ.filter fun x => ¬agreesAt (p := 3) a z x).card)≤n
  · left
    simpa using finish (Fin n) S gen (by simp; omega) w ne (by simpa using length)
      (Or.inl (by simpa using (Nat.mul_le_mul_left 4 sparse).trans small))
  · exact Or.inr (Nat.lt_of_not_ge small)

end BabaiSeressAnchoredLift

#print axioms BabaiSeressAnchoredLift.diameter_or_failed_lifts
