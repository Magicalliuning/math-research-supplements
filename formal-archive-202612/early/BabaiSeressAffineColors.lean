import BabaiSeressLayerRepair

/-! # Crossings of every coarsening under the same lifted permutation -/

namespace BabaiSeressAffineColors

open Equiv Equiv.Perm Finset BabaiSeressLayerRepair
open scoped Classical

variable {X K C : Type*} [Fintype X] [Fintype K] [Field K] [DecidableEq C]

private def pair (x y : K) (ne : x≠y) : (K × K) ≃ (K × K) where
  toFun w := (w.1*x+w.2,w.1*y+w.2)
  invFun z :=
    let a := (z.1-z.2)/(x-y)
    (a,z.1-a*x)
  left_inv := by
    rintro ⟨a,b⟩
    dsimp
    have h : (a*x+b-(a*y+b))/(x-y)=a := by
      apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; ring
    rw [h]; simp
  right_inv := by
    rintro ⟨u,v⟩
    dsimp
    apply Prod.ext
    · ring
    · field_simp [sub_ne_zero.mpr ne]; ring

/-- The finite field labels are pairwise independent at distinct inputs.
The identity applies to every choice of the coloring, including every
coarsening chosen after the permutation and exponent are known. -/
theorem exact_crossings (code : X ↪ K) (g : Perm X) (e : ℕ) (c : K → C) :
    let p := g.prodCongr (Equiv.refl (K × K))
    let r (v : X × (K × K)) := c (v.2.1*code v.1+v.2.2)
    (crossings r (p^e)).card=(g^e).support.card*
      (univ.filter fun z : K × K => c z.1≠c z.2).card := by
  classical
  let p := g.prodCongr (Equiv.refl (K × K))
  let r (v : X × (K × K)) := c (v.2.1*code v.1+v.2.2)
  let score (z : K × K) : ℕ := if c z.1≠c z.2 then 1 else 0
  let total := ∑ z, score z
  have acts (j : ℕ) (x : X) (w : K × K) : (p^j) (x,w)=((g^j) x,w) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [pow_succ',pow_succ' g,mul_apply,ih]; rfl
  have one (x : X) : (∑ w : K × K, if r ((p^e) (x,w))≠r (x,w) then 1 else 0)=
      if (g^e) x≠x then total else 0 := by
    by_cases eq : (g^e) x=x
    · simp [acts,eq]
    · rw [if_pos eq]
      simp only [acts]
      exact Equiv.sum_comp (pair (code ((g^e) x)) (code x) (code.injective.ne eq)) score
  change (crossings r (p^e)).card=_
  have cardinal : (univ.filter fun z : K × K => c z.1≠c z.2).card=total := card_filter ..
  rw [cardinal,crossings,card_filter,Fintype.sum_prod_type]
  simp only [one]
  have support : (g^e).support=univ.filter (fun x => (g^e) x≠x) := by
    ext x; simp
  simp [support,sum_ite]

end BabaiSeressAffineColors

#print axioms BabaiSeressAffineColors.exact_crossings
