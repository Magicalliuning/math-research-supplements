import BabaiSeressSquareSurgery
import BabaiSeressBlockDiameter

/-! # 从循环的无向公共边得到短交换子 -/

namespace BabaiSeressBrokenEdges

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressSquareSurgery
open scoped Classical

universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- A step of `p` uses neither of the two neighbours supplied by `a`. -/
def breaks (a p : Perm X) : Finset X :=
  univ.filter fun x => p x ≠ a x ∧ p x ≠ a.symm x

private theorem follows {a p : Perm X} {x : X} (good : x ∉ breaks a p) :
    p x = a x ∨ p x = a.symm x := by
  by_cases h : p x=a x
  · exact Or.inl h
  · exact Or.inr (by by_contra bad; exact good (mem_filter.mpr ⟨mem_univ _,h,bad⟩))

/-- Each pair of successive unbroken `p`-edges gives a distinct `a`-edge
where the two orders of composition agree. The pair may run backwards. -/
theorem commutation_defects (a p : Perm X) (noTwo : ∀ x, p (p x) = x → p x = x) :
    distance (a*p) (p*a) ≤ 2*(breaks a p).card := by
  classical
  let E := breaks a p
  let excluded := E ∪ E.map p.symm.toEmbedding
  let clean := excludedᶜ
  let agreeSet := univ.filter fun x => (a*p) x = (p*a) x
  have good (x : clean) : x.val ∉ E ∧ p x.val ∉ E := by
    have h := mem_compl.mp x.property
    refine ⟨fun hx => h (mem_union_left _ hx),fun hx => h (mem_union_right _ ?_)⟩
    exact mem_map.mpr ⟨p x.val,hx,p.symm_apply_apply _⟩
  let edge (x : clean) := if p x.val = a x.val then x.val else p x.val
  have agree (x : clean) : edge x ∈ agreeSet := by
    obtain ⟨first,second⟩ := good x
    by_cases fixed : p x.val=x.val
    · have af : a x.val=x.val := by
        rcases follows first with f|r
        · exact f.symm.trans fixed
        · have h : a.symm x.val=x.val := r.symm.trans fixed
          simpa only [apply_symm_apply] using (congrArg a h).symm
      simp [agreeSet,edge,mul_apply,fixed,af]
    have noBack : p (p x.val)≠x.val := fun h => fixed (noTwo x.val h)
    obtain next|back := follows second
    · by_cases f : p x.val = a x.val
      · apply mem_filter.mpr
        simpa only [edge,if_pos f,mul_apply,← f,true_and,mem_univ] using next.symm
      · have r := (follows first).resolve_left f
        exact (noBack (by simpa only [r,apply_symm_apply] using next)).elim
    · by_cases f : p x.val = a x.val
      · exact (noBack (by simpa only [f,symm_apply_apply] using back)).elim
      · have r := (follows first).resolve_left f
        have step : a (p x.val)=x.val := r ▸ a.apply_symm_apply x.val
        apply mem_filter.mpr
        simp only [mem_univ,true_and,edge,if_neg f,mul_apply,back,apply_symm_apply,step]
  let pick (x : clean) : agreeSet := ⟨edge x,agree x⟩
  have inj : Function.Injective pick := by
    intro x y eq
    have same : edge x=edge y := congrArg Subtype.val eq
    by_cases f : p x.val=a x.val <;> by_cases g : p y.val=a y.val
    · exact Subtype.ext (by simpa only [edge,if_pos f,if_pos g] using same)
    · have e : x.val=p y.val := by simpa only [edge,if_pos f,if_neg g] using same
      have r := (follows (good y).1).resolve_left g
      exact Subtype.ext (e.trans (noTwo y.val (by rw [← e,f,e,r,apply_symm_apply])))
    · have e : p x.val=y.val := by simpa only [edge,if_neg f,if_pos g] using same
      have r := (follows (good x).1).resolve_left f
      exact Subtype.ext ((noTwo x.val (by rw [e,g,← e,r,apply_symm_apply])).symm.trans e)
    · exact Subtype.ext (p.injective (by simpa only [edge,if_neg f,if_neg g] using same))
  have count : clean.card≤agreeSet.card := by simpa using Fintype.card_le_of_injective pick inj
  have cap : excluded.card≤E.card+E.card := by
    simpa only [excluded,card_map] using card_union_le E (E.map p.symm.toEmbedding)
  have partition := card_compl_add_card excluded
  have rest := univ.card_filter_add_card_filter_not (fun x => (a*p) x=(p*a) x)
  change excludedᶜ.card≤agreeSet.card at count
  have parts : agreeSet.card+distance (a*p) (p*a)=Fintype.card X := by
    rw [distance_eq_card_filter]
    exact rest.trans (card_univ)
  change distance (a*p) (p*a) ≤ 2*E.card
  omega

/-- On one full cycle, commutation propagates agreement with either
orientation at one point to the entire cycle. -/
theorem noncommuting_of_some_breaks (a p : Perm X)
    (full : a.IsCycleOn (univ : Finset X))
    (lo : 0 < (breaks a p).card) (hi : (breaks a p).card < Fintype.card X) :
    ¬Commute a p := by
  intro comm
  obtain ⟨bad,hb⟩ := card_pos.mp lo
  obtain ⟨x,hx⟩ : ∃ x, x ∉ breaks a p := by
    by_contra! h
    have eq := eq_univ_of_forall h
    simp [eq] at hi
  obtain ⟨i,_,hit⟩ := full.exists_pow_eq (mem_univ x) (mem_univ bad)
  have shift (b : Perm X) (c : Commute a b) : (a^i) (b x)=b bad := by
    have e := congrArg (fun u : Perm X => u x) (c.pow_left i).eq
    simpa only [mul_apply,hit] using e
  obtain forward|back := follows hx
  · exact (mem_filter.mp hb).2.1 (((shift p comm).symm.trans
      (congrArg (fun y => (a^i) y) forward)).trans (shift a (Commute.refl a)))
  · exact (mem_filter.mp hb).2.2 (((shift p comm).symm.trans
      (congrArg (fun y => (a^i) y) back)).trans (shift a⁻¹ (Commute.refl a).inv_right))

/-- The two words are measured in the input generating set. The second
permutation may have several orbits and fixed points. -/
theorem diameter_of_broken_edges (D : ℕ) : ∃ C : ℕ,
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (S : Set (alternatingGroup X)),
    Subgroup.closure S=⊤ → ∀ a p : alternatingGroup X,
    Short S (Fintype.card X^D) a → Short S (Fintype.card X^D) p →
    a.val.IsCycleOn (univ : Finset X) → (∀ x, p.val (p.val x) = x → p.val x = x) →
    0 < (breaks a.val p.val).card → 8*(breaks a.val p.val).card ≤ Fintype.card X →
    (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{u} (D+1)
  refine ⟨C,?_⟩
  intro X _ _ S gen a p ac pc full back lo cap
  let w := (a*p)⁻¹*(p*a)
  have ne : w≠1 := by
    intro h
    exact noncommuting_of_some_breaks a.val p.val full lo (by omega)
      (congrArg Subtype.val (inv_mul_eq_one.mp h))
  have cost := short_mul (short_inv (short_mul ac pc)) (short_mul pc ac)
  have budget : (Fintype.card X^D+Fintype.card X^D)+(Fintype.card X^D+Fintype.card X^D)
      ≤ Fintype.card X^(D+1) := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card X^D) (show 4≤Fintype.card X by omega)]
  apply finish X S gen (by omega) w ne (short_mono budget cost)
  left
  have bound := commutation_defects a.val p.val back
  change w.val.support.card ≤ _ at bound
  omega

/-- Three broken edges can contribute six points even within the `n/8`
regime, for two full cycles related by an even permutation. -/
theorem sharp_at_twenty_five :
    let a := finRotate 25
    let s : Perm (Fin 25) := swap 1 2 * swap 3 4
    let p := s*a*s⁻¹
    (breaks a p).card=3 ∧ distance (a*p) (p*a)=6 := by
  dsimp only
  rw [distance_eq_card_filter]
  decide

end BabaiSeressBrokenEdges

#print axioms BabaiSeressBrokenEdges.commutation_defects
#print axioms BabaiSeressBrokenEdges.noncommuting_of_some_breaks
#print axioms BabaiSeressBrokenEdges.diameter_of_broken_edges
#print axioms BabaiSeressBrokenEdges.sharp_at_twenty_five
