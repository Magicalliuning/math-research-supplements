import Mathlib.Tactic

namespace AllExceptions
open Finset

theorem old_capacity (p old pages cross : ℕ)
    (one : pages≤1) (base : old+pages≤p)
    (spokes : old+2*cross≤p) : old+pages+cross ≤ p := by omega

theorem equality_shapes (p old pages cross : ℕ)
    (one : pages≤1) (base : old+pages≤p)
    (spokes : old+2*cross≤p) (sat : old+pages+cross=p) :
    (old=p ∧ pages=0 ∧ cross=0) ∨
    (old+1=p ∧ pages=1 ∧ cross=0) ∨
    (old+2=p ∧ pages=1 ∧ cross=1) := by omega

theorem split_saturation (p r old core : ℕ)
    (a : old≤p) (b : core≤r) (full : old+core=p+r) :
    old=p ∧ core=r := by omega

theorem few_untouched (p old cross : ℕ) (cases :
    old=p ∧ cross=0 ∨ old+1=p ∧ cross=0 ∨ old+2=p ∧ cross=1) :
    p≤old+2*cross+1 := by omega

theorem degree_allowance (k a z : ℕ) (ind : k≤a) (upper : z≤1+k) :
    z≤a+1 := by omega

theorem cross_allowance (a z : ℕ) (pos : 1≤a) (upper : z≤2) :
    z≤a+1 := by omega

theorem forced_cost (p r marked cost : ℕ) (n : marked≤p+r)
    (pay : 3*(p+r-marked)+marked≤cost) : 3*(p+r)≤cost+2*marked := by omega

theorem no_improvement (p r a d z cost : ℕ)
    (small : a+2≤p) (mono : a≤d)
    (few : z≤a+1) (pay : 3*(p+r)≤cost+2*z) :
    3*r+2*p-d≤cost := by omega

theorem precise_gap (p r d : ℕ) :
    (2*(p+r)<3*r+2*p-d ↔ d<r) := by omega

theorem ramsey_choice (p a : ℕ) (large : 4≤p)
    (bound : 2*a≤p+1) : a+2≤p := by omega

theorem order_threshold (a d r : ℕ) (old : a≤d) (new : d≤a+1)
    (choice : r=a+2) : 1≤r-d ∧ r-d≤2 := by omega

theorem core_order (r : ℕ) (large : 3≤r) :
    (∃ k, r=1+2*k) ∨ (∃ k, r=4+2*k) := by
  by_cases odd : r%2=1
  · exact .inl ⟨r/2,by omega⟩
  · exact .inr ⟨r/2-2,by omega⟩

theorem swap_cost (p r : ℕ) (big : 1≤p) :
    1+1+(p-1)+r=p+r+1 ∧ p+r+1≤2*(p+r) := by omega

section FiniteSets
variable {V : Type*} [DecidableEq V]

theorem deletion_independence (S : Finset V) (x y : V) (old : V → V → Prop)
    (free : ∀ u ∈ S, ∀ v ∈ S, old u v → (u=x ∧ v=y) ∨ (u=y ∧ v=x)) :
    S.card≤(S.erase x).card+1 ∧ ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, ¬ old u v := by
  constructor
  · by_cases e : x ∈ S
    · rw [card_erase_of_mem e]; omega
    · simp [erase_eq_of_notMem e]
  intro u hu v hv h
  obtain ⟨ux,us⟩ := mem_erase.mp hu
  obtain ⟨vx,vs⟩ := mem_erase.mp hv
  exact (free u us v vs h).elim (fun a => ux a.1) (fun a => vx a.2)

theorem complementary_choice (W C : Finset V) (E : V → V → Prop)
    :
    (∀ u ∈ W, ∀ v ∈ W, E u v → u ∈ C ∨ v ∈ C) ↔
    (∀ u ∈ W \ C, ∀ v ∈ W \ C, ¬ E u v) := by
  constructor
  · intro cov u hu v hv e
    obtain ⟨uw,uc⟩ := mem_sdiff.mp hu
    obtain ⟨vw,vc⟩ := mem_sdiff.mp hv
    exact (cov u uw v vw e).elim uc vc
  intro ind u uw v vw e
  by_cases a : u ∈ C
  · exact .inl a
  by_cases b : v ∈ C
  · exact .inr b
  exact False.elim (ind u (mem_sdiff.mpr ⟨uw,a⟩) v (mem_sdiff.mpr ⟨vw,b⟩) e)

theorem one_uncovered (S W : Finset V) (x y : V)
    (few : (W \ S).card ≤ 1) (xw : x ∈ W) (yw : y ∈ W) (ne : x≠y) :
    x ∈ S ∨ y ∈ S := by
  by_contra! m
  exact ne (card_le_one.mp few _ (mem_sdiff.mpr ⟨xw,m.1⟩) _ (mem_sdiff.mpr ⟨yw,m.2⟩))

end FiniteSets

#print axioms old_capacity
#print axioms equality_shapes
#print axioms split_saturation
#print axioms few_untouched
#print axioms degree_allowance
#print axioms cross_allowance
#print axioms forced_cost
#print axioms no_improvement
#print axioms precise_gap
#print axioms ramsey_choice
#print axioms order_threshold
#print axioms core_order
#print axioms swap_cost
#print axioms deletion_independence
#print axioms complementary_choice
#print axioms one_uncovered

end AllExceptions
