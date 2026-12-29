import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-! Sorting distinct rows cannot increase one-sided distance to a monotone target.
The proof compares the number of boundary crossings, one threshold at a time. -/

namespace Tri286.SortCost
open Finset
variable {N : ℕ}

lemma layers (p q : Fin N → ℕ) (t : ℕ) :
    (∑ i, (min (q i) (t+1) - min (p i) (t+1))) =
    (∑ i, (min (q i) t - min (p i) t)) +
      (univ.filter (fun i => p i ≤ t ∧ t < q i)).card := by
  have hc : (univ.filter (fun i => p i ≤ t ∧ t < q i)).card =
      ∑ i, if p i ≤ t ∧ t < q i then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hc]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

lemma boundary (p w q : Fin N → ℕ) (pw : univ.image w = univ.image p)
    (ip : Function.Injective p) (iw : StrictMono w) (mq : Monotone q) (t : ℕ) :
    (univ.filter (fun i => w i ≤ t ∧ t < q i)).card ≤
      (univ.filter (fun i => p i ≤ t ∧ t < q i)).card := by
  let lo (f : Fin N → ℕ) := univ.filter (fun i => f i ≤ t)
  have image (f : Fin N → ℕ) : (lo f).image f = (univ.image f).filter (· ≤ t) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp hi).2⟩
    intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
  have card : (lo w).card=(lo p).card := by
    rw [← card_image_of_injective _ iw.injective,← card_image_of_injective _ ip,image,image,pw]
  have cut (f : Fin N → ℕ) :
      univ.filter (fun i => f i ≤ t ∧ t < q i) = lo f \ lo q := by ext; simp [lo]
  rw [cut,cut]
  by_cases h : lo w ⊆ lo q
  · simp [sdiff_eq_empty_iff_subset.mpr h]
  have sub : lo q ⊆ lo w := by
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    intro j hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    have hji : j ≤ i := le_of_not_gt fun hlt =>
      hn (mem_filter.mpr ⟨mem_univ _,(mq hlt.le).trans b⟩)
    exact mem_filter.mpr ⟨mem_univ _,(iw.monotone hji).trans a⟩
  rw [card_sdiff_of_subset sub,card]
  exact le_card_sdiff _ _

lemma sort_cost (p w q : Fin N → ℕ) (pw : univ.image w = univ.image p)
    (ip : Function.Injective p) (iw : StrictMono w) (mq : Monotone q) :
    (∑ i, (q i-w i)) ≤ ∑ i, (q i-p i) := by
  have step (t : ℕ) :
      (∑ i, (min (q i) t-min (w i) t)) ≤ ∑ i, (min (q i) t-min (p i) t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [layers,layers]
      exact Nat.add_le_add ih (boundary p w q pw ip iw mq t)
  let T := univ.sup q + univ.sup w + univ.sup p
  have a (i : Fin N) : min (q i) T=q i := min_eq_left (by
    have := le_sup (f:=q) (mem_univ i); dsimp [T]; omega)
  have b (i : Fin N) : min (w i) T=w i := min_eq_left (by
    have := le_sup (f:=w) (mem_univ i); dsimp [T]; omega)
  have c (i : Fin N) : min (p i) T=p i := min_eq_left (by
    have := le_sup (f:=p) (mem_univ i); dsimp [T]; omega)
  simpa only [a,b,c] using step T

lemma ordered (p : Fin N → ℕ) (hp : Function.Injective p) :
    ∃ w : Fin N → ℕ, StrictMono w ∧ univ.image w=univ.image p ∧ (∑ i, w i)=∑ i, p i := by
  let s := univ.image p
  have hc : s.card=N := by simp [s,card_image_of_injective _ hp]
  let w := s.orderEmbOfFin hc
  have e : univ.image w=univ.image p := image_orderEmbOfFin_univ s hc
  refine ⟨w,w.strictMono,e,?_⟩
  rw [← sum_image (f:=fun i : ℕ => i) (s:=univ) w.injective.injOn,
    ← sum_image (f:=fun i : ℕ => i) (s:=univ) hp.injOn,e]

lemma gaps (p : Fin N → ℕ) (hp : StrictMono p) (i j : Fin N) (h : i ≤ j) :
    p i+j.val ≤ p j+i.val := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp h)
  clear h
  induction d generalizing j with
  | zero =>
    have e : i=j := Fin.ext (by omega)
    subst j
    omega
  | succ d ih =>
    let k : Fin N := ⟨i.val+d,by omega⟩
    have e := ih k rfl
    have lt := hp (show k<j from Fin.lt_def.mpr (by dsimp [k];omega))
    have he : k.val=i.val+d := rfl
    omega

lemma offset (p : Fin N → ℕ) (hp : StrictMono p) (pos : ∀ i, 0<p i) (i : Fin N) :
    i.val+1 ≤ p i := by
  let z : Fin N := ⟨0,by have := i.isLt; omega⟩
  have hz : z.val=0 := rfl
  have := gaps p hp z i (Fin.le_def.mpr (by omega))
  have := pos z
  omega

end Tri286.SortCost
