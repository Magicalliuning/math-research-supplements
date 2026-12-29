import Trade
import CombineLayers
/-!
Both prices dominate the raw charge on every monotone inventory.
Consequently a minimum-loss grouping has zero loss.
Liuning Peng with OpenAI Codex after @Alex-Bouchet notes 3261370 and 3262445.
-/
namespace Savings
open Finset PositiveBlocks
variable {c s K : ℕ} {D B : Bag} {P : Pool}

lemma price_all (ps : 1 ≤ s) (kc : K < c) {y : ℕ → ℕ} (hy : Down K y) (u : Bool) :
    charge raw (band K y) ≤ charge (price c s u) (band K y) := by
  have one (f : ℕ → ℕ) (j : ℕ) : charge f (row j) = ∑ i ∈ range j, f (i+1) := by
    rw [row,map_sum]
    apply sum_congr rfl
    intro i _
    change (({i+1} : Bag).map f).sum = _
    simp
  obtain ⟨ls,e,sort,h⟩ := layers K y hy
  rw [← e]
  clear e sort
  induction ls with
  | nil => simp [rows]
  | cons l ls ih =>
    have lc := (h l (by simp)).2.trans_lt kc
    rw [rows,map_add,map_add,one,one]
    exact Nat.add_le_add (price_range ps u l lc) (ih fun i hi => h i (by simp [hi]))

lemma excess (sc : 2*s ≤ c) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (u : Bool) (avg : 2*(c+s)*P.card ≤ charge (price c s u) P.sum) :
    ∃ A ∈ P, 2*(c+s) < charge (price c s u) A := by
  by_contra! no
  have strict := strict_bad (h.ok B hb).pos bad sc u
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hb
  have all (S : Pool) (le : ∀ A ∈ S, charge (price c s u) A ≤ 2*(c+s)) :
      charge (price c s u) S.sum ≤ 2*(c+s)*S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons X T ih =>
      have := le X (by simp)
      have := ih (fun A ha => le A (by simp [ha]))
      rw [Multiset.sum_cons,Multiset.card_cons,map_add,Nat.mul_succ]
      omega
  have rest := all R fun A ha => no A (by rw [e]; simp [ha])
  rw [e,Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ] at avg
  omega

theorem no_loss (sc : 2*s ≤ c) (h : Best c s P)
    (avg : ∀ u, 2*(c+s)*P.card ≤ charge (price c s u) P.sum) :
    ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  have tight (A) (ha : A ∈ P) : Tight s A :=
    fun _ _ e => no_single h hb bad sc (e ▸ ha)
  obtain ⟨D,hd,bigD⟩ := excess sc h hb bad false (avg false)
  obtain ⟨E,he,bigE⟩ := excess sc h hb bad true (avg true)
  have ne : B ≠ E := by
    intro eq
    rw [← eq] at bigE
    exact (not_lt_of_ge bigE.le) (strict_bad (h.ok B hb).pos bad sc true)
  obtain ⟨p,q,ed,pp,pq,qs,sp,sq⟩ := first_pair sc (h.ok _ hd).pos (tight D hd) bigD
  obtain ⟨g,x,y,ee,py,yx,gs,lg,gx,xy,sx⟩ := second_triple sc (h.ok _ he).pos (tight E he) bigE
  rw [ed] at hd
  rw [ee] at he ne
  exact two_trade sc h hb bad hd he ne pp pq qs sp sq py yx gs lg gx xy sx

end Savings
