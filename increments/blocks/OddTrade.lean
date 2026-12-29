import OddTriple
import SplitRange
import Trade
import CombineLayers

/-!
Length repair at c=2s−1 for a long row containing two or more units.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet #3264765.
-/
namespace Savings.Odd
open Finset PositiveBlocks
variable {c s K p q g x y : ℕ} {D B : Bag} {P : Pool}

lemma two_trade (hs : 128 ≤ s) (sc : c+1 = 2*s) (ones : 2 ≤ c-weight B) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (hd : ({p,q} : Bag) ∈ P) (he : ({g,x,y} : Bag) ∈ P)
    (ne : B ≠ ({g,x,y} : Bag))
    (pp : 1 ≤ p) (pq : p ≤ q) (qs : q < s) (sp : s/2 < p) (sq : 3*s ≤ 4*q+2) (ps : p+1 < s)
    (py : 1 ≤ y) (yx : y ≤ x) (_gs : g < s) (lg : s/2 ≤ g)
    (gx : g+x < s) (xy : x+y < s) (sx : 3*s < 8*x+22) : False := by
  have pg : 1 ≤ g := by omega
  have qx : s ≤ q+x := by omega
  have gp : s ≤ g+p := by omega
  have pp2 : 2*y < s := by omega
  obtain ⟨Q,R,eq,wq,good,im⟩ := shorten_above (p:=y) (h.ok _ hb) bad (by omega) (by omega) py (by omega)
  have pQ : Pos Q := (pos_add.mp (eq ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have out := fit_pair pg pp (by omega : g+p+2+y ≤ c) gp pQ wq
  have inn := fit_pair (show 1 ≤ q by omega) (show 1 ≤ x by omega)
    (by omega : q+x+2+0 ≤ c) qx (D:=0) (by simp [Pos]) (by simp [weight])
  rw [add_zero] at inn
  let H : Bag := {p,q}
  let T : Bag := {g,x,y}
  have bh : B ≠ H := by
    intro b
    have big : H.sum = p+q := by simp [H]
    rw [b,big] at bad
    omega
  have bt : B ≠ T := ne
  have ht : H ≠ T := by intro e; have := congrArg Multiset.card e; simp [H,T] at this
  obtain ⟨F,hf⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨G,hg⟩ := Multiset.exists_cons_of_mem (show H ∈ F by
    rw [hf,Multiset.mem_cons] at hd; exact hd.resolve_left bh.symm)
  obtain ⟨W,hw⟩ := Multiset.exists_cons_of_mem (show T ∈ G by
    rw [hf,hg,Multiset.mem_cons,Multiset.mem_cons] at he
    exact (he.resolve_left bt.symm).resolve_left ht.symm)
  have pool : P = B ::ₘ H ::ₘ T ::ₘ W := by rw [hf,hg,hw]
  let U : Bag := ({g,p} : Bag)+Q
  let V : Bag := {q,x}
  let Z : Bag := y ::ₘ R
  have same : Z+(U+(V+W.sum)) = B+(H+(T+W.sum)) := by
    have hpair (a b : ℕ) : ({a,b} : Bag) = {a}+{b} := by rw [Multiset.singleton_add]; rfl
    have htri : T = ({g} : Bag)+({x}+{y}) := by rw [Multiset.singleton_add,Multiset.singleton_add];rfl
    rw [eq,htri]
    unfold Z U V H
    rw [← Multiset.singleton_add,hpair,hpair,hpair]
    ac_rfl
  have best := h.best (Z ::ₘ U ::ₘ V ::ₘ W)
    (by simp [pool]) (by simp only [pool,Multiset.sum_cons]; exact same)
    (by
      intro A ha
      simp only [Multiset.mem_cons] at ha
      rcases ha with rfl|rfl|rfl|ha
      · exact good
      · exact out.1
      · exact inn.1
      · exact h.ok _ (by rw [pool];simp [ha]))
  have cz : loss s U = 0 := out.2
  have cv : loss s V = 0 := inn.2
  rw [pool] at best
  have cst (A : Bag) (L : Pool) : cost s (A ::ₘ L) = loss s A + cost s L := by
    simp only [cost,Multiset.map_cons,Multiset.sum_cons]
  simp only [cst,cz,cv] at best
  change loss s Z < _ at im
  omega

lemma price_all (ps : 128 ≤ s) (cs : c+1=2*s) (kc : K < c) {y : ℕ → ℕ} (hy : Down K y) (u : Bool) :
    charge raw (band K y) ≤ charge (fee s u) (band K y) := by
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
    exact Nat.add_le_add (full_prefix ps cs u l lc) (ih fun i hi => h i (by simp [hi]))

lemma excess (hs : 128 ≤ s) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (u : Bool) (avg : (6*s-2)*P.card ≤ charge (fee s u) P.sum) :
    ∃ A ∈ P, (6*s-2) < charge (fee s u) A := by
  by_contra! no
  have strict := controlled hs u (h.ok B hb).pos bad
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hb
  have all (S : Pool) (le : ∀ A ∈ S, charge (fee s u) A ≤ (6*s-2)) :
      charge (fee s u) S.sum ≤ (6*s-2)*S.card := by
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


theorem no_regular (hs : 128 ≤ s) (cs : c+1=2*s) (h : Best c s P)
    (avg : ∀ u, (6*s-2)*P.card ≤ charge (fee s u) P.sum)
    (hb : B ∈ P) (bad : B.sum < s) (ones : 2 ≤ c-weight B) : False := by
  have tight (A) (ha : A ∈ P) : Tight s A :=
    tight_above h hb bad (by omega) (by omega) A ha
  obtain ⟨D,hd,bigD⟩ := excess hs h hb bad false (avg false)
  obtain ⟨E,he,bigE⟩ := excess hs h hb bad true (avg true)
  have ne : B ≠ E := by
    intro eq
    rw [← eq] at bigE
    exact (not_lt_of_ge bigE.le) (controlled hs true (h.ok B hb).pos bad)
  have le (A) (ha : A ∈ P) : weight A < 2*s := by have := (h.ok A ha).cap; omega
  obtain ⟨p,q,ed,sp,pq,qs,sq,ps⟩ := first hs (h.ok _ hd).pos (tight D hd) (le _ hd) bigD
  obtain ⟨g,x,y,ee,py,yx,gs,lg,gx,xy,sx⟩ := second hs (h.ok _ he).pos (tight E he) (le _ he) bigE
  rw [ed] at hd
  rw [ee] at he ne
  exact two_trade hs cs ones h hb bad hd he ne (by omega) pq qs sp sq ps py yx gs lg gx xy sx

end Savings.Odd
