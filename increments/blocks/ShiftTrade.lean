import ShiftSwap
import ConditionalRepair
import SplitRange
import Trade
import CombineLayers

/-!
Length repair at c=2s−b for a long row containing two or more units.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet #3265117.
-/
namespace Savings.Shift
open Finset PositiveBlocks
variable {c s b K p q g x y : ℕ} {D B : Bag} {P : Pool}

lemma share {Q Z : Bag} (pb : 1 ≤ b) (hs : 20*b ≤ s) (yx : y ≤ x)
    (xy : x+y < s) (sx : 3*s < 8*x+b+4)
    (lg : cut s b ≤ g) (gx : g+x < s)
    (tail : Z = 0 ∨ (cut s b ≤ x ∧ Z.sum ≤ 2*b ∧ y ≤ 2*b))
    (pz : Pos Z) (wq : weight Q ≤ y) (small : ∀ i ∈ Q, i+1 ≤ 3) :
    ∃ U V : Bag, Q=U+V ∧ weight U ≤ x-b ∧ weight (Z+V) ≤ s-x-1-b := by
  unfold cut at *
  rcases tail with z|⟨_,sz,sy⟩
  · obtain ⟨U,V,e,a,d⟩ := split_return (b:=b) (x:=min x (s-x-1)) Q small (by omega) (by omega)
    rw [z]
    exact ⟨U,V,e,by omega,by rw [zero_add];omega⟩
  · exact ⟨Q,0,by simp,by omega,by rw [add_zero];have := pz.le; unfold weight;omega⟩

lemma two_trade {Z : Bag} (pb : 1 ≤ b) (hs : 20*b ≤ s) (sc : c+b = 2*s) (ones : 2 ≤ c-weight B)
    (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (hd : ({p,q} : Bag) ∈ P) (he : g ::ₘ x ::ₘ y ::ₘ Z ∈ P)
    (ne : B ≠ g ::ₘ x ::ₘ y ::ₘ Z)
    (pp : 1 ≤ p) (pq : p ≤ q) (qs : q < s) (sp : s ≤ p+cut s b)
    (sq : 3*s ≤ 4*q+b+2) (_ps : 2*p+2+b ≤ 2*s)
    (py : 1 ≤ y) (yx : y ≤ x) (lg : cut s b ≤ g)
    (gx : g+x < s) (xy : x+y < s) (sx : 3*s < 8*x+b+4)
    (tail : Z = 0 ∨ (cut s b ≤ x ∧ Z.sum ≤ 2*b ∧ y ≤ 2*b)) : False := by
  have ch : 2*cut s b+2*b ≤ s ∧ s ≤ 2*cut s b+2*b+1 := by unfold cut;omega
  have pg : 1 ≤ g := by omega
  have qx : s ≤ q+x := by omega
  have gp : s ≤ g+p := by omega
  have pp2 : 2*y < s := by omega
  obtain ⟨Q,R,eq,wq,good,im,small⟩ := choose_low pb hs sc (h.ok _ hb) bad ones py pp2
  have pQ : Pos Q := (pos_add.mp (eq ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have pz : Pos Z := (pos_cons.mp (pos_cons.mp (pos_cons.mp (h.ok _ he).pos).2).2).2
  obtain ⟨Q₁,Q₂,split,cap1,cap2⟩ := share pb hs yx xy sx lg gx tail pz wq small
  rw [split,pos_add] at pQ
  have out := fit_pair pg pp (by omega : g+p+2+(x-b) ≤ c) gp pQ.1 cap1
  have inn := fit_pair (show 1 ≤ q by omega) (show 1 ≤ x by omega)
    (by omega : q+x+2+(s-x-1-b) ≤ c) qx (pos_add.mpr ⟨pz,pQ.2⟩) cap2
  let H : Bag := {p,q}
  let T : Bag := g ::ₘ x ::ₘ y ::ₘ Z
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
  let U : Bag := ({g,p} : Bag)+Q₁
  let V : Bag := ({q,x} : Bag)+(Z+Q₂)
  let J : Bag := y ::ₘ R
  have same : J+(U+(V+W.sum)) = B+(H+(T+W.sum)) := by
    have hpair (a b : ℕ) : ({a,b} : Bag) = {a}+{b} := by rw [Multiset.singleton_add]; rfl
    have htri : T = ({g} : Bag)+({x}+({y}+Z)) := by rw [Multiset.singleton_add,Multiset.singleton_add,Multiset.singleton_add]
    rw [eq,split,htri]
    unfold J U V H
    rw [← Multiset.singleton_add,hpair,hpair,hpair]
    ac_rfl
  have best := h.best (J ::ₘ U ::ₘ V ::ₘ W)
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
  change loss s J < _ at im
  omega

lemma price_all (pb : 1 ≤ b) (hs : 20*b ≤ s) (cs : c+b=2*s) (kc : K < c) {y : ℕ → ℕ} (hy : Down K y) (u : Bool) :
    charge raw (band K y) ≤ charge (fee s b u) (band K y) := by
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
    exact Nat.add_le_add (full pb hs cs u l lc) (ih fun i hi => h i (by simp [hi]))

lemma excess (cs : c+b=2*s) (pb : 1 ≤ b) (hs : 20*b ≤ s) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (u : Bool) (avg : (6*s-2*b)*P.card ≤ charge (fee s b u) P.sum) :
    ∃ A ∈ P, (6*s-2*b) < charge (fee s b u) A := by
  by_contra! no
  have strict := bad_cost hs pb u (h.ok B hb).pos bad (by have := (h.ok B hb).cap;omega)
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hb
  have all (S : Pool) (le : ∀ A ∈ S, charge (fee s b u) A ≤ (6*s-2*b)) :
      charge (fee s b u) S.sum ≤ (6*s-2*b)*S.card := by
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


theorem no_regular (pb : 1 ≤ b) (hs : 20*b ≤ s) (cs : c+b=2*s) (h : Best c s P)
    (avg : ∀ u, (6*s-2*b)*P.card ≤ charge (fee s b u) P.sum)
    (hb : B ∈ P) (bad : B.sum < s) (ones : 2 ≤ c-weight B) : False := by
  have tight (A) (ha : A ∈ P) : Tight s A := by
    have n : c-(c-s) = s := by omega
    have claim := tight_of_ready (c:=c) (n:=c-s) (B:=B) (P:=P)
      (by rwa [n]) hb (by rwa [n]) (by omega) (.inl ⟨by omega,ones⟩) A ha
    rw [n] at claim
    exact claim
  obtain ⟨D,hd,bigD⟩ := excess cs pb hs h hb bad false (avg false)
  obtain ⟨E,he,bigE⟩ := excess cs pb hs h hb bad true (avg true)
  have ne : B ≠ E := by
    intro eq
    rw [← eq] at bigE
    exact (not_lt_of_ge bigE.le) (bad_cost hs pb true (h.ok B hb).pos bad (by have := (h.ok B hb).cap;omega))
  have le (A) (ha : A ∈ P) : weight A+b ≤ 2*s := by have := (h.ok A ha).cap; omega
  obtain ⟨p,q,ed,sp,pq,qs,sq,ps⟩ := pair pb hs (h.ok _ hd).pos (tight D hd) (le _ hd) bigD
  obtain ⟨g,x,y,Z,ee,py,yx,lg,gx,xy,sx,tail⟩ := second pb hs (h.ok _ he).pos (tight E he) (le _ he) bigE
  rw [ed] at hd
  rw [ee] at he ne
  exact two_trade pb hs cs ones h hb bad hd he ne (by unfold cut at sp;omega) pq qs sp sq ps py yx lg gx xy sx tail

end Savings.Shift
