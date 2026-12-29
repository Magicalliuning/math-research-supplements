import Donors
/-!
Re-pair a two-item row and a three-item row, then trade the spare
item with a short-savings row. Liuning Peng with OpenAI Codex,
following @Alex-Bouchet's parent note 3262445.
-/
open Finset
namespace Savings
variable {c s p q g x y : ℕ} {B D E : Bag} {P : Pool}

lemma fit_pair (pa : 1 ≤ p) (pb : 1 ≤ q) (room : p+q+2+y ≤ c)
    (sufficient : s ≤ p+q) (pos : Pos D) (small : weight D ≤ y) :
    Legal c (({p,q} : Bag)+D) ∧ loss s (({p,q} : Bag)+D) = 0 := by
  have w : weight ({p,q} : Bag) = p+q+2 := by simp [weight]
  refine ⟨⟨pos_add.mpr ⟨?_,pos⟩,by rw [weight_add,w];omega⟩,?_⟩
  · simp [Pos]; omega
  · simp [loss]; omega

lemma two_trade (sc : 2*s ≤ c) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (hd : ({p,q} : Bag) ∈ P) (he : ({g,x,y} : Bag) ∈ P)
    (ne : B ≠ ({g,x,y} : Bag))
    (pp : 1 ≤ p) (pq : p ≤ q) (qs : q < s) (sp : s < 2*p) (sq : 3*s < 4*q+2)
    (py : 1 ≤ y) (yx : y ≤ x) (gs : g < s) (lg : s ≤ 2*g+1)
    (gx : g+x < s) (xy : x+y < s) (sx : 3*s < 8*x+4) : False := by
  have pg : 1 ≤ g := by omega
  have qx : s ≤ q+x := by omega
  have gp : s ≤ g+p := by omega
  have ysmall : y+1 ≤ c := by omega
  obtain ⟨Q,R,eq,wq,good,im⟩ := shorten (h.ok _ hb) bad sc py ysmall
  have pQ : Pos Q := (pos_add.mp (eq ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have out := fit_pair pg pp (by omega : g+p+2+y ≤ c) gp pQ wq
  have inn := fit_pair (show 1 ≤ q by omega) (show 1 ≤ x by omega)
    (by omega : q+x+2+y ≤ c) qx (D:=0) (by simp [Pos]) (by simp [weight])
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

end Savings
