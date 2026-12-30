import ScreenCross

/-! A plane with points of the body strictly on both sides has at
least as many transverse crossings as every generic comparison plane. -/
open V13.Partition Set
open scoped Classical
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}
  {f g : Form} {ne : i ≠ j}

def sections (v : ι → E) (r : ι) {i j : ι} (ne : i ≠ j) (f : Form) :=
  Finset.univ.filter (fun t : Star v r i j => sector ne t f)

@[simp] theorem memSections (t : Star v r i j) : t ∈ sections v r ne f ↔ sector ne t f := by
  simp [sections]

theorem oneCross (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f) (cg : clean v r ne g)
    (op : twoSides v i f) (h : (sections v r ne g).Nonempty) :
    (sections v r ne f).Nonempty := by
  obtain ⟨s,hit⟩ := h
  obtain ⟨c,_,p⟩ := ((memSections s).mp hit).slot o pair.symm
  obtain ⟨x,xh,t,pos,gx,fx⟩ := p.inHull body
  have nz : f (x-v i) ≠ 0 := by rw [fx];exact mul_ne_zero pos.ne' (p.nonzero o pair.symm)
  obtain ⟨m,neg,gm⟩ := otherSide body o pair cg s op nz
  obtain ⟨u,good,_⟩ := mixCross body o pair cf s xh
    (show v m ∈ hull v from subset_convexHull ℝ _ (mem_range_self _)) neg gx gm
  exact ⟨u,(memSections u).mpr good⟩

theorem doubleTransfer (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f)
    (s : Star v r i j) {x y : E} (hx : x ∈ hull v) (hy : y ∈ hull v)
    (gx : g (x-v i)=0) (gy : g (y-v i)=0) (opp : f (x-v i)*f (y-v i)<0)
    (k : ι) (nz : g (dir v i k) ≠ 0) :
    ∃ t : Star v r i j, t ∈ sections v r ne f ∧ slot ne t f g (g (dir v i k)) := by
  have hk : v k ∈ hull v := subset_convexHull ℝ _ (mem_range_self _)
  simp only [memSections]
  by_cases e : f (v k-v i)=0
  · exact crossFrom body o pair cf s hk e nz
  have pick : f (x-v i)*f (v k-v i)<0 ∨ f (y-v i)*f (v k-v i)<0 := by
    rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩ <;> rcases lt_or_gt_of_ne e with p|p
    · exact .inl (mul_neg_of_pos_of_neg a p)
    · exact .inr (mul_neg_of_neg_of_pos b p)
    · exact .inr (mul_neg_of_pos_of_neg b p)
    exact .inl (mul_neg_of_neg_of_pos a p)
  rcases pick with w|w
  · exact mixCross body o pair cf s hx hk w gx nz
  exact mixCross body o pair cf s hy hk w gy nz

theorem twoCross (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f) (cg : clean v r ne g)
    {s t : Star v r i j} (hs : sector ne s g) (ht : sector ne t g) (distinct : s ≠ t) :
    2 ≤ (sections v r ne f).card := by
  obtain ⟨c,hc,sc⟩ := hs.slot o pair.symm
  obtain ⟨d,hd,td⟩ := ht.slot o pair.symm
  have n : c ≠ d := fun e => distinct ((e ▸ sc : slot ne s g f d).unique o pair.symm td)
  have neg : c*d<0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> first | exact (n rfl).elim | norm_num
  obtain ⟨x,hx,α,pa,gx,fx⟩ := sc.inHull body
  obtain ⟨y,hy,β,pb,gy,fy⟩ := td.inHull body
  have opp : f (x-v i)*f (y-v i)<0 := by
    rw [fx,fy,mul_mul_mul_comm];exact mul_neg_of_pos_of_neg (mul_pos pa pb) neg
  obtain ⟨q,memq,a'⟩ := doubleTransfer body o pair cf s hx hy gx gy opp (a ne s) (cg s).1
  obtain ⟨u,memu,b'⟩ := doubleTransfer body o pair cf s hx hy gx gy opp (b ne s) (cg s).2
  have diff : q ≠ u := by
    intro eq
    subst u
    exact (a'.sign b' (cf q).1).not_gt hs
  have sub : ({q,u} : Finset _) ⊆ sections v r ne f :=
    Finset.insert_subset memq (Finset.singleton_subset_iff.mpr memu)
  simpa [diff] using Finset.card_le_card sub

theorem countLe (body : Body (hull v)) (o : v r=0)
    (pair : QuotientPair (dir v i j) f g) (cf : clean v r ne f) (cg : clean v r ne g)
    (op : twoSides v i f) :
    ∑ t : Star v r i j, cuts (fa ne t g) (fb ne t g) ≤
      ∑ t : Star v r i j, cuts (fa ne t f) (fb ne t f) := by
  have card : (sections v r ne g).card ≤ (sections v r ne f).card := by
    rcases (sections v r ne g).eq_empty_or_nonempty with e|h
    · rw [e,Finset.card_empty];exact Nat.zero_le _
    by_cases u : (sections v r ne g).card ≤ 1
    · exact u.trans (Finset.card_pos.mpr (oneCross body o pair cf cg op h))
    rw [Finset.card_le_one] at u
    push Not at u
    obtain ⟨s,hs,t,ht,diff⟩ := u
    exact (maxTwo (ne:=ne) o pair.symm).trans (twoCross body o pair cf cg
      ((memSections _).mp hs) ((memSections _).mp ht) diff)
  unfold cuts
  rw [Finset.sum_boole,Finset.sum_boole]
  exact_mod_cast card

end V13.Screen
#print axioms V13.Screen.oneCross
#print axioms V13.Screen.twoCross
#print axioms V13.Screen.countLe
