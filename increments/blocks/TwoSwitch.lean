import Gap
/-!
Two missing labels. Unit barriers and two-unit exchanges.
Liuning Peng with OpenAI Codex.
-/
open Finset
namespace Hole.Two

structure Domain (s : Bag) (N r t : ℕ) : Prop where
  nodup : s.Nodup
  pos : 0 < r
  sep : r+1 < t
  top : t ≤ N
  mem : ∀ v, v ∈ s ↔ 1 ≤ v ∧ v ≤ N ∧ v ≠ r ∧ v ≠ t

structure State {m : ℕ} (s : Bag) (l : ℕ) (B : Fin m → Bag) : Prop extends Optimal s B where
  cut : Cut B l

variable {m N r t l a : ℕ} {s X Y : Bag} {B C : Fin m → Bag} {i j : Fin m}

lemma State.barrier (h : State s l B) (d : Domain s N r t)
    (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum)
    {x y : ℕ} (hx : x=0 ∨ x ∈ B i) (hy : y ∈ B j) (lt : x < y) :
    (x < r ∧ r < y) ∨ (x < t ∧ t < y) := by
  induction y generalizing j with
  | zero => omega
  | succ y ih =>
    have b := (d.mem _).mp (h.mem hy)
    by_cases xy : x = y
    · subst y
      have := h.bound hx hy (Nat.lt_succ_self _)
      omega
    by_cases hole : y = r ∨ y = t
    · omega
    obtain ⟨k,hk⟩ := h.locate ((d.mem _).mpr (show 1 ≤ y ∧ y ≤ N ∧ y ≠ r ∧ y ≠ t by omega))
    have above := (h.cut k).resolve_left (by
      have := h.bound (Or.inr hk) hy (Nat.lt_succ_self _)
      omega)
    have := ih above hk (by omega)
    omega

lemma State.high (h : State s l B) (d : Domain s N r t)
    (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum) {v} (hv : v ∈ B j) : r < v := by
  have := h.barrier d lo hi (x:=0) (.inl rfl) hv ((d.mem _).mp (h.mem hv)).1
  have := d.sep
  omega

structure Swap (B : Fin m → Bag) (l a : ℕ) (i j : Fin m) (X Y : Bag) : Prop where
  pos : 1 ≤ a
  lo : (B i).sum ≤ l
  hi : l+2 ≤ (B j).sum
  left : B i = token (a-1) + X
  right : B j = token (a+1) + Y

lemma build (d : Domain s N r t) (h : State s l B)
    (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum)
    (p : 0 < a) (b : a+1 ≤ N)
    (u : a-1 ≠ r ∧ a-1 ≠ t) (v : a+1 ≠ r ∧ a+1 ≠ t)
    {x y : ℕ} (hx : x=0 ∨ x ∈ B i) (hy : y ∈ B j)
    (left : x < a) (right : a < y)
    (only : (x < r → r < y → a=r) ∧ (x < t → t < y → a=t)) :
    ∃ i' j' X Y, Swap B l a i' j' X Y := by
  have low : ∃ k, (B k).sum ≤ l ∧ (a-1=0 ∨ a-1 ∈ B k) := by
    by_cases e : a-1=x
    · exact ⟨i,lo,e.symm ▸ hx⟩
    obtain ⟨k,hk⟩ := h.locate ((d.mem (a-1)).mpr ⟨by omega,by omega,u⟩)
    refine ⟨k,(h.cut k).resolve_right ?_,.inr hk⟩
    intro large
    have := h.barrier d lo large hx hk (by omega)
    omega
  have upper : ∃ k, l+2 ≤ (B k).sum ∧ a+1 ∈ B k := by
    by_cases e : a+1=y
    · exact ⟨j,hi,e.symm ▸ hy⟩
    obtain ⟨k,hk⟩ := h.locate ((d.mem (a+1)).mpr ⟨by omega,b,v⟩)
    refine ⟨k,(h.cut k).resolve_left ?_,hk⟩
    intro small
    have := h.barrier d small hi (.inr hk) hy (by omega)
    omega
  obtain ⟨k,kl,xk⟩ := low
  obtain ⟨p',ph,yp⟩ := upper
  obtain ⟨U,u⟩ := remove xk
  obtain ⟨V,v⟩ := remove (.inr yp)
  exact ⟨k,p',U,V,p,kl,ph,u,v⟩

lemma Swap.distinct (sw : Swap B l a i j X Y) : i ≠ j := by
  have := sw.lo
  have := sw.hi
  rintro rfl
  omega

lemma Swap.low_mem (sw : Swap B l a i j X Y) {v} (hv : v ∈ X) : v ∈ B i := by
  rw [sw.left]; exact Multiset.mem_add.mpr (.inr hv)

lemma Swap.high_mem (sw : Swap B l a i j X Y) {v} (hv : v ∈ Y) : v ∈ B j := by
  rw [sw.right]; exact Multiset.mem_add.mpr (.inr hv)

lemma Swap.balance (sw : Swap B l a i j X Y) (h : State s l B) :
    X.sum = Y.sum ∧ l = a-1+X.sum ∧ (B j).sum = l+2 := by
  have low : a-1=0 ∨ a-1 ∈ B i := by
    by_cases e : a-1=0
    · exact .inl e
    · right; rw [sw.left]; simp [token,e]
  have high : a+1 ∈ B j := by rw [sw.right]; simp [token]
  have bd := h.bound low high (by omega)
  have p := sw.pos
  have lo := sw.lo
  have hi := sw.hi
  simp only [sw.left,sw.right,Multiset.sum_add,token_sum] at bd lo hi ⊢
  omega

lemma Swap.turn (sw : Swap B l a i j X Y) (h : State s l B) :
    ∃ C, State s l C ∧ Swap C l a j i Y X ∧ ∀ k, k ≠ i → k ≠ j → C k = B k := by
  have bal := (sw.balance h).1
  have ch := (h.change (L:=token (a+1)+X) (R:=token (a-1)+Y) sw.distinct
    (by rw [sw.left,sw.right]; ac_rfl)).2
  obtain ⟨C,hc,ci,cj,rest⟩ := ch (by
    simp only [sw.left,sw.right,Multiset.sum_add,token_sum,bal]; rw [add_comm])
  have ei : (C i).sum = (B j).sum := by rw [ci,sw.right,Multiset.sum_add,Multiset.sum_add,bal]
  have ej : (C j).sum = (B i).sum := by rw [cj,sw.left,Multiset.sum_add,Multiset.sum_add,bal]
  refine ⟨C,⟨hc,?_⟩,⟨sw.pos,ej.trans_le sw.lo,sw.hi.trans_eq ei.symm,cj,ci⟩,rest⟩
  intro k
  by_cases ki : k=i
  · rw [ki,ei]; exact h.cut j
  by_cases kj : k=j
  · rw [kj,ej]; exact h.cut i
  rw [rest k ki kj]; exact h.cut k

lemma Swap.opposite (sw : Swap B l a i j X Y) (h : State s l B) (d : Domain s N r t)
    {u v : ℕ} (hu : u ∈ X) (hv : v ∈ Y) :
    (r < u ∧ u < t ∧ t < v) ∨ (r < v ∧ v < t ∧ t < u) := by
  obtain ⟨C,hc,sc,_⟩ := sw.turn h
  have ru := hc.high d sc.lo sc.hi (sc.high_mem hu)
  have rv := h.high d sw.lo sw.hi (sw.high_mem hv)
  rcases lt_trichotomy u v with lt|e|gt
  · have := h.barrier d sw.lo sw.hi (.inr (sw.low_mem hu)) (sw.high_mem hv) lt
    omega
  · subst v
    exact (sw.distinct (h.unique d.nodup (sw.low_mem hu) (sw.high_mem hv))).elim
  · have := hc.barrier d sc.lo sc.hi (.inr (sc.low_mem hv)) (sc.high_mem hu) gt
    omega
end Hole.Two
