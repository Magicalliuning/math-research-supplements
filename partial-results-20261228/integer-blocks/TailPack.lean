import Displacement
import Bundles

/-!
Packing the first K positive integers with prescribed original block count m.
The final two-interval reduction uses the idea in the public notes by @lania980
and @Alex-Bouchet (#3264577). Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

theorem Grouped.carry {n m c : ℕ} {X : Bag} (h : Grouped n m c X) :
    Carry n c X (pad m) := by
  obtain ⟨s,hc,hs,hh⟩ := h
  refine ⟨s,hs,?_,fun b hb => ⟨(hh b hb).1,(hh b hb).2.ge⟩⟩
  rw [pad_eq,← hc,← Multiset.map_const' s (0:ℕ)]
  exact Multiset.map_congr rfl fun b hb => by simp [(hh b hb).2]

theorem pairs {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Grouped 2 m (2*j+2*m-1) (stretch j (2*m)) := by
  have h := Carry.finish (j:=j) hm (Grouped.zeros 0 m).carry (fill 0 m)
  simpa [pad_zero] using h

theorem blankStep {s m t : ℕ} (h : s < m) (hw : s*(s+1)=2*(m*t)) :
    Both (stretch 0 m) (stretch 1 s + pad (m-s)) (stretch t m) := by
  by_cases h0 : s = 0
  · subst s
    have ht : t=0 := by
      have : m*t=0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    simpa [ht,nil] using fill 0 m
  have ht : 0 < t := by
    by_contra! he
    have hpos : 0 < s*(s+1) := Nat.mul_pos (by omega) (by omega)
    rw [show t=0 by omega,Nat.mul_zero] at hw
    omega
  have hl : 2*t ≤ s+1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    nlinarith
  exact displacement s t m ht hl (by rw [hw,mul_comm m t])

theorem attachSmall (s A : ℕ) :
    Carry 2 A (stretch (A+1) s + pad s) (stretch 1 s) := by
  let f := fun x : ℕ => ({A+x} : Bag)+{0}
  let t := stretch 1 s
  refine ⟨t.map f,?_,?_,?_⟩
  · unfold f
    rw [Multiset.sum_map_add]
    have he : (t.map (fun x => ({A+x} : Bag))).sum = t.map (A+·) := by
      simpa using Multiset.sum_map_singleton (t.map (A+·))
    rw [he, Multiset.map_const',Multiset.sum_replicate,Multiset.nsmul_singleton]
    unfold t
    rw [shift_stretch, pad_eq]
    simp [stretch,seq_size]
  · rw [Multiset.map_map]
    simp [Function.comp_def,f,t]
  · intro b hb
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hb
    simp [f]

theorem foldBack {m r b s : ℕ} (he : r=m+b) (hs : s+b+1=m) :
    Carry 2 (2*b+1) (stretch 1 r + pad (2*m-r)) (stretch 1 s + pad (m-s)) := by
  have low := (pairs (by omega : 0 < b+1) 0).carry
  rw [show 2*0+2*(b+1)-1=2*b+1 by omega,show 2*(b+1)=1+(2*b+1) by omega,
      ← cat 0 1, show stretch 0 1=pad 1 from rfl] at low
  have hi := attachSmall s (2*b+1)
  have h := hi.merge low
  rw [show m-s=b+1 by omega]
  have hX : stretch (2*b+1+1) s + pad s + (pad 1 + stretch (0+1) (2*b+1)) =
      stretch 1 r + pad (2*m-r) := by
    rw [← join 1 (2*b+1+1) (2*b+1) s r (by omega) (by omega),
        show 2*m-r=s+1 by omega, ← pad_add s 1,show (0:ℕ)+1=1 by omega]
    ac_rfl
  rw [hX] at h
  exact h

theorem Grouped.longer {n q m K c : ℕ}
    (hn : q ≤ n) (hk : K ≤ q*m)
    (h : Grouped q m c (stretch 1 K + pad (q*m-K))) :
    Grouped n m c (stretch 1 K + pad (n*m-K)) := by
  have h' := h.add (Grouped.zeros (n-q) m)
  rw [add_assoc,pad_add,Nat.sub_mul,Nat.add_sub_of_le hn,Nat.add_zero] at h'
  have := Nat.mul_le_mul_right m hn
  rwa [show q*m-K+(n*m-q*m)=n*m-K by omega] at h'

theorem midCase {m r c n : ℕ} (hm : 0 < m) (hr : r < 2*m)
    (hmass : 2*m+r+1 ≤ n*m)
    (hweight : (2*m+r)*(2*m+r+1)=2*(m*c)) :
    Grouped n m c (stretch 1 (2*m+r) + pad (n*m-(2*m+r))) := by
  obtain ⟨t,ht,hc⟩ := splitWeight hm rfl hweight
  by_cases h : r<m
  · have h3 : 3 ≤ n := by
      by_contra! hlt
      have := Nat.mul_le_mul_right m (show n ≤ 2 by omega)
      omega
    have hpack := Carry.finish (j:=r+1) hm (Carry.pure _) (blankStep h ht)
    have hw : stretch 1 r + pad (m-r) + stretch (r+1) (2*m) =
        stretch 1 (2*m+r) + pad (3*m-(2*m+r)) := by
      rw [add_right_comm,join 1 (r+1) r (2*m) (2*m+r) (by omega) (by omega)]
      congr 2;omega
    rw [hw,show 0+2*(r+1)+2*m-1+t=c by omega] at hpack
    exact Grouped.longer h3 (by omega) hpack
  · have h4 : 4 ≤ n := by
      by_contra! hlt
      have := Nat.mul_le_mul_right m (show n ≤ 3 by omega)
      omega
    let s := 2*m-r-1
    let b := r-m
    have he : r+s+1=2*m := by unfold s;omega
    have hb : r=m+b := by unfold b;omega
    obtain ⟨u,hu,hut⟩ := complement hm he (by omega) ht
    have hpack := Carry.finish (j:=r+1) hm (foldBack hb (show s+b+1=m by omega))
      (blankStep (by omega) hu)
    have hw : stretch 1 r + pad (2*m-r) + stretch (r+1) (2*m) =
        stretch 1 (2*m+r) + pad (4*m-(2*m+r)) := by
      rw [add_right_comm,join 1 (r+1) r (2*m) (2*m+r) (by omega) (by omega)]
      congr 2;omega
    rw [hw,show 2*b+1+2*(r+1)+2*m-1+u=c by omega] at hpack
    exact Grouped.longer h4 (by omega) hpack

end DenewadePair
