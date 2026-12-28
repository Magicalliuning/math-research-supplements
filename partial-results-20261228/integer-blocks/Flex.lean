import Balanced
import TailPack

/-! An interval decomposes into equally weighted parts with sizes differing by at most one.
Written with OpenAI Codex. -/
namespace DenewadePair

def Flex (n A : ℕ) (X W : Bag) : Prop :=
  ∃ s : Multiset Bag, s.sum=X ∧ s.map (fun r => r.sum-A)=W ∧
    ∀ b ∈ s, (n ≤ b.card ∧ b.card ≤ n+1) ∧ A ≤ b.sum

theorem Flex.merge {n A : ℕ} {X W X' W' : Bag}
    (h : Flex n A X W) (h' : Flex n A X' W') : Flex n A (X+X') (W+W') := by
  obtain ⟨s,rfl,rfl,hs⟩ := h
  obtain ⟨t,rfl,rfl,ht⟩ := h'
  refine ⟨s+t,by simp,by simp,fun b h => ?_⟩
  exact (Multiset.mem_add.mp h).elim (hs b) (ht b)

theorem Flex.steady {n k m A : ℕ} {X : Bag} (h : Grouped k m A X)
    (hl : n ≤ k) (hu : k ≤ n+1) : Flex n A X (pad m) := by
  obtain ⟨s,h1,h2,h3⟩ := h.carry
  refine ⟨s,h1,h2,fun b hb => ?_⟩
  have h := h3 b hb
  omega

theorem Flex.one {n s a : ℕ} (h : n ≤ 1) (ha : a ≤ s) (b : ℕ) :
    Flex n a (stretch s b) (stretch (s-a) b) := by
  let v := stretch s b
  refine ⟨v.map fun x => ({x} : Bag),Multiset.sum_map_singleton _,?_,?_⟩
  · rw [Multiset.map_map]
    unfold v
    rw [map_stretch]
    apply seq_eq
    intro i _
    simp
    omega
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hb
    have := (mem_stretch hx).1
    simp
    omega

private theorem singleton_map {α : Type} (t : Multiset α) (f : α → ℕ) :
    (t.map fun p => ({f p} : Bag)).sum = t.map f := by
  simpa using Multiset.sum_map_singleton (t.map f)

theorem Flex.finish {n M T A j : ℕ} {X W : Bag} (hm : 0 < M)
    (h : Flex n A X W) (hπ : Both (stretch 0 M) W (stretch T M)) :
    Near M (A + 2*j + 2*M - 1 + T) (X + stretch j (2*M)) := by
  obtain ⟨s,hX,hW,hs⟩ := h
  obtain ⟨t,ht,ht',ht''⟩ := hπ
  obtain ⟨q,h1,h2,h3⟩ := align (s:=s) (t:=t) (fun r => r.sum-A) Prod.snd
    (hW.trans ht'.symm)
  let F (v : ℕ) := j+2*M-1+T-v
  let row := fun p : Bag × ℕ × ℕ =>
    p.1 + (({j+p.2.1} : Bag)+{F (p.2.1+p.2.2)})
  have hpairs (p : Bag × ℕ × ℕ) (hp : p ∈ q) :
      n+2 ≤ (row p).card ∧ (row p).card ≤ n+3 ∧ (row p).sum=A+2*j+2*M-1+T := by
    have hb := hs p.1 (by rw [← h1];exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩)
    have he := h3 p hp
    have hh : p.2.1+p.2.2 ∈ stretch T M := by
      rw [← ht'']
      exact Multiset.mem_map.mpr ⟨p.2,by rw [← h2];exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
    have := mem_stretch hh
    simp only [row,Multiset.card_add,Multiset.card_singleton,Multiset.sum_add,
      Multiset.sum_singleton,F]
    omega
  refine Near.from_bag (s := q.map row) ?_ ?_ ?_ ?_
  · have hc := congrArg Multiset.card ht
    rw [Multiset.card_map,stretch,seq_size] at hc
    rw [Multiset.card_map,← hc,← h2,Multiset.card_map]
  · unfold row
    rw [Multiset.sum_map_add,Multiset.sum_map_add,h1,hX,
      singleton_map q (fun p => j+p.2.1),singleton_map q (fun p => F (p.2.1+p.2.2))]
    have hx : q.map (fun p => j+p.2.1) = stretch j M := by
      change q.map ((j+·) ∘ Prod.fst ∘ Prod.snd) = _
      rw [← Multiset.map_map,← Multiset.map_map,h2,ht,shift_stretch,Nat.add_zero]
    have hy : q.map (fun p => F (p.2.1+p.2.2)) = stretch (j+M) M := by
      change q.map (F ∘ (fun p : ℕ × ℕ => p.1+p.2) ∘ Prod.snd) = _
      rw [← Multiset.map_map,← Multiset.map_map,h2,ht'',map_stretch]
      rw [stretch,← seq_flip (f:=fun i=> j+M+i)]
      apply seq_eq
      intro i hi
      unfold F
      omega
    rw [hx,hy,cat,show M+M=2*M by omega]
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hb
    exact (hpairs p hp).2.2
  · intro b hb a ha
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨p',hp',rfl⟩ := Multiset.mem_map.mp ha
    have := (hpairs p hp).2.1
    have := (hpairs p' hp').1
    omega

theorem smallFlex {s m : ℕ} (_h : s ≤ m) :
    Flex 0 0 (stretch 1 s) (stretch 1 s + pad (m-s)) := by
  have hv := Flex.one (n:=0) (by decide) (by decide : 0 ≤ 1) s
  have hw := Flex.steady (n:=0) (Grouped.zeros 0 (m-s)) le_rfl (by decide)
  simpa [pad_zero] using hv.merge hw

theorem bigFlex {m r b s : ℕ} (hr : r=m+b) (hs : s+b+1=m) :
    Flex 1 (2*b+1) (stretch 1 r) (stretch 1 s + pad (m-s)) := by
  have hp : Grouped 2 b (2*b+1) (stretch 1 (2*b)) := by
    by_cases hb : 0 < b
    · have h := pairs hb 1
      rw [show 2*1+2*b-1=2*b+1 by omega] at h
      exact h
    · have h0 : b=0 := by omega
      subst b
      exact ⟨0,by simp,by simp [nil],by simp⟩
  have h1 := Flex.one (n:=1) le_rfl (le_refl (2*b+1)) (s+1)
  have h2 := Flex.steady (n:=1) hp (by decide) (by decide)
  have h := h1.merge h2
  rw [add_comm (stretch (2*b+1) _),join 1 (2*b+1) (2*b) (s+1) r (by omega) (by omega),
    Nat.sub_self,show s+1=1+s by omega,←cat 0 1,show stretch 0 1=pad 1 from rfl,
    add_comm (pad 1),add_assoc,pad_add,show 1+b=m-s by omega] at h
  exact h

theorem Flex.equal_load {m n c : ℕ} {X : Bag} (h : Flex n c X (pad m)) :
    Near m c X := by
  obtain ⟨s,hx,hm,hb⟩ := h
  refine Near.from_bag (s:=s) ?_ hx ?_ ?_
  · rw [← Multiset.card_map (fun r : Bag => r.sum-c),hm,pad_eq,Multiset.card_replicate]
  · intro b hu
    have hs : b.sum-c ∈ pad m := by
      rw [← hm]
      exact Multiset.mem_map.mpr ⟨b,hu,rfl⟩
    rw [pad_eq] at hs
    have := (Multiset.mem_replicate.mp hs).2
    have := hb b hu
    omega
  · intro b hu a hv
    have := hb b hu
    have := hb a hv
    omega

end DenewadePair
