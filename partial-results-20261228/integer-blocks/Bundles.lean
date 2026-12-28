import Matching

/-! Equal-sum multisets and joining integer margins without division.
Written with OpenAI Codex. -/
open Finset
namespace DenewadePair

theorem align {α β γ : Type} {s : Multiset α} {t : Multiset β}
    (f : α → γ) (g : β → γ) (he : s.map f = t.map g) :
    ∃ q : Multiset (α × β), q.map Prod.fst = s ∧ q.map Prod.snd = t ∧
      ∀ p ∈ q, f p.1 = g p.2 := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    have ht : t = 0 := by
      have := congrArg Multiset.card he
      apply Multiset.card_eq_zero.mp
      simpa using this.symm
    subst t
    exact ⟨0,by simp,by simp,by simp⟩
  | cons a s ih =>
    have ha : f a ∈ t.map g := by rw [← he]; simp
    obtain ⟨b,hb,hba⟩ := Multiset.mem_map.mp ha
    obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hb
    rw [hu,Multiset.map_cons,Multiset.map_cons,hba] at he
    have hsu : s.map f = u.map g := by simpa using he
    obtain ⟨q,h1,h2,h3⟩ := ih hsu
    refine ⟨(a,b) ::ₘ q,by simp [h1],by simp [h2,hu],?_⟩
    intro p hp
    rcases Multiset.mem_cons.mp hp with eq|hm
    · subst p;exact hba.symm
    · exact h3 p hm

def Grouped (n M T : ℕ) (X : Bag) : Prop :=
  ∃ bs : Multiset Bag, bs.card=M ∧ bs.sum=X ∧ ∀ b ∈ bs, b.card=n ∧ b.sum=T

theorem Grouped.add {n n' M T T' : ℕ} {X X' : Bag}
    (h : Grouped n M T X) (h' : Grouped n' M T' X') :
    Grouped (n+n') M (T+T') (X+X') := by
  obtain ⟨s,hs,rfl,he⟩ := h
  obtain ⟨t,ht,rfl,hg⟩ := h'
  obtain ⟨q,h1,h2,_⟩ := align (s:=s) (t:=t) (fun _ => (0:ℕ)) (fun _ => 0)
    (by simp [Multiset.map_const',hs,ht])
  refine ⟨q.map (fun p => p.1+p.2),?_,?_,?_⟩
  · rw [Multiset.card_map,← hs,← h1,Multiset.card_map]
  · rw [Multiset.sum_map_add,h1,h2]
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hb
    have hl := he p.1 (by rw [← h1]; exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩)
    have hr := hg p.2 (by rw [← h2]; exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩)
    simp [hl,hr]

theorem pad_eq (n : ℕ) : pad n = Multiset.replicate n 0 := by
  simp [pad,seq,Multiset.nsmul_singleton]

theorem Grouped.zeros (n M : ℕ) : Grouped n M 0 (pad (n*M)) := by
  refine ⟨Multiset.replicate M (pad n),by simp,?_,?_⟩
  · rw [Multiset.sum_replicate,pad_eq,pad_eq,← Multiset.nsmul_singleton,
        ← Multiset.nsmul_singleton,← mul_nsmul,mul_comm]
  · intro b hb
    obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hb
    simp [pad_eq]

theorem Grouped.asFin {n M T : ℕ} {X : Bag} (h : Grouped n M T X) :
    ∃ f : Fin M → Bag, (∀ i, (f i).card=n ∧ (f i).sum=T) ∧ ∑ i, f i=X := by
  obtain ⟨s,rfl,rfl,hs⟩ := h
  let l := s.toList
  have he : (l : Multiset Bag) = s := Multiset.coe_toList s
  have hn : l.length=s.card := by simpa using congrArg Multiset.card he
  let e := finCongr hn.symm
  refine ⟨fun i => l.get (e i),fun i => hs _ ?_,?_⟩
  · have hj : ∀ t : Fin l.length, l.get t ∈ s := by
      intro t
      rw [← he, Multiset.mem_coe]
      exact List.get_mem _ _
    exact hj (e i)
  · rw [Equiv.sum_comp e (fun j => l.get j),← List.sum_ofFn,List.ofFn_get,
      ← Multiset.sum_coe,he]

def Carry (n A : ℕ) (X W : Bag) : Prop :=
  ∃ s : Multiset Bag, s.sum=X ∧ s.map (fun r => r.sum-A)=W ∧
    ∀ b ∈ s, b.card=n ∧ A ≤ b.sum

theorem Carry.merge {n A : ℕ} {X W X' W' : Bag}
    (h : Carry n A X W) (h' : Carry n A X' W') : Carry n A (X+X') (W+W') := by
  obtain ⟨s,rfl,rfl,hs⟩ := h
  obtain ⟨t,rfl,rfl,ht⟩ := h'
  refine ⟨s+t,by simp,by simp,fun b h => ?_⟩
  exact (Multiset.mem_add.mp h).elim (hs b) (ht b)

theorem Carry.pure (X : Bag) : Carry 1 0 X X := by
  refine ⟨X.map fun x => ({x} : Bag), Multiset.sum_map_singleton _,?_,?_⟩
  · simp
  · intro b hb
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hb
    simp

theorem mem_stretch {a n x : ℕ} (h : x ∈ stretch a n) : a ≤ x ∧ x < a+n := by
  simp [stretch,seq,Multiset.mem_sum] at h
  obtain ⟨_,_,_⟩ := h
  omega

theorem map_stretch (a n : ℕ) (f : ℕ → ℕ) :
    (stretch a n).map f = seq (fun i => f (a+i)) n := by
  induction n with
  | zero => simp [nil,seq]
  | succ n ih =>
    rw [← cat,single,Multiset.map_add,ih,Multiset.map_singleton]
    simp only [seq,sum_range_succ]

private theorem singleton_map {α : Type} (t : Multiset α) (f : α → ℕ) :
    (t.map fun p => ({f p} : Bag)).sum = t.map f := by
  simpa using Multiset.sum_map_singleton (t.map f)

theorem Carry.finish {n M T A j : ℕ} {X W : Bag} (hm : 0 < M)
    (h : Carry n A X W) (hπ : Both (stretch 0 M) W (stretch T M)) :
    Grouped (n+2) M (A + 2*j + 2*M - 1 + T) (X + stretch j (2*M)) := by
  obtain ⟨s,hX,hW,hs⟩ := h
  obtain ⟨t,ht,ht',ht''⟩ := hπ
  obtain ⟨q,h1,h2,h3⟩ := align (s:=s) (t:=t) (fun r => r.sum-A) Prod.snd
    (hW.trans ht'.symm)
  let F (v : ℕ) := j+2*M-1+T-v
  let row := fun p : Bag × ℕ × ℕ =>
    p.1 + (({j+p.2.1} : Bag)+{F (p.2.1+p.2.2)})
  refine ⟨q.map row,?_,?_,?_⟩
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
    have hb := hs p.1 (by rw [← h1];exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩)
    have he := h3 p hp
    have hh : p.2.1+p.2.2 ∈ stretch T M := by
      rw [← ht'']
      exact Multiset.mem_map.mpr ⟨p.2,by rw [← h2];exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
    have := mem_stretch hh
    simp only [row,Multiset.card_add,Multiset.card_singleton,Multiset.sum_add,
      Multiset.sum_singleton,F]
    omega

end DenewadePair
