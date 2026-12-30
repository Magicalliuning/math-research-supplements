import Bundles
import Mathlib.Data.Fin.Tuple.Sort

/-! Combining decompositions at the original multiplicities by balancing cardinalities.
The opposite-order idea appears in the public notes of @lania980.
Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

def Near (m c : ℕ) (X : Bag) : Prop :=
  ∃ f : Fin m → Bag, ∑ i, f i = X ∧ (∀ i, (f i).sum=c) ∧
    ∀ i j, (f i).card ≤ (f j).card+1

variable {m n c d h : ℕ} {X Y : Bag}

theorem Grouped.near (h : Grouped n m c X) : Near m c X := by
  obtain ⟨f,hf,ht⟩ := h.asFin
  refine ⟨f,ht,fun i => (hf i).2,fun i j => ?_⟩
  rw [(hf i).1,(hf j).1]
  omega

theorem Near.from_bag {s : Multiset Bag} (he : s.card=m) (ht : s.sum=X)
    (hc : ∀ b ∈ s, b.sum=c)
    (hn : ∀ b ∈ s, ∀ a ∈ s, b.card ≤ a.card+1) : Near m c X := by
  let l := s.toList
  have hL : (l : Multiset Bag)=s := Multiset.coe_toList s
  have hmem (i : Fin l.length) : l.get i ∈ s := by
    rw [← hL,Multiset.mem_coe]
    exact List.get_mem l i
  have e : m=l.length := by rw [← he,← hL];simp
  let p := finCongr e
  refine ⟨fun i => l.get (p i),?_,fun i => hc _ (hmem _),fun i j =>
    hn _ (hmem _) _ (hmem _)⟩
  rw [Equiv.sum_comp p l.get,← List.sum_ofFn,List.ofFn_get,
    ← Multiset.sum_coe,hL,ht]

theorem Near.add (hx : Near m c X) (hy : Near m d Y) : Near m (c+d) (X+Y) := by
  obtain ⟨f,rfl,hc,hn⟩ := hx
  obtain ⟨g,rfl,hd,ho⟩ := hy
  let p := Tuple.sort fun i => (f i).card
  let q := (Fin.revPerm (n:=m)).trans (Tuple.sort fun i => (g i).card)
  have hf {i j : Fin m} (h : i ≤ j) : (f (p i)).card ≤ (f (p j)).card :=
    Tuple.monotone_sort (fun i => (f i).card) h
  have hg {i j : Fin m} (h : i ≤ j) : (g (q j)).card ≤ (g (q i)).card :=
    Tuple.monotone_sort (fun i => (g i).card) (Fin.rev_le_rev.mpr h)
  refine ⟨fun i => f (p i)+g (q i),?_,?_,?_⟩
  · rw [sum_add_distrib,Equiv.sum_comp p f,Equiv.sum_comp q g]
  · intro i
    rw [Multiset.sum_add,hc,hd]
  · intro i j
    rw [Multiset.card_add,Multiset.card_add]
    rcases le_total i j with h|h
    · have h1 := hf h
      have h2 := ho (q i) (q j)
      omega
    · have h1 := hg h
      have h2 := hn (p i) (p j)
      omega

theorem Near.empty (m : ℕ) : Near m 0 0 :=
  ⟨fun _ => 0,by simp,by simp,by simp⟩

theorem Near.horizontal (hx : Near m c X) (q : ℕ) : Near m (q*c) (q • X) := by
  induction q with
  | zero => simpa using Near.empty m
  | succ q ih =>
    rw [Nat.succ_mul,succ_nsmul]
    exact ih.add hx

theorem Near.vertical (hx : Near m c X) (q : ℕ) : Near (q*m) c (q • X) := by
  obtain ⟨f,rfl,hc,hn⟩ := hx
  let e : Fin q × Fin m ≃ Fin (q*m) := finProdFinEquiv
  let g : Fin q × Fin m → Bag := fun p => f p.2
  refine ⟨fun i => g (e.symm i),?_,fun _ => hc _,fun _ _ => hn _ _⟩
  rw [Equiv.sum_comp e.symm g,Fintype.sum_prod_type]
  simp [g]

theorem Near.pad_to (hx : Near m c X) (h : X.card ≤ n*m) :
    Grouped n m c (X+pad (n*m-X.card)) := by
  obtain ⟨f,rfl,hs,hl⟩ := hx
  rw [Multiset.card_sum] at h ⊢
  have ub (i : Fin m) : (f i).card ≤ n := by
    by_contra! hgt
    have hf : ∑ _j : Fin m, n < ∑ j, (f j).card :=
      sum_lt_sum (fun j _ => by have := hl i j;omega) ⟨i,mem_univ _,hgt⟩
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm m n] at hf
    omega
  let g (i : Fin m) := f i + pad (n-(f i).card)
  let bs := ∑ i : Fin m, ({g i} : Multiset Bag)
  refine ⟨bs, ?_, ?_, ?_⟩
  · simp [bs,Multiset.card_sum]
  · simp only [bs,g,Multiset.sum_sum,Multiset.sum_singleton,sum_add_distrib]
    have hz : ∑ i, pad (n-(f i).card) = pad (∑ i, (n-(f i).card)) := by
      have haux (s : Finset (Fin m)) : ∑ i ∈ s, pad (n-(f i).card) =
          pad (∑ i ∈ s, (n-(f i).card)) := by
        induction s using Finset.induction_on with
        | empty => simp [pad_zero]
        | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,ih,pad_add]
      exact haux univ
    have hsum : (∑ i, (n-(f i).card))+(∑ i, (f i).card)=n*m := by
      rw [← sum_add_distrib]
      have ht := sum_congr (s₁ := (univ : Finset (Fin m))) (s₂ := univ)
        (f := fun i => n-(f i).card+(f i).card) (g := fun _ => n) rfl
        (fun i _ => Nat.sub_add_cancel (ub i))
      rw [ht];simp [mul_comm]
    rw [hz,show (∑ i, (n-(f i).card))=n*m-∑ i, (f i).card by omega]
  · intro b hb
    simp [bs,Multiset.mem_sum] at hb
    obtain ⟨i,rfl⟩ := hb
    simp [g,pad_eq,hs,Nat.add_sub_of_le (ub i)]

end DenewadePair
