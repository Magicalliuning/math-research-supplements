import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Integer completion by the values zero, one and two.
Liuning Peng with OpenAI Codex. The count and block definitions are from @SkylerIreland
in the Left to Solve statement finance-monotone-count-vector-blocks.
-/
open Finset
namespace OMA.S_finance_monotone_count_vector_blocks

def countMultiset (K : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ v ∈ Finset.range (K + 1), Multiset.replicate (y v) v

def IsBlock (n K c : ℕ) (B : Multiset ℕ) : Prop :=
  Multiset.card B = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

end OMA.S_finance_monotone_count_vector_blocks

namespace Fill
open OMA.S_finance_monotone_count_vector_blocks

lemma interpolate {α : Type} (s : Finset α) (l u : α → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, l i ≤ u i) (lo : (∑ i ∈ s, l i) ≤ n) (hi : n ≤ ∑ i ∈ s, u i) :
    ∃ f : α → ℕ, (∀ i ∈ s, l i ≤ f i ∧ f i ≤ u i) ∧ ∑ i ∈ s, f i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨l,by simp,by simp at hi; simp [hi]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at lo hi
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have hl := h a (mem_insert_self _ _)
    have le := sum_le_sum hs
    let k := max (∑ i ∈ s, l i) (n-u a)
    have hk : k ≤ ∑ i ∈ s, u i := by dsimp [k]; omega
    obtain ⟨f,hf,he⟩ := ih k hs (le_max_left _ _) hk
    refine ⟨fun i => if i = a then n-k else f i,?_,?_⟩
    · intro i hi
      dsimp only
      rcases mem_insert.mp hi with rfl|hi
      · rw [if_pos rfl]; dsimp [k]; omega
      · rw [if_neg (show i ≠ a by rintro rfl; contradiction)]
        exact hf i hi
    · rw [sum_insert ha, if_pos rfl]
      have g : (∑ i ∈ s, if i = a then n-k else f i) = ∑ i ∈ s, f i :=
        sum_congr rfl fun i hi => if_neg (by rintro rfl; contradiction)
      rw [g,he]; dsimp [k]; omega

lemma distribute {m y0 y1 y2 : ℕ} (N W : Fin m → ℕ)
    (mass : (∑ i, N i) = y0 + y1 + y2)
    (wt : (∑ i, W i) = y1 + 2*y2)
    (cap : ∀ i, W i ≤ 2*N i)
    (zeros : (∑ i, (N i - W i)) ≤ y0)
    (odd : (∑ i, W i % 2) ≤ y1) :
    ∃ a b d : Fin m → ℕ, (∀ i, a i+b i+d i = N i ∧ b i+2*d i = W i) ∧
        (∑ i, a i) = y0 ∧ (∑ i, b i) = y1 ∧ (∑ i, d i) = y2 := by
  have lo : (∑ i, (W i - N i)) ≤ y2 := by
    have eq : (∑ i, (W i - N i)) + (∑ i, N i) = (∑ i, (N i-W i)) + ∑ i, W i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  have hi : y2 ≤ ∑ i, W i / 2 := by
    have eq : (∑ i, W i % 2) + 2 * (∑ i, W i / 2) = ∑ i, W i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  obtain ⟨d,hd,ed⟩ := interpolate univ (fun i => W i - N i) (fun i => W i / 2) y2
    (fun i _ => by have := cap i; omega) lo hi
  let b := fun i => W i - 2*d i
  let a := fun i => N i - (b i + d i)
  have eq (i) : a i + b i + d i = N i ∧ b i + 2*d i = W i := by
    have hi := hd i (mem_univ _)
    dsimp [a,b]; omega
  have ea := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).1)
  have eb := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2)
  simp only [sum_add_distrib,← mul_sum] at ea eb
  rw [show univ.sum N = _ from mass] at ea
  rw [show univ.sum W = _ from wt] at eb
  exact ⟨a,b,d,eq,by omega,by omega,ed⟩

def low (a b d : ℕ) : Multiset ℕ :=
  Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate d 2

lemma pool {m : ℕ} (a : Fin m → ℕ) (v : ℕ) :
    ∑ i, Multiset.replicate (a i) v = Multiset.replicate (∑ i, a i) v := by
  let f : ℕ →+ Multiset ℕ :=
    { toFun := fun k => Multiset.replicate k v
      map_zero' := by simp
      map_add' := fun _ _ => Multiset.replicate_add _ _ _ }
  exact (map_sum f a univ).symm

lemma finish {m n K c y0 y1 y2 : ℕ} {H : Multiset ℕ} {y : ℕ → ℕ}
    (tags : Fin m → Multiset ℕ) (ht : ∑ i, tags i = H)
    (bag : low y0 y1 y2 + H = countMultiset K y)
    (hc : ∀ i, (tags i).card ≤ n) (hs : ∀ i, (tags i).sum ≤ c)
    (mass : y0+y1+y2+H.card = n*m) (wt : y1+2*y2+H.sum = c*m)
    (cap : ∀ i, c - (tags i).sum ≤ 2*(n-(tags i).card))
    (zeros : (∑ i, ((n-(tags i).card) - (c-(tags i).sum))) ≤ y0)
    (odd : (∑ i, (c-(tags i).sum)%2) ≤ y1) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  let N := fun i => n-(tags i).card
  let W := fun i => c-(tags i).sum
  have hn : (∑ i, N i) + H.card = n*m := by
    rw [← ht,Multiset.card_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (hc i)
      _ = _ := by simp [mul_comm]
  have hw : (∑ i, W i) + H.sum = c*m := by
    rw [← ht,Multiset.sum_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, c := sum_congr rfl fun i _ => Nat.sub_add_cancel (hs i)
      _ = _ := by simp [mul_comm]
  obtain ⟨a,b,d,eq,ea,eb,ed⟩ := distribute N W (hn.trans mass.symm |> Nat.add_right_cancel)
    (hw.trans wt.symm |> Nat.add_right_cancel) cap zeros odd
  let B := fun i => low (a i) (b i) (d i) + tags i
  have cover : ∑ i, B i = countMultiset K y := by
    simp only [B,low,sum_add_distrib,pool,ht,ea,eb,ed]
    exact bag
  refine ⟨B,fun i => ⟨?_,?_,?_⟩,cover⟩
  · simp only [B,low,Multiset.card_add,Multiset.card_replicate,(eq i).1]
    exact Nat.sub_add_cancel (hc i)
  · intro v hv
    have h : v ∈ countMultiset K y := by
      rw [← cover]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨x,hx,he⟩ := Multiset.mem_sum.mp h
    rw [(Multiset.mem_replicate.mp he).2]
    exact Nat.le_of_lt_succ (mem_range.mp hx)
  · have h := (eq i).2
    dsimp [W] at h
    have := hs i
    simp [B,low,Multiset.sum_replicate,smul_eq_mul]
    omega

lemma deal {m : ℕ} (H : Multiset ℕ) (hm : H.card ≤ m) :
    ∃ t : Fin m → Multiset ℕ, (∑ i, t i) = H ∧
      (∀ i, t i = 0 ∨ ∃ v ∈ H, t i = {v}) ∧
      (H.card = m → ∀ i, (t i).card = 1) := by
  induction m generalizing H with
  | zero =>
    have hz : H = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => 0,by simp [hz],fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    induction H using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,fun _ => Or.inl rfl,by simp⟩
    | cons v S _ =>
      rw [Multiset.card_cons] at hm
      obtain ⟨t,e,w,full⟩ := ih S (by omega)
      let u : Fin (m+1) → Multiset ℕ := Fin.cons {v} t
      refine ⟨u,?_,?_,?_⟩
      · rw [Fin.sum_univ_succ]; simp [u,e,Multiset.singleton_add]
      · intro i
        refine Fin.cases (Or.inr ⟨v,by simp,by simp [u]⟩) (fun j => ?_) i
        simp only [u,Fin.cons_succ]
        rcases w j with h|⟨x,hx,ex⟩
        · exact Or.inl h
        · exact Or.inr ⟨x,by simp [hx],ex⟩
      · intro he i
        rw [Multiset.card_cons] at he
        refine Fin.cases (by simp [u]) (fun j => ?_) i
        simpa [u] using full (by omega) j
end Fill
