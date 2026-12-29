import PanelReduction

/-! In three parts a load has weight divisible by four only when
exactly two parts are occupied and one contributes a single neighbor. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n k : ℕ} {c : Fin n → Fin 3}

def load (c : Fin n → Fin 3) (S : Finset (Fin n)) (i : Fin 3) :=
  (S.filter (fun x => c x=i)).card

def Exceptional (c : Fin n → Fin 3) (S : Finset (Fin n)) : Prop :=
  (∃ i, load c S i=0) ∧ (∃ j, load c S j=1)

lemma load_count (c : Fin n → Fin 3) (S : Finset (Fin n)) :
    S.card = load c S 0 + load c S 1 + load c S 2 := by
  have he := card_eq_sum_card_fiberwise (f:=c) (s:=S) (t:=univ) (fun _ _ => mem_univ _)
  rw [Fin.sum_univ_three] at he
  exact he

lemma load_weight (c : Fin n → Fin 3) (S : Finset (Fin n)) :
    W c S + 3 = 2^load c S 0 + 2^load c S 1 + 2^load c S 2 := by
  have he := collapse c S
  rw [Fin.sum_univ_three] at he
  rw [add_comm]
  exact he.symm

lemma power_four (t : ℕ) :
    (t=0 ∧ (2:ℕ)^t=1) ∨ (t=1 ∧ (2:ℕ)^t=2) ∨ (2 ≤ t ∧ 4 ∣ (2:ℕ)^t) := by
  rcases t with _|_|t
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact Or.inr (Or.inr ⟨by omega,Nat.pow_dvd_pow 2 (show 2 ≤ t+2 by omega)⟩)

theorem four_iff (c : Fin n → Fin 3) (S : Finset (Fin n)) (hd : 3 ≤ S.card) :
    4 ∣ W c S ↔ Exceptional c S := by
  have hh := load_count c S
  have hw := load_weight c S
  have el (p : Fin 3 → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
    constructor
    · rintro ⟨i,h⟩
      exact Fin.cases (fun (h : p 0) => .inl h) (fun j =>
        Fin.cases (fun (h : p 1) => .inr (.inl h)) (fun u h => by
          have e : u=(0:Fin 1) := Subsingleton.elim _ _
          subst u;exact .inr (.inr h)) j) i h
    rintro (h|h|h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  unfold Exceptional
  rw [el,el]
  rcases power_four (load c S 0) with h|h|h <;>
    rcases power_four (load c S 1) with l|l|l <;>
    rcases power_four (load c S 2) with t|t|t <;> omega

lemma cancel_odd {v t m : ℕ} (hv : Odd v) (h : 2^m ∣ v*t) : 2^m ∣ t :=
  ((Nat.coprime_two_left.mpr hv).pow_left m).dvd_of_dvd_mul_left h

lemma product_limit {ι : Type} (S : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ S, ¬4 ∣ f x) :
    ¬ 2^(S.card+1) ∣ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro he
    rw [card_insert_of_notMem hi,prod_insert hi] at he
    apply ih (fun j hj => h j (mem_insert_of_mem hj))
    have hn := h i (mem_insert_self _ _)
    by_cases hv : 2 ∣ f i
    · obtain ⟨t,ht⟩ := hv
      rw [ht] at hn he
      rw [pow_succ' 2 (S.card+1),mul_assoc,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at he
      exact cancel_odd (v:=t) (Nat.odd_iff.mpr (by omega)) he
    exact (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans
      (cancel_odd (v:=f i) (Nat.odd_iff.mpr (by omega)) he)

#print axioms four_iff
#print axioms product_limit
end OMA.S_half_connected_spanning_subgraphs.Tests
