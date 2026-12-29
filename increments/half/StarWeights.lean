import StarExtension
import ColorResidue
import Mathlib.Data.Finset.Max

/-! Eliminate all the independent vertices before extracting the linear
coefficient. Each new vertex contributes the number of nonempty subsets
of its neighborhood that lie in a single core block. -/
namespace OMA.S_half_connected_spanning_subgraphs.Stars
open SimpleGraph Finset Colors
open scoped Classical
variable {n k q : ℕ}

noncomputable def weight (p : Partition n) (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, (2:ℕ)^((s.filter (fun y => y < x ∧ p.r y x)).card)

theorem distinct (p : Partition n) (s : Finset (Fin n))
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬p.r x y) : weight p s = s.card := by
  have he (x) (hx : x ∈ s) : s.filter (fun y => y < x ∧ p.r y x) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun y hy r => h y hy x hx r.1.ne r.2
  unfold weight
  rw [sum_congr rfl (show ∀ x ∈ s, (2:ℕ)^((s.filter (fun y => y < x ∧ p.r y x)).card) = 1
    from fun x hx => by rw [he x hx,card_empty,pow_zero])]
  simp

theorem collapse (c : Fin n → Fin q) (s : Finset (Fin n)) :
    ∑ b : Fin q, (2:ℕ)^((s.filter (fun x => c x = b)).card) = q + weight (Setoid.ker c) s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | insert a s h ih =>
    have hnot : a ∉ s := fun h0 => (lt_irrefl a) (h a h0)
    have hd (b : Fin q) :
        (2:ℕ)^(((insert a s).filter (fun x => c x = b)).card) =
          2^((s.filter (fun x => c x = b)).card) +
          if c a = b then 2^((s.filter (fun x => c x = b)).card) else 0 := by
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (fun h0 => hnot (mem_filter.mp h0).1),pow_succ,Nat.mul_two]
      simp
    have ha : (insert a s).filter (fun y => y < a ∧ (Setoid.ker c).r y a) =
        s.filter (fun y => c y = c a) := by
      ext y
      simp only [mem_filter,mem_insert,Setoid.ker_def]
      exact ⟨fun hu => ⟨hu.1.resolve_left hu.2.1.ne,hu.2.2⟩,
        fun hu => ⟨.inr hu.1,h _ hu.1,hu.2⟩⟩
    have he (x) (hx : x ∈ s) :
        (insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x) =
          s.filter (fun y => y < x ∧ (Setoid.ker c).r y x) := by
      rw [filter_insert,if_neg (fun h' => (not_lt_of_ge (h x hx).le) h'.1)]
    rw [sum_congr rfl (fun b _ => hd b),sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),ih]
    unfold weight
    rw [sum_insert hnot,ha]
    rw [sum_congr rfl (show ∀ x ∈ s,
      (2:ℕ)^(((insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) =
      2^((s.filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) from
      fun x hx => by rw [he x hx])]
    omega

lemma group_parts (q : ℕ) (f : Partition n → ℕ) :
    (∑ c : Fin n → Fin q, f (Setoid.ker c)) =
      ∑ p : Partition n, q.descFactorial (blocks p) * f p := by
  rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin q => Setoid.ker c)]
  apply sum_congr rfl
  intro p _
  have he (c : Fin n → Fin q) (h : c ∈ univ.filter (fun c => Setoid.ker c = p)) :
      f (Setoid.ker c) = f p := by rw [(mem_filter.mp h).2]
  rw [sum_congr rfl he, Finset.sum_const,smul_eq_mul,← partition_count p q,
    Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]

lemma divide (r : Fin n) (q : ℕ) (f : Partition n → ℕ) :
    (∑ c : Fin n → Fin (q+1), f (Setoid.ker c)) =
      (q+1) * ∑ p : Partition n, q.descFactorial (blocks p-1) * f p := by
  rw [group_parts,mul_sum]
  apply sum_congr rfl
  intro p _
  have he := Nat.succ_descFactorial_succ q (blocks p-1)
  rw [Nat.sub_add_cancel (pos_blocks p r)] at he
  rw [he,mul_assoc]

theorem reduced (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) (q : ℕ) :
    connectingCount (attach G S) ≡ ∑ p : Partition n,
      q.descFactorial (blocks p-1) * 2^internal G p *
        (∏ i, (q+1+weight p (S i))) [MOD q+1] := by
  have he := colored G S (q+1)
  simp only [collapse] at he
  have h₁ := divide (old n k r) q (fun p => 2^internal (attach G S) p)
  have h₂ := divide r q (fun p => 2^internal G p * ∏ i, (q+1+weight p (S i)))
  have h := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (h₁.symm.trans (he.trans h₂))
  simp only [← mul_assoc] at h
  rw [← h]
  exact residue (old n k r) _ _

#print axioms distinct
#print axioms collapse
#print axioms reduced
end OMA.S_half_connected_spanning_subgraphs.Stars
