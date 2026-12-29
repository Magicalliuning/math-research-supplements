import TwicePrecision

/-! The weight of a vertex meeting just two parts, with exactly one
neighbor in one of them, jumps directly to a high power of two. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n b r k K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

lemma special_sum (x y z : ℕ) (h0 : x=0 ∨ y=0 ∨ z=0) (h1 : x=1 ∨ y=1 ∨ z=1) :
    2^x+2^y+2^z = (2:ℕ)^(x+y+z-1)+3 := by
  rcases h0 with h0|h0|h0 <;> rcases h1 with h1|h1|h1 <;> first | omega |
    (subst_vars; simp only [pow_zero,pow_one,zero_add,add_zero,add_comm 1,Nat.add_sub_cancel] <;> omega)

lemma special_weight {S : Finset (Fin n)} (h : Exceptional c S) :
    W c S = 2^(S.card-1) := by
  have el (p : Fin 3 → Prop) : (∃ i, p i) → p 0 ∨ p 1 ∨ p 2 := by
    rintro ⟨i,hx⟩
    exact Fin.cases (fun (h : p 0) => .inl h) (fun j =>
      Fin.cases (fun (h : p 1) => .inr (.inl h)) (fun u h => by
        have e : u=(0:Fin 1) := Subsingleton.elim _ _
        subst u;exact .inr (.inr h)) j) i hx
  have he := special_sum (load c S 0) (load c S 1) (load c S 2)
    (el (fun i => load c S i=0) h.1) (el (fun i => load c S i=1) h.2)
  rw [← load_count,← load_weight] at he
  omega

theorem forced_shape (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (hk : k+2 ≤ 2*K) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card)
    (hd : 2^(k+2) ∣ connectingCount (assembled K c f T U)) :
    ∃ i, Exceptional c (U i) := by
  let z := testProduct c f (Setoid.ker c)^K
  have hp : 2^(k+2) ∣ 2*(z*mass c (stack T U)) := by
    have hw := (twice_precision o h hf hb (stack T U)).of_dvd (Nat.pow_dvd_pow 2 hk)
    exact Nat.modEq_zero_iff_dvd.mp (hw.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [pow_succ' 2 (k+1),Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hp
  have ho : Odd z := Nat.coprime_two_right.mp
    ((odd_tests hf (show Odd 3 from ⟨1,rfl⟩)).pow_left K)
  have hq := cancel_odd ho hp
  unfold mass at hq
  rw [stack_prod T U (W c)] at hq
  have hn : Odd (mass c T) := Nat.coprime_two_right.mp
    (Nat.coprime_prod_left_iff.mpr (fun i _ => Nat.coprime_two_right.mpr (ht i)))
  have hw := cancel_odd hn hq
  by_contra! hh
  have hel : ∀ i ∈ (univ : Finset (Fin k)), ¬ 4 ∣ W c (U i) :=
    fun i _ => mt (four_iff c _ (hu i)).mp (hh i)
  have hr := product_limit univ (fun i => W c (U i)) hel
  rw [card_univ,Fintype.card_fin] at hr
  exact hr hw

theorem special_div (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (T : Fans n r) (U : Fans n k) (i : Fin k)
    (hi : Exceptional c (U i)) (hd : 2*K ≤ (U i).card) :
    2^(2*K) ∣ connectingCount (assembled K c f T U) := by
  have hp : 2^(2*K-1) ∣ mass c U := by
    have hw : 2^(2*K-1) ∣ W c (U i) := by
      rw [special_weight hi]
      exact Nat.pow_dvd_pow _ (by omega)
    exact hw.trans (dvd_prod_of_mem (fun j => W c (U j)) (mem_univ _))
  have he := twice_precision o h hf hb (stack T U)
  apply Nat.modEq_zero_iff_dvd.mp
  apply he.trans
  rw [Nat.modEq_zero_iff_dvd]
  unfold mass
  rw [stack_prod T U (W c)]
  apply (Nat.pow_dvd_pow 2 (show 2*K ≤ 1+(2*K-1) by omega)).trans
  rw [pow_add,pow_one]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _)

theorem jump (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (hk : k+2 ≤ 2*K) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card ∧ 2*K ≤ (U i).card) :
    (2^(k+2) ∣ connectingCount (assembled K c f T U) ↔ ∃ i, Exceptional c (U i)) ∧
    (2^(k+2) ∣ connectingCount (assembled K c f T U) ↔
        2^(2*K) ∣ connectingCount (assembled K c f T U)) := by
  have h₁ := forced_shape o h hf hb hk T ht U (fun i => (hu i).1)
  have h₂ : (∃ i, Exceptional c (U i)) → 2^(2*K) ∣ connectingCount (assembled K c f T U) :=
    fun ⟨i,hi⟩ => special_div o h hf hb T U i hi (hu i).2
  have h₃ := fun (hh : 2^(2*K) ∣ connectingCount (assembled K c f T U)) =>
    (Nat.pow_dvd_pow 2 hk).trans hh
  exact ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₂ ∘ h₁,h₃⟩⟩

#print axioms special_weight
#print axioms forced_shape
#print axioms special_div
#print axioms jump
end OMA.S_half_connected_spanning_subgraphs.Tests
