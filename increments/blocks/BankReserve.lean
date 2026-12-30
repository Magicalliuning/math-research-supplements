import ExchangeBank

/-! Using equal-size, equal-weight reserves in a completely arbitrary
stock. The actual multisets in the reserves may vary across rows.
Liuning Peng with OpenAI Codex. -/
namespace ExchangeBank
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {n m c K k b h u : ℕ} {X : Bag}

lemma near_mean (hm : 1 ≤ m) (F : Fin m → Bag)
    (sp : Reserves.Spread K (fun i => (F i).sum))
    (tot : (∑ i, F i).sum = c*m) (i : Fin m) :
    c ≤ (F i).sum+K ∧ (F i).sum ≤ c+K := by
  have w : ∑ j, (F j).sum = c*m := by rw [← Multiset.sum_sum,tot]
  have left := sum_le_sum (s:=univ) fun j _ => sp j i
  have right := sum_le_sum (s:=univ) fun j _ => sp i j
  change ∑ j, (F j).sum ≤ ∑ _j : Fin m, ((F i).sum+K) at left
  change ∑ _j : Fin m, (F i).sum ≤ ∑ j, ((F j).sum+K) at right
  rw [w,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm m] at left
  rw [sum_add_distrib,w,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    smul_eq_mul,mul_comm m,mul_comm m,← Nat.add_mul] at right
  exact ⟨Nat.le_of_mul_le_mul_right left hm,Nat.le_of_mul_le_mul_right right hm⟩

theorem reserve (hm : 1 ≤ m)
    (size : X.card = n*m) (total : X.sum = c*m) (support : ∀ i ∈ X, i ≤ K)
    (R : Fin m → Bag) (length : ∀ i, (R i).card = h) (weight : ∀ i, (R i).sum = u)
    (ready : ∀ i, Flex k b K (R i))
    (avail : (∑ i, R i) + (∑ i, R i) ≤ X) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=X := by
  obtain ⟨U,e⟩ := exists_add_of_le avail
  have card : (∑ i, R i).card = h*m := by
    rw [Multiset.card_sum]
    simp [length,mul_comm]
  rw [e,Multiset.card_add,Multiset.card_add,card] at size
  have hn : h+h ≤ n := Nat.le_of_mul_le_mul_right
    (by rw [Nat.add_mul];omega : (h+h)*m ≤ n*m) hm
  have len : U.card = (n-(h+h))*m := by
    have hd := congrArg (fun z => z*m) (Nat.sub_add_cancel hn)
    change (n-(h+h)+(h+h))*m=n*m at hd
    rw [Nat.add_mul,Nat.add_mul] at hd;omega
  have win : Reserves.Window m K U := by
    intro a _ v hv large
    have := support v (by rw [e];simp [hv])
    omega
  obtain ⟨G,g,eg,sg⟩ := Reserves.chunks len win
  let H i := R i + (R i+G i)
  have used : ∑ i, H i=X := by
    unfold H;rw [sum_add_distrib,sum_add_distrib,eg,← add_assoc,← e]
  have sp : Reserves.Spread K (fun i => (H i).sum) := by
    intro i j
    have q : (G i).sum ≤ (G j).sum+K := sg i j
    simp only [H,Multiset.sum_add,weight]
    omega
  have eq : (∑ i, H i).sum=c*m := by rw [used,total]
  have ok (i) : Fresh n c K k b (H i) := by
    have near := near_mean hm H sp eq i
    refine ⟨⟨?_,near.1,near.2⟩,R i,R i+G i,rfl,ready i,(ready i).add _⟩
    simp only [H,Multiset.card_add,length,g]
    omega
  obtain ⟨F,good,cons⟩ := equalize hm H ok eq
  rw [used] at cons
  refine ⟨F,fun i => ⟨(good i).1,?_,(good i).2⟩,cons⟩
  intro v hv
  apply support
  rw [← cons];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
end ExchangeBank
