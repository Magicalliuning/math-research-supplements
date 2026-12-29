import Positions
/-!
The virtual demands close. Liuning Peng with OpenAI Codex.
A maximal postfixed set cannot overflow the available low labels.
-/
open Finset
namespace PrescribedSums.Problem
variable (p : Problem) (V : Indices)

lemma totals (g : p.Good V) :
    (∑ i ∈ p.lowPos V, (p.D-i)) + (labels p.D (p.real V)).sum +
      (labels p.D (p.output V)).sum = p.A.sum + (labels p.D V).sum := by
  have h := congrArg Multiset.sum (p.wants V g)
  simp only [Multiset.sum_sum,Multiset.sum_singleton,Multiset.sum_add] at h
  rw [sum_add_distrib,p.cover_high V g (fun i => p.D+1+i)] at h
  unfold lowPos
  rw [sum_image (p.injX V).injOn,add_assoc]
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton] at h ⊢
  exact h

lemma full_left (D : ℕ) (pos : 0 < D) :
    2 * ((∑ i ∈ range (D-1), (D-i))+1) = D*(D+1) := by
  have e : (∑ i ∈ range D, (D-i)) + ∑ i ∈ range D, i = D*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range D, D := sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le
      _ = D*D := by simp
  have w : ∑ i ∈ range D, (D-i) = (∑ i ∈ range (D-1), (D-i))+1 := by
    conv_lhs => arg 1; rw [show D=D-1+1 by omega]
    rw [sum_range_succ,show D-(D-1)=1 by omega]
  have e' := sum_range_id_mul_two D
  have h : D*(D-1)+D = D*D := by rw [← Nat.mul_succ]; congr 1; omega
  nlinarith only [w,h,e,e']

lemma full_right (D k : ℕ) :
    2*(labels D (range k)).sum + D*(D+1) = (D+k)*(D+k+1) := by
  rw [labels_sum,card_range,total]
  have e := sum_range_id_mul_two k
  have h : k*(k-1)+k = k*k := by
    cases k with
    | zero => simp
    | succ k => rw [← Nat.mul_succ]; simp
  nlinarith only [e,h]

lemma missing (S : Indices) (h : S ⊆ range p.k) :
    (labels p.D (range p.k)).sum ≤
      (labels p.D S).sum + (p.D+p.k)*(p.k-S.card) := by
  have e : (labels p.D (range p.k)).sum =
      (labels p.D S).sum + ∑ i ∈ range p.k \ S, (p.D+1+i) := by
    simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
    symm; rw [add_comm,sum_sdiff h]
  rw [e]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range p.k \ S, (p.D+p.k) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp (mem_sdiff.mp hi).1
      omega
    _ = _ := by
      have z := card_sdiff_add_card_eq_card h
      rw [card_range] at z
      rw [sum_const,smul_eq_mul,mul_comm]
      congr 1; omega

lemma no_overflow (g : p.Good V) (full : p.k + V.card + 1 = p.D)
    (more : V.card < (p.output V).card) : False := by
  have low : p.lowPos V = range (p.D-1) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      have := (p.boundX V g j).2 more
      rw [mem_range]; omega
    · rw [card_range,p.low_size]; omega
  have sum := p.totals V g
  rw [low] at sum
  have grow := weight_growth p.D p.k g.grows g.high (p.valid_output V)
  have left := full_left p.D (by omega)
  have right := full_right p.D p.k
  have miss := p.missing _ (p.real_sub V)
  have eq := p.real_size V g
  have e : (p.D+p.k)*(p.k-(p.real V).card) + (p.D+p.k)*V.card =
      (p.D+p.k)*(p.output V).card := by
    rw [← Nat.mul_add]; congr 1; omega
  have room := p.room
  nlinarith only [sum,grow,left,right,miss,e,more,room]

theorem closed : ∃ V, p.Good V ∧ p.output V = V := by
  obtain ⟨V,g,f|⟨e,h⟩⟩ := p.maximal
  · exact ⟨V,g,f⟩
  · exact (p.no_overflow V g e h).elim

lemma complete_high (g : p.Good V) (fix : p.output V = V) : p.real V = range p.k := by
  have e := p.real_size V g
  rw [fix] at e
  exact eq_of_subset_of_card_le (p.real_sub V) (by rw [card_range]; omega)

end PrescribedSums.Problem
