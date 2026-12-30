import BoardCost

/- Two congruences for the original Delacorte score. The variance identity
   goes back to the root board and is used here with undoubled coordinates.
   Printed labels in group n 2 are the even ones. -/
namespace DelacorteRadialBound.Checkerboard
open Finset PrimeExchange
variable {n : ℕ}

def first (q : Board n) (d : ℕ) : ℤ := ∑ i ∈ group n d, ((q i).1.val : ℤ)
def second (q : Board n) (d : ℕ) : ℤ := ∑ i ∈ group n d, ((q i).2.val : ℤ)
def sq (q : Board n) (d : ℕ) : ℤ :=
  ∑ i ∈ group n d, (((q i).1.val:ℤ)^2 + ((q i).2.val:ℤ)^2)
def term (q : Board n) (d : ℕ) :=
  ((group n d).card:ℤ) * sq q d - ((first q d)^2 + (second q d)^2)

theorem expansion (q : Board n) :
    (siteScore q : ℤ) = ∑ d ∈ range (n*n+1), (d.totient:ℤ) * term q d := by
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [twice,mul_sum]
  have h := DelacorteVariance.divisor_variance univ (fun i : Label n => i.val+1)
    (fun i => ((q i).1.val:ℤ)) (fun i => ((q i).2.val:ℤ)) (n*n)
    (fun i _ => ⟨by omega,by have := i.isLt; omega⟩)
  unfold raw weighted dst
  rw [h]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem transpose (q : Board n) (f : Fin n → ℤ) :
    ∑ i, f (q i).1 = ∑ i, f (q i).2 := by
  rw [Equiv.sum_comp q (fun s => f s.1),Equiv.sum_comp q (fun s => f s.2)]
  exact (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) (fun s => f s.1)).symm

theorem baseline (q : Board n) : 2 ∣ term q 1 := by
  have e : group n 1 = univ := by ext i; simp [group]
  have u := transpose q (fun i => (i.val:ℤ))
  have v := transpose q (fun i => (i.val:ℤ)^2)
  unfold term sq first second
  rw [e,sum_add_distrib,u,v]
  exact ⟨(univ : Finset (Label n)).card * (∑ i, ((q i).2.val:ℤ)^2) - (∑ i, ((q i).2.val:ℤ))^2,by ring⟩

theorem halves (n : ℕ) : ∃ k : ℤ, ((group n 2).card:ℤ) = 2*k := by
  obtain ⟨m, h|h⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  · rw [group_card,h, show 2*m*(2*m) = 4*(m*m) by ring]
    exact ⟨(m*m:ℕ),by omega⟩
  rw [group_card,h,show (2*m+1)*(2*m+1) = 4*(m*m+m)+1 by ring]
  exact ⟨(m*m+m:ℕ),by omega⟩

theorem remainder (q : Board n) : 2 ∣ (siteScore q:ℤ) - term q 2 := by
  have select : (∑ d ∈ range (n*n+1), if d = 2 then term q d else 0) = term q 2 := by
    rw [sum_ite_eq']
    split
    · rfl
    rename_i miss
    have zero : group n 2 = ∅ := card_eq_zero.mp (by
      rw [group_card]; rw [mem_range] at miss; omega)
    simp [term,sq,first,second,zero]
  have sub : 2 ∣ (∑ d ∈ range (n*n+1), (d.totient:ℤ) * term q d) -
      (∑ d ∈ range (n*n+1), if d = 2 then term q d else 0) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro d _
    by_cases hd : 2 < d
    · rw [if_neg (ne_of_gt hd),sub_zero]
      obtain ⟨k,h⟩ := Nat.totient_even hd
      rw [h,Nat.cast_add,← two_mul,mul_assoc]
      exact dvd_mul_right _ _
    interval_cases d
    · simp
    · simpa using baseline q
    · simp
  rwa [select,← expansion] at sub

theorem neighbors (x : ℤ) : 2 ∣ x^2 + x := by
  obtain ⟨k,h|h⟩ : ∃ k, x = 2*k ∨ x = 2*k+1 := ⟨x/2,by omega⟩
  · exact ⟨2*k*k+k,by rw [h];ring⟩
  exact ⟨2*k*k+3*k+1,by rw [h];ring⟩

/-- Count the even labels on odd coordinate sums, modulo two. -/
theorem parity (q : Board n) :
    (siteScore q:ℤ) ≡ first q 2 + second q 2 [ZMOD 2] := by
  obtain ⟨k,e⟩ := halves n
  obtain ⟨j,f⟩ := remainder q
  obtain ⟨u,a⟩ := neighbors (first q 2)
  obtain ⟨v,b⟩ := neighbors (second q 2)
  unfold term at f
  rw [e] at f
  exact Int.modEq_iff_dvd.mpr ⟨u+v-j-k*sq q 2,by linarith⟩

def dark (s : Cell n) := (s.1.val+s.2.val)%2=1
instance (s : Cell n) : Decidable (dark s) := by unfold dark;infer_instance

theorem black_even (q : Board n) :
    (siteScore q:ℤ) ≡ (((group n 2).filter (fun i => dark (q i))).card:ℤ) [ZMOD 2] := by
  refine (parity q).trans ?_
  have eq : (((group n 2).filter (fun i => dark (q i))).card:ℤ) =
      ∑ i ∈ group n 2, if dark (q i) then (1:ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq,first,second,← sum_add_distrib,Int.modEq_iff_dvd,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  by_cases u : dark (q i)
  · rw [if_pos u]; unfold dark at u; omega
  rw [if_neg u];unfold dark at u;omega

theorem shifts (q : Board n) (k : ℤ) (e : ((group n 2).card : ℤ) = 2*k) :
    (∑ i ∈ group n 2, coord n (q i).1) = 2 * (first q 2 + k*(1-n)) ∧
    (∑ i ∈ group n 2, coord n (q i).2) = 2 * (second q 2 + k*(1-n)) := by
  constructor <;>
    simp only [coord,first,second,sum_sub_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,← mul_sum,e] <;> ring

theorem multiple_eight (q : Board n) :
    8 ∣ 4*(siteScore q:ℤ) + penalty n q 2 := by
  obtain ⟨k,e⟩ := halves n
  obtain ⟨j,h⟩ := remainder q
  unfold term at h
  by_cases live : 1 < n*n/2
  · obtain ⟨x,y⟩ := shifts q k e
    rw [penalty,if_pos live,x,y,show Nat.totient 2 = 1 from by decide]
    rw [e] at h
    refine ⟨j + k * sq q 2 + k*(1-n)*(first q 2 + second q 2) + (k*(1-n))^2,?_⟩
    push_cast
    linear_combination 4*h
  have card : (group n 2).card ≤ 1 := by rw [group_card];omega
  have zero : group n 2 = ∅ := card_eq_zero.mp (by omega)
  simp only [zero,card_empty,Nat.cast_zero,zero_mul,first,second,sum_empty] at h
  rw [penalty,if_neg live]
  exact ⟨j,by linarith⟩

end DelacorteRadialBound.Checkerboard
#print axioms DelacorteRadialBound.Checkerboard.expansion
#print axioms DelacorteRadialBound.Checkerboard.parity
#print axioms DelacorteRadialBound.Checkerboard.multiple_eight
#print axioms DelacorteRadialBound.Checkerboard.black_even
