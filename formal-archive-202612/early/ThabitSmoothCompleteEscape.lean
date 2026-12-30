import ThabitSmoothOnEscapes
import ThabitProductSmooth

/-! The unrestricted existential question on the indices that escape every smaller
whole Thābit divisor and every smaller third term. -/
namespace ThabitSmoothCompleteEscape
open ArithmeticFunction
open ThabitSieveCount (DivisorHit)
open ThabitPrimeSieve (third)
open ThabitSmoothDivisorSums (Smooth)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)

structure Clear (n : ℕ) : Prop where
  linear : ∀ t, ¬DivisorHit t n
  seven : ¬7 ∣ third n
  thirdDvd : ∀ m, 0  <  m → m  <  n → ¬third m ∣ third n

private theorem third_prime {n : ℕ} (hn : 64 ≤ n) (h : Clear n) : (third n).Prime ↔ Smooth (sigma 1 (third n)) := by
  let e := 2*n-1
  have he : 0  <  e := by dsimp [e]; omega
  have odd : Odd e := Nat.odd_iff.mpr (by dsimp [e]; omega)
  change (9*2^e-1).Prime ↔ Smooth (sigma 1 (9*2^e-1))
  constructor
  · intro pr
    rw [ThabitDyadicProducts.sigma_prime pr,Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]
    exact ⟨e,2,by norm_num [Nat.mul_comm]⟩
  · intro sm; by_contra no
    rcases ThabitSmoothDescent.earlier (Or.inr ⟨rfl,odd⟩) he no sm with sev|⟨p,u,t,pr,dv,proper,coef,sh,bound⟩
    · exact h.seven sev
    rcases coef with rfl|⟨rfl,_⟩
    · simp only [if_true] at bound
      have pos : 0  <  t := by
        by_contra! z; have t0 : t=0 := by omega
        rw [t0,pow_zero,mul_one] at sh
        have even := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) 9
        have p2 : p=2 := by omega
        rw [p2] at dv; have ep := Nat.two_pow_pos e; omega
      have small : t+1  <  n := by
        by_contra! le
        have t25 : 25 ≤ t := by omega
        have mul := Nat.mul_le_mul_right t t25
        dsimp [e] at bound
        nlinarith only [le,bound,mul,hn,t25,Nat.sub_le (2*n) 1]
      apply h.linear t ⟨pos,small,Or.inr (Or.inr ?_)⟩
      change 3*2^t-1 ∣ 9*2^e-1
      rwa [show 3*2^t-1=p by omega]
    · have ot : Odd t := by
        by_contra z
        obtain ⟨j,hj⟩ := (Nat.not_odd_iff_even.mp z)
        have ex : t=2*j := by omega
        let b := 3*2^j
        have bp : 3 ≤ b := by dsimp [b]; have := Nat.two_pow_pos j; omega
        have eq : p+1=b*b := by rw [sh,ex,Nat.mul_comm 2 j,pow_mul]; dsimp [b]; ring
        have fac : p=(b-1)*(b+1) := by
          have plus := Nat.sub_add_cancel (show 1 ≤ b by omega)
          nlinarith only [eq,congrArg (fun x : ℕ => x*(b+1)) plus,plus]
        have dv1 : b-1 ∣ p := by rw [fac]; exact dvd_mul_right ..
        rcases (Nat.dvd_prime pr).mp dv1 with unit|same
        · omega
        · have bb := Nat.mul_lt_mul_of_pos_left (show 1  <  b+1 by omega) (show 0  <  b-1 by omega)
          omega
      let m := (t+1)/2
      have mt : 2*m-1=t := by dsimp [m]; have := Nat.odd_iff.mp ot; omega
      have mp : 0  <  m := by dsimp [m]; have := Nat.odd_iff.mp ot; omega
      have pm : p=third m := by change p=9*2^(2*m-1)-1; rw [mt]; omega
      have less : m  <  n := by
        by_contra! le
        have ee : e ≤ 2*m-1 := by dsimp [e]; omega
        have mono := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0  <  (2:ℕ)) ee)
        change p=9*2^(2*m-1)-1 at pm
        omega
      exact h.thirdDvd m mp less (pm ▸ dv)

theorem pointwise {n : ℕ} (hn : 64 ≤ n) (clear : Clear n) : Triple n ↔ Smooth (sigma 1 (product n)) := by
  have ⟨p,q⟩ := ThabitSmoothOnEscapes.pointwise hn clear.linear
  exact ThabitProductSmooth.criterion (by omega) p q (third_prime hn clear)

private theorem no_div {p q : ℕ} (prime : q.Prime) (one : 1 < p) (lt : p < q) : ¬p∣q := by
  intro d; rcases (Nat.dvd_prime prime).mp d with h|h <;> omega

theorem clear_of_triple {n : ℕ} (hn : 7 < n) (all : Triple n) : Clear n := by
  have pos (m : ℕ) := Nat.two_pow_pos m
  refine ⟨?_,?_,?_⟩
  · rintro t ⟨ht,lt,v|v|v⟩
    · apply no_div all.1 (p:=ThabitNumber.thabitNumber t) ?_ ?_ v
      · unfold ThabitNumber.thabitNumber; have := pos t; omega
      · unfold ThabitNumber.thabitNumber
        have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show t < n-1 by omega); omega
    · apply no_div all.2.1 (p:=ThabitNumber.thabitNumber t) ?_ ?_ v
      · unfold ThabitNumber.thabitNumber; have := pos t; omega
      · unfold ThabitNumber.thabitNumber
        have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show t < n by omega); omega
    · apply no_div all.2.2 (p:=ThabitNumber.thabitNumber t) ?_ ?_ v
      · unfold ThabitNumber.thabitNumber; have := pos t; omega
      · unfold ThabitNumber.thabitNumber
        have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show t < 2*n-1 by omega); omega
  · exact no_div all.2.2 (by decide) (by dsimp [third]; have := pos (2*n-1); omega)
  · intro m hm lt
    apply no_div all.2.2
    · dsimp [third]; have := pos (2*m-1); omega
    · unfold third; have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 2*m-1 < 2*n-1 by omega); omega

theorem existence_iff : (∃ n>7, Triple n) ↔ ∃ n>159039, Clear n ∧ Smooth (sigma 1 (product n)) := by
  constructor
  · rintro ⟨n,lo,hit⟩
    have hi := ThabitPrefix159039.witness_gt_159039 lo hit
    have c := clear_of_triple lo hit
    exact ⟨n,hi,c,(pointwise (by omega) c).mp hit⟩
  · rintro ⟨n,hi,c,s⟩
    exact ⟨n,by omega,(pointwise (by omega) c).mpr s⟩

#print axioms existence_iff
#print axioms clear_of_triple
#print axioms pointwise
end ThabitSmoothCompleteEscape
