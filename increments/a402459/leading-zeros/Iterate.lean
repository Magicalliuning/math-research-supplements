import Scaling

namespace PrefixSquare

def exponent : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*exponent j+2

def budget : ℕ → ℕ → ℕ
  | 0,w => w
  | j+1,w => w*(2^(exponent j+1))^2 + (budget j w)^2

/-- Bounds on the complement A of the high half and on the root displacement u. -/
structure Frame (T A u : ℕ) : Prop where
  pos : 0<T
  narrow : 2*u≤T
  lo : A*T+u^2≤2*T*u
  hi : 2*T*u≤(A+1)*T+u^2

/-- Approximate u by P/D from below. The second inequality bounds the error
without divisions. -/
structure Approx (T u j D P : ℕ) : Prop where
  below : P≤D*u
  close : D*u*T^(j+1) ≤ (P+D)*T^(j+1) + D*u^(j+2)

theorem Frame.start {T A u : ℕ} (h : Frame T A u) : Approx T u 0 2 A := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ h.pos
    linarith only [h.lo,Nat.zero_le (u^2)]
  · simp only [pow_one, Nat.zero_add]
    linarith only [h.hi,Nat.zero_le T,Nat.zero_le (u^2)]

theorem Frame.next {T A u j D P : ℕ} (h : Frame T A u) (ha : Approx T u j D P) :
    Approx T u (j+1) (2*T*D^2) (A*T*D^2+P^2) := by
  constructor
  · linarith only [Nat.mul_le_mul_right (D^2) h.lo,Nat.pow_le_pow_left ha.below 2]
  · let W := T^(j+1)
    have h1 : D^2*u^2+P^2 ≥ 2*D*u*P := by
      nlinarith only [sq_nonneg ((D:ℤ)*u-P)]
    have h2 := Nat.mul_le_mul_right W h1
    have h3 := Nat.mul_le_mul_right (2*D*u) ha.close
    have h4 := Nat.mul_le_mul_right (D^2*W) h.hi
    have h5 := Nat.mul_le_mul_right (D^2*W) h.narrow
    rw [show j+1+2=j+2+1 by omega, pow_succ u (j+2),pow_succ T (j+1)]
    change 2*T*D^2*u*(W*T) ≤ (A*T*D^2+P^2+2*T*D^2)*(W*T)+2*T*D^2*(u^(j+2)*u)
    change D*u*W*(2*D*u) ≤ ((P+D)*W+D*u^(j+2))*(2*D*u) at h3
    have h6 : 2*D^2*u*T*W ≤ (A*T*D^2+P^2+2*T*D^2)*W+2*D^2*u*u^(j+2) := by
      linarith only [h2,h3,h4,h5]
    linarith only [Nat.mul_le_mul_right T h6]

theorem approximate {T A u w : ℕ} (h : Frame T A u)
    (hw : ∀ n, ds n A ≤ w) (power : ∃ t : ℕ, T=3^t) (j : ℕ) :
    ∃ s P : ℕ, Approx T u j (3^s * 2^(exponent j+1)) P ∧
      (∀ n, ds n P ≤ budget j w) := by
  induction j with
  | zero =>
    refine ⟨0,A,?_,hw⟩
    simpa [exponent] using h.start
  | succ j ih =>
    obtain ⟨s,P,ha,hp⟩ := ih
    · let D := 3^s * 2^(exponent j+1)
      obtain ⟨t,ht⟩ := power
      refine ⟨t+2*s,A*T*D^2+P^2,?_,?_⟩
      · have he : 3^(t+2*s)*2^(exponent (j+1)+1) = 2*T*D^2 := by
          rw [ht,pow_add,exponent,show 2*exponent j+2+1=1+(exponent j+1)*2 by omega,
            pow_add 2 1,pow_mul 2,mul_comm 2 s,pow_mul 3 s]
          unfold D
          ring
        rw [he]
        exact h.next ha
      · intro n
        have hd : ds n D ≤ 2^(exponent j+1) := (move s n _).trans (small _ _)
        have hc : ds n (A*T*D^2) ≤ w*(2^(exponent j+1))^2 := by
          rw [ht,show A*3^t*D^2=3^t*(A*(D*D)) by ring]
          refine (move _ _ _).trans ((mult _ _ _).trans (Nat.mul_le_mul (hw n) ?_))
          rw [sq (2^(exponent j+1))]
          exact (mult _ _ _).trans (Nat.mul_le_mul hd hd)
        have hpp : ds n (P^2) ≤ (budget j w)^2 := by
          rw [sq,sq]
          exact (mult _ _ _).trans (Nat.mul_le_mul (hp n) (hp n))
        exact (add _ _ _).trans (Nat.add_le_add hc hpp)


end PrefixSquare
