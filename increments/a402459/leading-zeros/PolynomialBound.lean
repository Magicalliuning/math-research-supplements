import LeadingZeros

namespace PrefixSquare

def scaleDegree (r : ℕ) := 3*2^r

def scaleConst : ℕ → ℕ
  | 0 => 11
  | r+1 => 2*scaleConst r*(6*4^r+3)^(scaleDegree r)+1

theorem cap_poly (r d : ℕ) :
    cap r d ≤ scaleConst r * (d+1)^scaleDegree r := by
  induction r generalizing d with
  | zero =>
    rw [cap,scaleConst,show scaleDegree 0=3 by rfl]
    linarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]
  | succ r ih =>
    have h1 : inflate r d+1 ≤ (6*4^r+3)*(d+1)^2 := by
      unfold inflate
      linarith only [show 0 < (d+1)^2 by positivity]
    have h2 := Nat.pow_le_pow_left h1 (scaleDegree r)
    rw [mul_pow,←pow_mul] at h2
    have h3 := (ih _).trans (Nat.mul_le_mul_left (scaleConst r) h2)
    have h4 : 0<(d+1)^(2*scaleDegree r) := by positivity
    rw [cap,scaleConst,show scaleDegree (r+1) = 2*scaleDegree r by
      unfold scaleDegree; rw [pow_succ]; ring]
    linarith only [h3,h4]

def stepConst : ℕ → ℕ
  | 0 => 1
  | j+1 => (2^(exponent j+1))^2 + (stepConst j)^2

theorem budget_poly (j w : ℕ) :
    budget j w ≤ stepConst j * (w+1)^(2^j) := by
  induction j with
  | zero => simp [budget,stepConst]
  | succ j ih =>
    have h1 := Nat.pow_le_pow_left ih 2
    rw [mul_pow,←pow_mul,←pow_succ] at h1
    have h2 : w ≤ (w+1)^(2^(j+1)) := by
      have h3 : 0 < (2:ℕ)^(j+1) := by positivity
      have h4 := Nat.pow_le_pow_right (by omega : 0<w+1) (show 1≤2^(j+1) from h3)
      rw [pow_one] at h4
      omega
    rw [budget,stepConst]
    linarith only [h1,Nat.mul_le_mul_right ((2^(exponent j+1))^2) h2]

def degree (j : ℕ) := 2^j * scaleDegree (exponent j)

def coeff (j : ℕ) :=
  scaleConst (exponent j) * (stepConst j + 2*2^(exponent j+1)+1)^scaleDegree (exponent j)

theorem limit_poly (j w : ℕ) : limit j w ≤ coeff j * (w+1)^degree j := by
  have h0 : 0 < (w+1)^(2^j) := by positivity
  have h1 : budget j w + 2*2^(exponent j+1)+1 ≤
      (stepConst j + 2*2^(exponent j+1)+1)*(w+1)^(2^j) := by
    linarith only [budget_poly j w,h0,Nat.mul_le_mul_left (2*2^(exponent j+1))
      (show 1≤(w+1)^(2^j) from h0)]
  have h2 := Nat.pow_le_pow_left h1 (scaleDegree (exponent j))
  rw [mul_pow,←pow_mul] at h2
  unfold limit coeff degree
  rw [mul_assoc]
  exact (cap_poly _ _).trans (Nat.mul_le_mul_left _ h2)

theorem leading_poly {n y j b : ℕ} (lo mid : List ℕ)
    (hn : 0<n) (hl : lo.length=n) (hh : mid.length+b=n)
    (hb : ∀ x ∈ lo++(mid++List.replicate b 1), x≤1)
    (hy : Nat.ofDigits 3 ((lo++(mid++List.replicate b 1)).map (·+1))=y^2)
    (hfrac : n≤b*(j+2)) :
    n ≤ coeff j * (mid.count 0 + 1)^degree j :=
  (leading lo mid hn hl hh hb hy hfrac le_rfl).trans (limit_poly j _)

end PrefixSquare
