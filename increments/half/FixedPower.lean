import PowerBarrier

/-! Binary powering with integer endpoints. Each pair encloses D times
the desired real power. The recursion uses at most one new floor per side
at each binary digit. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {D p q : ℕ}

def bounds (D p q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => if n=0 then (D,D) else (0,D)
  | t+1,n =>
    let b := bounds D p q t (n/2)
    let f := if n%2=0 then q else p
    (b.1*b.1*f/(q*D),b.2*b.2*f/(q*D)+1)

lemma round_out {a b c : ℕ} {x : ℝ} (hb : 0<b) (ha : (a:ℝ)≤b*x)
    (hc : (b:ℝ)*x≤c) : ((a/b:ℕ):ℝ)≤x ∧ x≤((c/b+1:ℕ):ℝ) := by
  have ha' : ((a/b:ℕ):ℝ)*b≤a := by exact_mod_cast Nat.div_mul_le_self a b
  have hc' : (c:ℝ) < ((c/b+1:ℕ):ℝ)*b := by
    have h0 := Nat.mod_add_div c b
    have h1 := Nat.mod_lt c hb
    exact_mod_cast (show c<(c/b+1)*b by rw [add_mul,one_mul,mul_comm (c/b) b];omega)
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  rw [mul_comm (b:ℝ) x] at ha hc
  exact ⟨le_of_mul_le_mul_right (ha'.trans ha) hb',le_of_mul_le_mul_right
    (hc.trans hc'.le) hb'⟩

lemma digit (hq : 0<q) (p n : ℕ) :
    ((p:ℝ)/q)^n=((p:ℝ)/q)^(n/2) * ((p:ℝ)/q)^(n/2) *
      ((if n%2=0 then q else p : ℕ):ℝ)/q := by
  by_cases h : n%2=0
  · rw [if_pos h,← pow_add,show n/2+n/2=n by omega,mul_div_cancel_right₀ _ (by positivity)]
  rw [if_neg h,← pow_add,mul_div_assoc,← pow_succ,show n/2+n/2+1=n by omega]

theorem bounds_sound (hD : 0<D) (hq : 0<q) (hp : p≤q) (t n : ℕ) :
    ((bounds D p q t n).1:ℝ)≤D*((p:ℝ)/q)^n ∧
      (D:ℝ)*((p:ℝ)/q)^n≤(bounds D p q t n).2 := by
  induction t generalizing n with
  | zero =>
    rw [bounds]
    split
    · rename_i h
      simp [h]
    simp only [Nat.cast_zero]
    refine ⟨by positivity,?_⟩
    have ht : (p:ℝ)/q≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ht)
  | succ t ih =>
    let b := bounds D p q t (n/2)
    let f := if n%2=0 then q else p
    let x := ((p:ℝ)/q)^(n/2)
    have hb : (b.1:ℝ)≤D*x ∧ (D:ℝ)*x≤b.2 := ih _
    have he : ((q*D:ℕ):ℝ)*(D*((p:ℝ)/q)^n)=(D*x)*(D*x)*f := by
      rw [digit hq p n]
      unfold f x
      push_cast
      field_simp
    rw [bounds]
    apply round_out (b:=q*D) (by positivity)
    · rw [he]
      simp only [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_self_le_mul_self (by positivity) hb.1) (Nat.cast_nonneg f)
    rw [he]
    simp only [Nat.cast_mul]
    have hx : 0≤x := by unfold x;positivity
    exact mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by positivity) hb.2) (Nat.cast_nonneg f)

#print axioms bounds_sound
end OMA.S_half_connected_spanning_subgraphs.PowerTable
