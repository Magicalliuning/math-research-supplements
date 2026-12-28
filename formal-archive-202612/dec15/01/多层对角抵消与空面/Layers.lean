import Mathlib

namespace E86Layers

theorem corner_test :
    (1:ℝ)*1+(-1)*(-1)=2 ∧ (1:ℝ)*(-1)+1*(-1) = -2 ∧
      ((1:ℝ)+(-1))*(1+(-1))=0 := by norm_num

theorem same_side_failure :
    ((1:ℝ)*1+1*(-1))/2=0 ∧ ((-1:ℝ)*(-1)+(-1)*(-1))/2=1 ∧
      ((1:ℝ)+(-1))*(1+(-1))=0 := by norm_num

theorem sign_alt (a b : ℝ) (h : a+b ≤ 0 ∨ a ≤ b) : a ≤ |b| := by
  rcases h with h|h
  · linarith [neg_le_abs b]
  exact h.trans (le_abs_self _)

theorem abs_increase (a b c d u v : ℝ) :
    (a+b-2*|u|)+(c+d-2*|v|)+2*(|u|-c)+2*(|v|-a)=(b-a)+(d-c) := by ring

theorem alignment (s t p q x y h : ℝ) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (hp : p=1 ∨ p= -1) (hq : q=1 ∨ q= -1)
    (hh : 0 < h) (he : s*t=p*q)
    (hc : 0 < s*p*h+t*q*h → s*y=p*y → t*x=q*x →
        s*y+p*y+t*x+q*x ≤ 0) :
    (s*y+t*x)+(p*y+q*x) ≤ 0 := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    norm_num at * <;> first | linarith | (have := hc (by linarith); linarith)

theorem calcLayer (v u a b t : ℝ) :
    v + b + 2*t = (u+a+2*t)+(v-u)-(a-b) := by ring

theorem stepVariance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v z : H) (hz : ‖z‖=1) :
    (inner ℝ u z + inner ℝ v z)^2 ≤ ‖u‖^2 + ‖v‖^2 + 2 * inner ℝ u v := by
  rw [← inner_add_left, add_right_comm (‖u‖^2) (‖v‖^2), ← norm_add_sq_real]
  have h := abs_real_inner_le_norm (u+v) z
  rw [hz, mul_one] at h
  exact (sq_le_sq.mpr (h.trans (le_abs_self _)))

theorem consecutive (k : ℕ) (e : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, (e (i+1)-e i)=e k-e 0 := Finset.sum_range_sub e k

theorem bridge (k b u v δ : ℝ)
    (hk : 4*b^2+u-v ≤ 4*k+4*δ) :
    b^2+(u-v)/4 ≤ k+δ := by linarith

theorem endpoint_sum (k : ℕ) (e p b : ℕ → ℝ) (δ : ℝ)
    (he : ∀ i, |e i| ≤ 1)
    (hs : ∀ i < k, (b i)^2+(e (i+1)-e i)/4 ≤ p i+δ) :
    (∑ i ∈ Finset.range k, (b i)^2) - 1/2 - k*δ ≤
        ∑ i ∈ Finset.range k, p i := by
  have h := Finset.sum_le_sum (s := Finset.range k)
      (fun i hi => hs i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, consecutive,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith [(abs_le.mp (he k)).1,(abs_le.mp (he 0)).2]

theorem lose_zero (a b : ℝ) (hb : b ≤ 1) (ha : -1 ≤ a) :
    (a+1)*b ≤ a+1 := by nlinarith

theorem lose_one (a b : ℝ) (hb : b ≤ 1) (ha : -1 ≤ a) :
    (a+1)*(b+1) ≤ 2*(a+1) := by nlinarith

theorem lose_other (a b : ℝ) (ha : a ≤ 1) (hb : -1 ≤ b) :
    a*(b+1) ≤ b+1 := by nlinarith

theorem interpolate (k a b u v η : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h₀ : k ≤ 0 ∨ u=1 ∨ v=1)
    (h₁ : u=0 ∨ k+b ≤ η) (h₂ : v=0 ∨ k+a ≤ η)
    (h₃ : u=0 ∨ v=0 ∨ k+b+a+1 ≤ 2*η) :
    k ≤ -u*b-v*a-u*v+η*(u+v) := by
  have h00 : (1-u)*(1-v)*k ≤ 0 := by
    rcases h₀ with h|h|h
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) h
    · simp [h]
    · simp [h]
  have h10 : u*(1-v)*(k+b-η) ≤ 0 := by
    rcases h₁ with h|h
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu (by linarith)) (by linarith)
  have h01 : (1-u)*v*(k+a-η) ≤ 0 := by
    rcases h₂ with h|h
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hv) (by linarith)
  have h11 : u*v*(k+b+a+1-2*η) ≤ 0 := by
    rcases h₃ with h|h|h
    · simp [h]
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv) (by linarith)
  linarith only [h00,h10,h01,h11]

theorem balanced_rows (α β : ℝ) (ha : 0 ≤ α) (hb : α ≤ β) (h : 0 < β) :
    0 ≤ α/β ∧ α/β ≤ 1 ∧ β*(α/β) = α := by
  exact ⟨div_nonneg ha h.le, (div_le_one h).mpr hb, mul_div_cancel₀ _ h.ne'⟩

theorem sign_bounds (k x y η d : ℝ) (hu : k ≤ -2*x*y-x*x+2*η*x+d) :
    (x+y)^2 ≤ (y^2-k)+2*η*x+d := by nlinarith

theorem averaged_lower {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (he : ∑ i, p i = 1) :
    (∑ i, p i*f i)^2 ≤ ∑ i, p i*(f i)^2 := by
  let t := ∑ i, p i*f i
  have h : 0 ≤ ∑ i, p i*(f i)^2-2*t*(∑ i, p i*f i)+t^2*(∑ i, p i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg (fun i _ => by nlinarith [mul_nonneg (hp i) (sq_nonneg (f i-t))])
  rw [he] at h
  unfold t at h
  linarith

theorem net_budget (b l η d : ℝ) (hd : 0 ≤ d)
    (h : (b+l)^2 ≤ 2*η*l+d^2) (hl : 0 ≤ l) (he : 0 ≤ η) :
    b ≤ η/2+d := by
  by_contra! hn
  have hlt : (η/2+d+l)^2 < (b+l)^2 := by
    apply sq_lt_sq'
    · linarith
    · linarith
  nlinarith [sq_nonneg (l-η/2),mul_nonneg hd hl,mul_nonneg hd he]

theorem propagate (δ η p : ℝ) (h : 1/2+δ ≤ p) (he : η < 4*δ) :
    η/2 < 2*p-1 := by linarith

theorem eps_limit (m t : ℝ) (h : ∀ d : ℝ, 0 < d → m ≤ t+d) :
    m ≤ t := by
  by_contra! hn
  linarith [h ((m-t)/2) (by linarith)]

theorem cost_price (m b l A γ : ℝ)
    (ha : 0 ≤ A) (hg : 0 < γ) (hl : l ≤ b) (hu : b ≤ l+γ) :
    m-γ-(1+A/γ)*|m-b| ≤ l-A*(if m < l-γ then 1 else 0) := by
  have hp : 0 ≤ A/γ := div_nonneg ha hg.le
  have hh : A/γ*γ=A := div_mul_cancel₀ _ hg.ne'
  split
  · rename_i h
    have hb : γ ≤ |m-b| := by linarith [neg_le_abs (m-b)]
    nlinarith [mul_le_mul_of_nonneg_left hb hp]
  · nlinarith [mul_nonneg hp (abs_nonneg (m-b)),le_abs_self (m-b)]

theorem shift_control (w f : ℕ → ℝ) (k l : ℕ)
    (hf : ∀ i, |f i| ≤ 1) :
    |∑ i ∈ Finset.Ico k l, (w (i+1)-w i)*f i| ≤
      ∑ i ∈ Finset.Ico k l, |w (i+1)-w i| := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hf i) (abs_nonneg (w (i+1)-w i)))

end E86Layers

#print axioms E86Layers.corner_test
#print axioms E86Layers.same_side_failure
#print axioms E86Layers.sign_alt
#print axioms E86Layers.abs_increase
#print axioms E86Layers.alignment
#print axioms E86Layers.calcLayer
#print axioms E86Layers.stepVariance
#print axioms E86Layers.consecutive
#print axioms E86Layers.bridge
#print axioms E86Layers.endpoint_sum
#print axioms E86Layers.lose_zero
#print axioms E86Layers.lose_one
#print axioms E86Layers.lose_other
#print axioms E86Layers.interpolate
#print axioms E86Layers.balanced_rows
#print axioms E86Layers.sign_bounds
#print axioms E86Layers.averaged_lower
#print axioms E86Layers.net_budget
#print axioms E86Layers.propagate
#print axioms E86Layers.eps_limit
#print axioms E86Layers.cost_price
#print axioms E86Layers.shift_control
