import Mathlib

namespace E86Cover
open Finset

variable {α : Type*}

theorem lower_transport (U V : ℕ → α → α) (m : ℕ)
    (h : ∀ i j, i < m → j < m → ∀ z, U j (V i z) = U (i+1) (V j z))
    (hv : ∀ i, i < m → Function.Surjective (V i)) (r : ℕ) (hr : r ≤ m) :
    U r = U 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : r < m := by omega
    rw [← ih (by omega)]
    funext x
    obtain ⟨z,rfl⟩ := hv r hlt x
    exact (h r r hlt hlt z).symm

theorem upper_transport (U V : ℕ → α → α) (m : ℕ)
    (h : ∀ i j, i < m → j < m → ∀ z, U j (V i z) = U (i+1) (V j z))
    (hu : Function.Injective (U 0))
    (hv : ∀ i, i < m → Function.Surjective (V i))
    (i j : ℕ) (hi : i < m) (hj : j < m) : V i = V j := by
  funext z
  apply hu
  have g := h i j hi hj z
  rw [lower_transport U V m h hv j hj.le,
      lower_transport U V m h hv (i+1) (by omega)] at g
  exact g

theorem chain_transport (U V : ℕ → α → α) (m : ℕ) (S W : Set α)
    (h : ∀ i j, i < m → j < m → ∀ z ∈ S, U j (V i z) = U (i+1) (V j z))
    (hv : ∀ i, i < m → ∀ x ∈ W, ∃ z ∈ S, V i z = x)
    (r : ℕ) (hr : r ≤ m) : ∀ x ∈ W, U r x = U 0 x := by
  intro x hx
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨z,hz,hx'⟩ := hv r (by omega) x hx
    have he := h r r (by omega) (by omega) z hz
    rw [hx'] at he
    exact he.symm.trans (ih (by omega))

theorem middle_support (U V : ℕ → α → α) (m : ℕ) (S W : Set α)
    (h : ∀ i j, i < m → j < m → ∀ z ∈ S, U j (V i z) = U (i+1) (V j z))
    (hu : Function.Injective (U 0))
    (hv : ∀ i, i < m → ∀ x ∈ W, ∃ z ∈ S, V i z = x)
    (hw : ∀ i, i < m → ∀ z ∈ S, V i z ∈ W) (i j : ℕ)
    (hi : i < m) (hj : j < m) (z : α) (hz : z ∈ S) : V i z = V j z := by
  apply hu
  have g := h i j hi hj z hz
  rw [chain_transport U V m S W h hv j hj.le _ (hw i hi z hz),
      chain_transport U V m S W h hv (i+1) (by omega) _ (hw j hj z hz)] at g
  exact g

theorem transport_score [Fintype α] (σ : Equiv.Perm α) (w w' f : α → ℝ)
    (h : ∀ z, w' (σ z) = w z) :
    ∑ z, w z * f (σ z) = ∑ x, w' x*f x := by
  simpa only [h] using Equiv.sum_comp σ (fun x => w' x*f x)

theorem mixture_fee (w L h : α → ℝ) (S : Finset α)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hf : ∀ z ∈ S, L z ≤ h z) :
    ∑ z ∈ S, w z * L z ≤ ∑ z ∈ S, w z * h z :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hf z hz) (hw z hz)

theorem max_fee (a b c e : ℝ) (he : 0 ≤ e) (ha : a ≤ e) (hb : b ≤ e) :
    min (max 0 (max a b)) c ≤ e :=
  le_trans (min_le_left _ _) (max_le he (max_le ha hb))

theorem sum_fee (m : ℕ) (h : ℝ) (L : ℕ → ℕ → ℝ)
    (g : ∀ i ∈ range m, ∀ j ∈ range m, L i j ≤ 4*h) :
    ∑ i ∈ range m, ∑ j ∈ range m, L i j ≤ 4*(m:ℝ)^2*h := by
  calc
    _ ≤ ∑ _i ∈ range m, ∑ _j ∈ range m, 4*h :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => g i hi j hj
    _ = _ := by simp; ring

theorem selected_atom (w f : α → ℝ) (S : Finset α) (c : ℝ)
    (h : ∑ z ∈ S, w z*f z > c)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hs : ∑ z ∈ S, w z = 1) :
    ∃ z ∈ S, 0 < w z ∧ c < f z := by
  by_contra! hn
  have g : ∑ z ∈ S, w z * f z ≤ ∑ z ∈ S, w z * c := by
    apply sum_le_sum
    intro z hz
    rcases (hw z hz).eq_or_lt with he | hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hn z hz hp) hp.le
  rw [← sum_mul, hs, one_mul] at g
  exact h.not_ge g

theorem limit_mass (p a b m : ℝ) (h : p=a+b) (ha : a ≤ 0) (hb : b ≤ 1-m) :
    p ≤ 1-m := by linarith

theorem extremal_split (p x y m : ℝ) (hp : 0 < p) (hm : 0 ≤ m) (h : m ≤ 1)
    (hx : x ≤ 0) (hy : y ≤ p) (he : p=m*x+(1-m)*y) : m=0 := by
  by_contra hn
  have ht := mul_pos hp (lt_of_le_of_ne hm (Ne.symm hn))
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hx,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h)]

theorem fair_sign (a b w : ℝ) (h : w^2=1) : (w*a)*(w*b)=a*b := by
  calc
    _ = w^2*(a*b) := by ring
    _ = _ := by rw [h,one_mul]

theorem chart_derivative (z z' : ℝ) (hz : z^2=1) : z*(z*z')=z' := by
  rw [← mul_assoc, ← sq,hz,one_mul]

theorem pair_info (n : ℕ) (h : ℕ → ℝ) (c : ℝ)
    (g : ∀ i < n/2, c ≤ h i) :
    ((n/2:ℕ):ℝ)*c ≤ ∑ i ∈ range (n/2), h i := by
  simpa using (sum_le_sum (s:=range (n/2)) (f:=fun _ => c) (g:=h)
    (fun i hi => g i (mem_range.mp hi)))

end E86Cover

#print axioms E86Cover.lower_transport
#print axioms E86Cover.upper_transport
#print axioms E86Cover.chain_transport
#print axioms E86Cover.middle_support
#print axioms E86Cover.transport_score
#print axioms E86Cover.mixture_fee
#print axioms E86Cover.max_fee
#print axioms E86Cover.sum_fee
#print axioms E86Cover.selected_atom
#print axioms E86Cover.limit_mass
#print axioms E86Cover.extremal_split
#print axioms E86Cover.fair_sign
#print axioms E86Cover.chart_derivative
#print axioms E86Cover.pair_info
