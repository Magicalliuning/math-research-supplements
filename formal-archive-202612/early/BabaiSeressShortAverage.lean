import BabaiSeressDiameterTransfer

/-!
# 用同一个短词把两个集合的交集降到均值

设 `m` 个点上的传递作用可用代价至多 `D` 的词把任意单点搬到任意单点。
对两个给定子集 `A,B`，存在一个代价至多 `2*m^3*D` 的词 `g`，使
`m * |{x ∈ A : g x ∈ B}| ≤ |A|*|B|`。

证明迭代平均零和函数。每一步选一个非正点 `y`，对每个 `z` 选一个把 `z` 搬到
`y` 的词。对这 `m` 个词取平均时，每个输入位置至少有一项非正。对所有输入的求和
用的是同一份平均，因此最后可以抽出单个词。代价允许取自一个更大的群的词度量。
-/

namespace BabaiSeressShortAverage

open Finset

variable {G X : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X]
variable {W : ℕ → G → Prop} {D : ℕ}

private theorem descend (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ x y : X, ∃ g, W D g ∧ g • x = y) (A : Finset X)
    (e : ℚ) (he : 0 ≤ e) (t : ℕ) (f : X → ℚ) (zero : ∑ x, f x = 0)
    (cap : ∀ x, f x ≤ ((Fintype.card X : ℚ) + t) * e) :
    ∃ g, W (D*t) g ∧ ∑ x ∈ A, f (g • x) ≤ A.card * ((Fintype.card X : ℚ)*e) := by
  classical
  let m : ℚ := Fintype.card X
  have hm : 0 < m := by dsimp [m]; positivity
  induction t generalizing f with
  | zero =>
    refine ⟨1, by simpa using one, ?_⟩
    simpa using sum_le_sum (s := A) (fun x _ => cap x)
  | succ t ih =>
    obtain ⟨y, hy⟩ : ∃ y, f y ≤ 0 := by
      by_contra! h
      have pos := Finset.sum_pos (s := (univ : Finset X)) (fun x _ => h x) univ_nonempty
      linarith
    choose p cost hit using fun x => move x y
    let F (x : X) : ℚ := (∑ z, f (p z • x)) / m
    have zeroF : ∑ x, F x = 0 := by
      have hz (z : X) : ∑ x, f (p z • x) = 0 :=
        (Equiv.sum_comp (MulAction.toPerm (p z)) f).trans zero
      simp only [F, ← sum_div]
      rw [sum_comm]
      simp [hz]
    have capF (x : X) : F x ≤ ((Fintype.card X : ℚ)+t)*e := by
      apply (div_le_iff₀ hm).mpr
      let u := (m + (t+1))*e
      calc
        ∑ z, f (p z • x) = (∑ z ∈ univ.erase x, f (p z • x)) + f (p x • x) :=
          (sum_erase_add _ _ (mem_univ x)).symm
        _ ≤ (∑ _z ∈ univ.erase x, u) + 0 := add_le_add
          (sum_le_sum (fun z _ => by simpa [u, m] using cap (p z • x))) (by rwa [hit])
        _ = (m-1)*u := by
          simp [card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), m]
        _ ≤ _ := by
          change (m-1)*((m+(t+1))*e) ≤ ((m+t)*e)*m
          have : 0 ≤ (t : ℚ) * e := by positivity
          linarith only [show (m-1)*((m+(t+1))*e) = ((m+t)*e)*m - (t:ℚ)*e-e by ring,
            this, he]
    obtain ⟨g, hg, avg⟩ := ih F zeroF capF
    let b (z : X) : ℚ := ∑ x ∈ A, f (p z • (g • x))
    have mean : (∑ z, b z) / m = ∑ x ∈ A, F (g • x) := by
      dsimp [b, F]
      rw [← sum_div, sum_comm]
    obtain ⟨z, hz⟩ : ∃ z, b z ≤ (∑ z, b z) / m := by
      by_contra! h
      have strict := sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty
        (fun z _ => h z)
      simp only [sum_const, card_univ, nsmul_eq_mul] at strict
      change m * ((∑ z, b z) / m) < ∑ z, b z at strict
      rw [mul_div_cancel₀ _ hm.ne'] at strict
      exact lt_irrefl _ strict
    refine ⟨p z*g, ?_, ?_⟩
    · simpa [Nat.mul_succ, Nat.add_comm] using mul (cost z) hg
    · simpa [b, mul_smul] using hz.trans (mean ▸ avg)

theorem short_overlap [DecidableEq X] (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ x y : X, ∃ g, W D g ∧ g • x = y) (A B : Finset X) :
    ∃ g, W (D * (2 * Fintype.card X ^ 3)) g ∧
      Fintype.card X * (A.filter fun x => g • x ∈ B).card ≤ A.card * B.card := by
  classical
  let m : ℚ := Fintype.card X
  have hm : 0 < m := by dsimp [m]; positivity
  let e : ℚ := 1 / (2*m*m)
  have he : 0 ≤ e := by dsimp [e]; positivity
  let f (x : X) : ℚ := (if x ∈ B then m else 0) - B.card
  have sums (C : Finset X) (g : G) : ∑ x ∈ C, f (g • x) =
      ((C.filter fun x => g • x ∈ B).card : ℚ)*m - C.card*B.card := by
    simp [f, sum_sub_distrib, ← sum_filter, nsmul_eq_mul]
  have zero : ∑ x, f x = 0 := by
    simpa [m, mul_comm] using sums univ (1 : G)
  have cap (x : X) : f x ≤ ((Fintype.card X : ℚ) + (2 * Fintype.card X ^ 3 : ℕ))*e := by
    have hf : f x ≤ m := by dsimp [f]; split_ifs <;> dsimp [m] <;> linarith
    apply hf.trans
    push_cast
    change m ≤ (m + 2*m^3)*(1/(2*m*m))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨g, hg, h⟩ := descend one mul move A e he _ f zero cap
  refine ⟨g, hg, ?_⟩
  rw [sums] at h
  have hA : (A.card : ℚ) ≤ m := by dsimp [m]; exact_mod_cast A.card_le_univ
  have half : (m*(m*e)) = 1/2 := by dsimp [e]; field_simp
  have small : (A.card : ℚ)*(m*e) ≤ 1/2 := half ▸
    mul_le_mul_of_nonneg_right hA (mul_nonneg hm.le he)
  have gap : ((Fintype.card X * (A.filter fun x => g • x ∈ B).card : ℕ) : ℚ) <
      ((A.card*B.card+1 : ℕ) : ℚ) := by
    push_cast
    change m*_ < _
    linarith [mul_comm m ((A.filter fun x => g • x ∈ B).card : ℚ)]
  exact Nat.le_of_lt_succ (by exact_mod_cast gap)

end BabaiSeressShortAverage
