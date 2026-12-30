import PackingCriterion

/-! Every successful table gives one finite sample space, with the
same empirical histogram in all n positions. -/
noncomputable section
namespace Wang.Grid

variable {d n a : ℕ} {B : Finset (Site d)}

def Columns (a : ℕ) (B : Finset (Site d)) (n : ℕ) : Prop :=
  let m := B.card + 1
  ∃ (L : ℕ) (s : Site d) (z : Fin L → Fin n → Site d) (H : Site d → ℕ),
    2*m*n*a ≤ L ∧ L ≤ (2*a+1)*m*n ∧
    (∀ k i, z k i ∈ B) ∧ (∀ k, ∑ i, z k i = s) ∧
    (∀ i b, (∑ k, if z k i = b then 1 else 0) = H b) ∧
    ∀ b ∈ B, H b ≤ 2*m*n

theorem Table.columns (h : Table a B n) (hn : 0 < n) : Columns a B n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,x,c,hx,hl,hu,hb⟩ := h
  let m := B.card + 1
  let I := (Σ i : Fin m, Fin (c i)) × Fin n
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let R (k : I) (i : Fin n) := x k.1.1 (i + k.2)
  let H (b : Site d) := ∑ j, c j * copies (x j) b
  have hI : Fintype.card I = (∑ i, c i)*n := by
    simp only [I,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin]
    rfl
  refine ⟨_,s,fun k => R (e k),H,?_,?_,fun k i => (hx _).1 _,fun k => ?_,?_,hb⟩
  · rw [hI,mul_right_comm _ n a]
    exact Nat.mul_le_mul_right n hl
  · rw [hI]
    exact Nat.mul_le_mul_right n hu
  · exact (Equiv.sum_comp (Equiv.addRight (e k).2) (x (e k).1.1)).trans (hx _).2
  intro i b
  let F (k : I) := if R k i = b then 1 else (0:ℕ)
  change ∑ k, F (e k) = H b
  rw [Equiv.sum_comp e F,Fintype.sum_prod_type,Fintype.sum_sigma]
  have he (j : Fin m) (l : Fin (c j)) : (∑ p : Fin n, F (⟨j,l⟩,p)) = copies (x j) b :=
    Equiv.sum_comp (Equiv.addLeft i) (fun p => if x j p = b then 1 else (0:ℕ))
  simp only [H,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

lemma Columns.counts (h : Columns a B n) (hn : 0 < n) :
    ∃ (L : ℕ) (s : Site d) (z : Fin L → Fin n → Site d) (H : Site d → ℕ),
      (∀ k i, z k i ∈ B) ∧ (∀ k, ∑ i, z k i = s) ∧
      (∀ i b, (∑ k, if z k i = b then 1 else 0) = H b) ∧
      (∑ b ∈ B, H b) = L ∧ (∀ b ∈ B, a * H b ≤ L) ∧
      2*(B.card+1)*n*a ≤ L ∧ L ≤ (2*a+1)*(B.card+1)*n := by
  obtain ⟨L,s,z,H,hl,hu,hz,hs,he,hc⟩ := h
  refine ⟨L,s,z,H,hz,hs,he,?_,fun b hb => ?_,hl,hu⟩
  · let i : Fin n := ⟨0,hn⟩
    simp only [← he i]
    rw [Finset.sum_comm]
    simp [hz]
  rw [mul_comm]
  exact (Nat.mul_le_mul_right a (hc b hb)).trans hl

lemma Columns.select (h : Columns a B n) (ha : 0 < a) (hn : 0 < n)
    (f : Site d → ℤ) (hf : ∀ b ∈ B, 0 ≤ f b) :
    ∃ (s : Site d) (x : Fin n → Site d), (∀ i, x i ∈ B) ∧ ∑ i, x i = s ∧
      (a:ℤ)*∑ i, f (x i) ≤ n * ∑ b ∈ B, f b ∧
      ∀ j (t : ℤ), t = 1 ∨ t = -1 → ∀ r : ℤ, (∀ b ∈ B, |b j| ≤ r) →
        (a:ℤ)*(n*r + t*s j) ≤ n * ∑ b ∈ B, (r+t*b j) := by
  obtain ⟨L,s,z,H,hz,hs,he,_,hc,hl,_⟩ := h.counts hn
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have : Nonempty (Fin L) := ⟨⟨0,hp⟩⟩
  have hprice (g : Site d → ℤ) (hg : ∀ b ∈ B, 0 ≤ g b) :
      ∃ k, (a:ℤ)*∑ i, g (z k i) ≤ n * ∑ b ∈ B, g b := by
    have hrow (i) : (a:ℤ) * (∑ k, g (z k i)) ≤ L * ∑ b ∈ B, g b := by
      have hct : ∑ b ∈ B, (H b:ℤ)*g b = ∑ k, g (z k i) := by
        simp only [← he i]
        exact count_price (fun k => z k i) (fun k => hz k i) g
      rw [← hct, Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hb
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc b hb) (hg _ hb)
    have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
    rw [← Finset.mul_sum,Finset.sum_comm,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_left_comm (n:ℤ) (L:ℤ),Finset.mul_sum] at htot
    apply Exists.elim (Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun k => (a:ℤ)*∑ i, g (z k i))
      (g := fun _ => (n:ℤ) * ∑ b ∈ B, g b) Finset.univ_nonempty (by
        rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]))
    exact fun k hk => ⟨k,hk.2⟩
  obtain ⟨k,hk⟩ := hprice f hf
  refine ⟨s,z k,hz k,hs k,hk,fun j t ht r hr => ?_⟩
  obtain ⟨j',hj⟩ := hprice (fun b => r+t*b j) (fun b hb => by
    have hh := abs_le.mp (hr _ hb)
    rcases ht with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega)
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_apply,hs j',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at hj

end Wang.Grid
