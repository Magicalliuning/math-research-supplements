import GreenInf

/-!
Elementary square-shell bounds on the upper half-plane. The center is
(m,1), and the estimates are uniform in the horizontal translation.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset
open RotorLog (Pt)

def rad (m : ℤ) (p : Pt) : ℕ := max (p.1-m).natAbs (p.2-1).toNat

lemma rad_cast {m x y : ℤ} (hy : 1 ≤ y) :
    (rad m (x,y):ℝ) = max |((x-m:ℤ):ℝ)| ((y-1:ℤ):ℝ) := by
  unfold rad
  rw [Nat.cast_max]
  congr 1
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  · exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ y-1 by omega)

lemma shell_size {m : ℤ} {d : ℕ} (hd : 1 ≤ d) {S : Finset Pt}
    (h : ∀ p ∈ S, 1 ≤ p.2 ∧ rad m p = d) : S.card ≤ 5*d := by
  let top := (Icc (m-(d:ℤ)) (m+d)).image fun x => (x,(d:ℤ)+1)
  let l := (Icc (1:ℤ) d).image fun y => (m-(d:ℤ),y)
  let r := (Icc (1:ℤ) d).image fun y => (m+(d:ℤ),y)
  have t : top.card ≤ 2*d+1 := card_image_le.trans (by rw [Int.card_Icc];omega)
  have u : l.card ≤ d := card_image_le.trans (by rw [Int.card_Icc];omega)
  have v : r.card ≤ d := card_image_le.trans (by rw [Int.card_Icc];omega)
  have sub : S ⊆ top ∪ (l ∪ r) := by
    rintro ⟨x,y⟩ hp
    have a := h _ hp
    simp only [rad] at a
    simp only [top,l,r,mem_union,mem_image,mem_Icc,Prod.mk.injEq]
    by_cases eq : y=(d:ℤ)+1
    · exact Or.inl ⟨x,by omega,rfl,eq.symm⟩
    by_cases b : x=m-(d:ℤ)
    · exact Or.inr (Or.inl ⟨y,by omega,b.symm,rfl⟩)
    exact Or.inr (Or.inr ⟨y,by omega,by omega,rfl⟩)
  have w := card_le_card sub
  have x := card_union_le top (l ∪ r)
  have y := card_union_le l r
  omega

lemma near_size {m : ℤ} {S : Finset Pt}
    (h : ∀ p ∈ S, 1 ≤ p.2 ∧ rad m p < 4) : S.card ≤ 28 := by
  have sub : S ⊆ Icc (m-3) (m+3) ×ˢ Icc (1:ℤ) 4 := by
    intro p hp
    have a := h _ hp
    simp only [rad] at a
    simp only [mem_product,mem_Icc]
    omega
  have z := card_le_card sub
  rw [card_product,Int.card_Icc,Int.card_Icc,show m+3+1-(m-3)=7 by omega] at z
  exact z

lemma one_shell {d : ℝ} (hd : 1 ≤ d) {C : ℝ} (hc : 0 ≤ C) :
    (5*d)*(C/d^3) ≤ 10*C/d - 10*C/(d+1) := by
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  field_simp
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd)]

theorem shell_tail (m : ℤ) (f : Pt → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (S : Finset Pt) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ p ∈ S, 1 ≤ p.2 ∧ k ≤ rad m p ∧ |f p| ≤ C/(rad m p:ℝ)^3) :
    ∑ p ∈ S, |f p| ≤ 10*C/k := by
  classical
  induction S using Finset.strongInduction generalizing k with
  | H S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp,minimal⟩ := exists_min_image S (rad m) ne
      let d := rad m p
      have kd : k ≤ d := (h p hp).2.1
      have hd := hk.trans kd
      let A := S.filter fun q => rad m q = d
      let B := S.filter fun q => ¬rad m q = d
      have c := shell_size (m := m) (S := A) hd (by
        intro q hq
        obtain ⟨a,b⟩ := mem_filter.mp hq
        exact ⟨(h q a).1,b⟩)
      have sub : B ⊂ S := by
        refine ⟨filter_subset _ _,fun back => ?_⟩
        exact (mem_filter.mp (back hp)).2 rfl
      have rest : ∑ q ∈ B, |f q| ≤ 10*C/((d+1:ℕ):ℝ) := by
        apply ih B sub (d+1) (by omega)
        intro q hq
        obtain ⟨a,b⟩ := mem_filter.mp hq
        have z : d ≤ rad m q := minimal q a
        exact ⟨(h q a).1,by omega,(h q a).2.2⟩
      have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
      have main : ∑ q ∈ A, |f q| ≤ 10*C/d - 10*C/((d:ℝ)+1) := by
        calc
          _ ≤ ∑ _q ∈ A, C/(d:ℝ)^3 := by
            apply sum_le_sum
            intro q hq
            obtain ⟨a,b⟩ := mem_filter.mp hq
            rw [← b]; exact (h q a).2.2
          _ = (A.card:ℝ) * (C/(d:ℝ)^3) := by rw [sum_const,nsmul_eq_mul]
          _ ≤ (5*(d:ℝ)) * (C/(d:ℝ)^3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
          _ ≤ _ := one_shell hdR hc
      have split : (∑ q ∈ A, |f q|) + (∑ q ∈ B, |f q|) = ∑ q ∈ S, |f q| :=
        sum_filter_add_sum_filter_not _ _ _
      rw [Nat.cast_add,Nat.cast_one] at rest
      exact le_trans (by linarith only [split,main,rest] : ∑ q ∈ S, |f q| ≤ 10*C/d)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast kd))
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      positivity

end RotorMode
end
#print axioms RotorMode.shell_tail
