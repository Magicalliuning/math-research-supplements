import ProjectionOnly

open Set
noncomputable section
namespace V13.Relax
open Tet

theorem blend {K : Set E} (cv : Convex ℝ K) {a b c d : E}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    {i j k l : ℝ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    (i+j+k+l)⁻¹ • (i • a + j • b + k • c + l • d) ∈ K := by
  have le : 0 < i+j := by positivity
  have ri : 0 < k+l := by positivity
  have tot : 0 < i+j+k+l := by positivity
  have A := cv ha hb (div_nonneg hi.le le.le) (div_nonneg hj.le le.le)
    (by rw [← add_div,div_self le.ne'])
  have B := cv hc hd (div_nonneg hk.le ri.le) (div_nonneg hl.le ri.le)
    (by rw [← add_div,div_self ri.ne'])
  have M := cv A B (div_nonneg le.le tot.le) (div_nonneg ri.le tot.le)
    (by rw [← add_div,← add_assoc,div_self tot.ne'])
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul] at M
  have aux (x y z : ℝ) (hz : 0 < z) : z/x * (y/z) = x⁻¹*y := by
    rw [div_eq_inv_mul,mul_assoc, mul_div_cancel₀ _ hz.ne']
  rw [aux _ _ _ le,aux _ _ _ le,aux _ _ _ ri,aux _ _ _ ri] at M
  rw [smul_add,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_assoc _ (_ • c)]
  exact M

abbrev balanced (g x a b c d : P) (i j k l : ℤ) :=
  0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
    (((((a.times i).plus (b.times j)).plus (c.times k)).plus (d.times l)).times 3).plus
      (x.times (i+j+k+l)) = g.times (4*(i+j+k+l))

theorem mirrored {n : ℕ} {v : Fin n → P} (g : P) (x a b c d : Fin n)
    (i j k l : ℤ) (h : balanced g (v x) (v a) (v b) (v c) (v d) i j k l) :
    mirror g.vec (labels v x) ∈ hull (labels v) := by
  obtain ⟨hi,hj,hk,hl,eq⟩ := h
  have mem (p) : (v p).vec ∈ hull (labels v) := subset_convexHull ℝ _ (mem_range_self p)
  have H := blend (convex_convexHull ℝ (range (labels v))) (mem a) (mem b) (mem c) (mem d)
    (show 0 < (i:ℝ) by exact_mod_cast hi) (show 0 < (j:ℝ) by exact_mod_cast hj)
    (show 0 < (k:ℝ) by exact_mod_cast hk) (show 0 < (l:ℝ) by exact_mod_cast hl)
  let N : ℝ := (i:ℝ)+j+k+l
  have pos : 0 < N := by unfold N; positivity
  have he := congrArg P.vec eq
  simp only [P.times_vec,P.plus_vec,Int.cast_ofNat,Int.cast_add,Int.cast_mul] at he
  let W := (i:ℝ) • (v a).vec + (j:ℝ) • (v b).vec + (k:ℝ) • (v c).vec + (l:ℝ) • (v d).vec
  change (3:ℝ) • W + N • (v x).vec = (4*N) • g.vec at he
  have E : W = N • mirror g.vec (labels v x) := by
    calc
      _ = (1/3:ℝ) • ((3:ℝ) • W) := by module
      _ = _ := by rw [eq_sub_of_add_eq he]; unfold mirror labels; module
  change N⁻¹ • W ∈ hull (labels v) at H
  rwa [E,inv_smul_smul₀ pos.ne'] at H

end V13.Relax
