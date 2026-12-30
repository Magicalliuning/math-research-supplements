import HingeFlux
import Injection

namespace OMA.R_oeis_a286297_R1_H2_R2_H2_R3
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2 OMA.R_oeis_a286297_R1_H2_R2.Diag
open scoped Classical

noncomputable def observed (r : ℕ → ℕ) (g₀ M : ℕ) : ℝ :=
  (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
    Real.log (1 + ((i : ℝ) - (Real.sqrt 2) * ((r i - i : ℕ) : ℝ)) ^ 2 /
      (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
  (∑ g ∈ (Icc g₀ (M / 3)).filter (fun g => ∀ j < M, r j ≠ j + g),
    Real.log (1 + ((M : ℝ) - (Real.sqrt 2) * (g : ℝ)) ^ 2 / ((g : ℝ) * (M : ℝ))))

noncomputable def markCost (i g : ℕ) : ℝ :=
  Real.log (1 + ((i : ℝ) - (Real.sqrt 2) * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)))

noncomputable def arrivals (r : ℕ → ℕ) (M : ℕ) : ℝ :=
  ∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i), markCost i (r i-i)

lemma price_nonneg (i g : ℕ) : 0 ≤ markCost i g := by
  apply Real.log_nonneg
  exact le_add_of_nonneg_right (by positivity)

/-- The cost of a pending column is bounded by its eventual charge. -/
lemma pending_le {M g x : ℕ} (hg : 1 ≤ g) (hs : 3*g ≤ M) (hx : M ≤ x) :
    markCost M g ≤ markCost x g := by
  have g₁ : (0:ℝ) < g := by exact_mod_cast hg
  have m₁ : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have x₁ : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have a : 3*(g:ℝ) ≤ M := by exact_mod_cast hs
  have b : (M:ℝ) ≤ x := by exact_mod_cast hx
  have z : 0 ≤ (M:ℝ)*x - ((Real.sqrt 2)*g)^2 := by
    rw [mul_pow,(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
    nlinarith [mul_le_mul_of_nonneg_left b m₁.le]
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg g₁.le (mul_nonneg (sub_nonneg.mpr b) z)]

/-- The total up to any observation excludes excessive delays of
individual marks. This uses the charge at x+1, including the mark at x. -/
lemma no_late {M g x : ℕ} (hM : 3 ≤ M) (hg : 1 ≤ g) (hs : 3*g ≤ M)
    (b : markCost x g ≤ (1/400:ℝ)*Real.log (↑x+1)) : x < M^2 := by
  by_contra! late
  have m : (3:ℝ) ≤ M := by exact_mod_cast hM
  have p : (0:ℝ) < M := by linarith
  have s : 3*(g:ℝ) ≤ M := by exact_mod_cast hs
  have q : (0:ℝ) < g := by exact_mod_cast hg
  have l : (M:ℝ)^2 ≤ x := by exact_mod_cast late
  have u : (M:ℝ) ≤ x := by nlinarith
  have t : (1:ℝ) < x := by linarith
  have v : 0 < (x:ℝ) := by linarith
  have a : (x:ℝ) / M ≤ 1 + ((x:ℝ) - (Real.sqrt 2)*g)^2 / ((g:ℝ)*x) := by
    have e : (x:ℝ)/M ≤ (x:ℝ)/g - 2 := by
      rw [le_sub_iff_add_le]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left s v.le, mul_le_mul_of_nonneg_right u q.le]
    refine e.trans ?_
    field_simp
    nlinarith only [sq_nonneg ((Real.sqrt 2)*(g:ℝ)),mul_le_mul_of_nonneg_right sqrt_bounds_Q.2.le (mul_nonneg q.le v.le)]
  have d := Real.log_le_log (div_pos v p) a
  rw [Real.log_div v.ne' p.ne'] at d
  have lp := Real.log_le_log (pow_pos p 2) l
  rw [Real.log_pow] at lp
  have y : (x:ℝ)+1 ≤ (x:ℝ)^2 := by nlinarith
  have e := Real.log_le_log (show (0:ℝ) < x+1 by positivity) y
  rw [Real.log_pow] at e
  norm_num at lp e
  unfold markCost at b
  linarith only [lp,d,e,b,Real.log_pos t]

lemma arrival_piece {r : ℕ → ℕ} {x : ℕ} (hx : x < r x) (hp : 1 ≤ x) :
    markCost x (r x-x) ≤ arrivals r (x+1) :=
  single_le_sum (f:=fun i => markCost i (r i-i)) (fun i _ => price_nonneg _ _)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hx⟩)

lemma inverse_labels {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) :
    ∃ g₀ : ℕ, 1 ≤ g₀ ∧ ∃ x : ℕ → ℕ, ∀ g ≥ g₀, r (x g)=x g+g := by
  obtain ⟨a₀,b₀,cov⟩ := all_but_two_Y v
  let g₀ := a₀.natAbs+b₀.natAbs+1
  have h (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → r x=x+g := by
    by_cases hg : g₀ ≤ g
    · obtain ⟨n,hn,hv⟩ := cov (-(g:ℤ)) (by dsimp [g₀] at hg;omega) (by dsimp [g₀] at hg;omega)
      have hl : g ≤ n := by rw [abs_le] at hn;omega
      have eq : (((n:ℤ)^2+n+ -(g:ℤ)).toNat)=n*n+(n-g) := by rw [sq];omega
      unfold V at hv
      rw [eq] at hv
      exact ⟨n-g,fun _ => (actual_left_injective (hr (n-g)).1 (by omega)
        ((hr (n-g)).2.trans hv.symm)).trans (Nat.sub_add_cancel hl).symm⟩
    exact ⟨0,fun l => (hg l).elim⟩
  choose x hx using h
  exact ⟨g₀,by dsimp [g₀];omega,x,hx⟩

theorem prefix_cost {r : ℕ → ℕ} {g₀ : ℕ} (hg : 1 ≤ g₀) (x : ℕ → ℕ)
    (hx : ∀ g ≥ g₀, r (x g)=x g+g) (M : ℕ) (hm : 3 ≤ M)
    (b : ∀ n ≥ M, arrivals r n ≤ (1/400:ℝ)*Real.log n) :
    observed r g₀ M ≤ (1/200:ℝ)*Real.log M := by
  let S := (Icc g₀ (M / 3)).filter (fun g => ∀ j < M, r j ≠ j + g)
  let A (n : ℕ) := (range n).filter (fun i => 1 ≤ i ∧ i < r i)
  have data (g : ℕ) (h : g ∈ S) :
      r (x g)=x g+g ∧ 1 ≤ g ∧ 3*g ≤ M ∧ M ≤ x g ∧ x g < M^2 := by
    obtain ⟨e,f⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp e
    have a := hx g l
    have late : M ≤ x g := le_of_not_gt (fun v => f (x g) v a)
    have small : 3*g ≤ M := by omega
    refine ⟨a,by omega,small,late,no_late hm (by omega) small ?_⟩
    have y := (arrival_piece (r:=r) (x:=x g) (by omega) (by omega)).trans (b _ (by omega))
    rw [a,Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_one] at y
    exact y
  have inj : Set.InjOn x ↑S := by
    intro g h j k e
    have u := (data g h).1
    rw [e] at u
    have := (data j k).1
    omega
  have disj : Disjoint (A M) (S.image x) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨g,hg',rfl⟩ := mem_image.mp h
    exact (mem_range.mp (mem_filter.mp hi).1).not_ge (data g hg').2.2.2.1
  have sub : A M ∪ S.image x ⊆ A (M^2) := by
    intro i hi
    rcases mem_union.mp hi with u|u
    · exact filter_subset_filter _ (range_mono (show M ≤ M^2 by nlinarith)) u
    obtain ⟨g,hg',rfl⟩ := mem_image.mp u
    obtain ⟨e,p,_,l,h⟩ := data g hg'
    exact mem_filter.mpr ⟨mem_range.mpr h,by omega,by omega⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun i => markCost i (r i-i)) sub
    (fun _ _ _ => price_nonneg _ _)
  rw [sum_union disj,sum_image inj] at bound
  have e : (∑ g ∈ S, markCost M g) ≤ ∑ g ∈ S, markCost (x g) (r (x g)-x g) := by
    apply sum_le_sum
    intro g hi
    obtain ⟨h,p,s,l,_⟩ := data g hi
    rw [h,Nat.add_sub_cancel_left]
    exact pending_le p s l
  change (∑ i ∈ A M, markCost i (r i-i)) + (∑ g ∈ S, markCost M g) ≤ _
  have u := b (M^2) (by nlinarith)
  rw [Nat.cast_pow,Real.log_pow] at u
  change (∑ i ∈ A (M^2), markCost i (r i-i)) ≤ _ at u
  norm_num at u
  linarith only [bound,e,u]

/-- A sufficient test that uses only marks already seen, with no
inverse labels and no charges for missing columns. -/
def arrivalBound : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∃ N : ℕ, ∀ n ≥ N, arrivals r n ≤ (1/400:ℝ)*Real.log n

theorem from_arrivals (hb : arrivalBound) : H2 := by
  intro v hv ih r hr
  obtain ⟨g₀,hg,x,hx⟩ := inverse_labels hr
  obtain ⟨N,b⟩ := hb v hv ih r hr
  refine ⟨g₀,hg,fun n => ⟨N+n+3,by omega,prefix_cost hg x hx _ (by omega) ?_⟩⟩
  exact fun i hi => b i (by omega)

/-- The disjoint variant measures a late mark only at its actual
arrival. This statement has a fixed coefficient, with no universal
positive epsilon. -/
def disjointBound : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    arrivals r M + (∑ g ∈ (Icc g₀ M).filter (fun g => M ≤ x g), markCost (x g) g)
      ≤ (1/200 : ℝ) * Real.log M

theorem from_disjoint (hb : disjointBound) : H2 := by
  intro v hv ih r hr
  obtain ⟨g₀,hg,x,hx⟩ := inverse_labels hr
  have he (g : ℕ) (h : g₀ ≤ g) : V (x g+g) (-(g:ℤ))=v := by
    have q := (hr (x g)).2
    rw [hx g h] at q
    unfold V
    rw [show (((x g + g : ℕ) : ℤ)^2 + ((x g + g : ℕ) : ℤ) + -(g:ℤ)).toNat =
      (x g+g)*(x g+g)+x g by rw [sq];omega]
    exact q
  refine ⟨g₀,hg,fun n => ?_⟩
  obtain ⟨M,le,b⟩ := hb v hv ih r hr g₀ x he n
  refine ⟨M,le,le_trans (add_le_add le_rfl ?_) b⟩
  let S := (Icc g₀ (M / 3)).filter (fun g => ∀ j < M, r j ≠ j + g)
  have data (g : ℕ) (h : g ∈ S) : g₀ ≤ g ∧ 3*g ≤ M ∧ M ≤ x g := by
    obtain ⟨e,f⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp e
    exact ⟨l,by omega,le_of_not_gt (fun v => f (x g) v (hx _ l))⟩
  have sub : S ⊆ (Icc g₀ M).filter (fun g => M ≤ x g) := by
    intro i hi
    obtain ⟨l,u,p⟩ := data i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,p⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => price_nonneg _ _))
  change (∑ g ∈ S, markCost M g) ≤ _
  apply sum_le_sum
  intro i hi
  obtain ⟨l,u,p⟩ := data i hi
  exact pending_le (hg.trans l) u p


end OMA.R_oeis_a286297_R1_H2_R2_H2_R3

open OMA.R_oeis_a286297_R1_H2_R2_H2_R3


theorem OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation (hs : H1) (he : H2) :
    type_of% @OMA.S_oeis_a286297.main :=
  OMA.R_oeis_a286297_R1.main OMA.solution (OMA.R_oeis_a286297_R1_H2_R2_H2_R3.surjectivity hs he)

theorem OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation_from_arrivals (hs : H1) (he : arrivalBound) :
    type_of% @OMA.S_oeis_a286297.main :=
  permutation hs (from_arrivals he)

theorem OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation_from_disjoint (hs : H1) (he : disjointBound) :
    type_of% @OMA.S_oeis_a286297.main :=
  permutation hs (from_disjoint he)



namespace OMA.R_oeis_a286297_R1_H2_R2_H2_R3
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2
open scoped Classical

/- The arithmetic progression estimate and the two statements below
are from the earlier Cesàro reduction by Liuning Peng with Antigravity.
They are included here to check the direction of both implications. -/
private lemma progression_sum (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    ∑ k ∈ Icc 1 m, max 0 (s - (Real.sqrt 2) * (k : ℝ)) ≤ s ^ 2 / (2 * (Real.sqrt 2)) := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hssq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let m₀ : ℕ := min m ⌊s / (Real.sqrt 2)⌋₊
  have hsub : ∑ k ∈ Icc 1 m, max 0 (s - (Real.sqrt 2) * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - (Real.sqrt 2) * (k : ℝ)) := by
    have hsplit : Icc 1 m = Icc 1 m₀ ∪ Icc (m₀ + 1) m := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) m) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h1 : ∑ k ∈ Icc 1 m₀, max 0 (s - (Real.sqrt 2) * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - (Real.sqrt 2) * (k : ℝ)) := by
      apply sum_congr rfl; intro k hk
      have hk_le : k ≤ ⌊s / (Real.sqrt 2)⌋₊ := le_trans (mem_Icc.mp hk).2 (min_le_right _ _)
      have hkR : (k : ℝ) ≤ s / (Real.sqrt 2) := le_trans (by exact_mod_cast hk_le) (Nat.floor_le (div_nonneg hs hspos.le))
      have hsk : (Real.sqrt 2) * (k : ℝ) ≤ s := by
        have := (le_div_iff₀ hspos).mp hkR; linarith
      exact max_eq_right (by linarith)
    have h2 : ∑ k ∈ Icc (m₀ + 1) m, max 0 (s - (Real.sqrt 2) * (k : ℝ)) = 0 := by
      apply sum_eq_zero; intro k hk
      have hkm := mem_Icc.mp hk
      have hlt : ⌊s / (Real.sqrt 2)⌋₊ < k := by dsimp [m₀] at hkm; omega
      have hgt : s / (Real.sqrt 2) < (k : ℝ) := (Nat.floor_lt (div_nonneg hs hspos.le)).mp hlt
      have hsk : s < (Real.sqrt 2) * (k : ℝ) := by
        have := (div_lt_iff₀ hspos).mp hgt; linarith
      exact max_eq_left (by linarith)
    rw [h1, h2, add_zero]
  rw [hsub]
  have hsum_k : (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2 := by
    have h1 : ∑ k ∈ Icc 1 m₀, k = ∑ k ∈ range (m₀ + 1), k := by
      have : range (m₀ + 1) = insert 0 (Icc 1 m₀) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), zero_add]
    have h2 : 2 * (∑ k ∈ range (m₀ + 1), k) = m₀ * (m₀ + 1) := by
      have := Finset.sum_range_id_mul_two (m₀ + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    have h3 : (2 : ℝ) * (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) := by
      have hcast : ((2 * ∑ k ∈ Icc 1 m₀, k : ℕ) : ℝ) = ((m₀ * (m₀ + 1) : ℕ) : ℝ) := by
        rw [h1, h2]
      push_cast at hcast; linarith
    linarith
  have heval : ∑ k ∈ Icc 1 m₀, (s - (Real.sqrt 2) * (k : ℝ)) =
      (m₀ : ℝ) * s - (Real.sqrt 2) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, hsum_k]
    have hcard : ((m₀ + 1 - 1 : ℕ) : ℝ) = (m₀ : ℝ) := by simp
    rw [hcard]
  rw [heval]
  have hid : s ^ 2 / (2 * (Real.sqrt 2)) - ((m₀ : ℝ) * s - (Real.sqrt 2) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2)) =
      (s - (Real.sqrt 2) * (m₀ : ℝ)) ^ 2 / (2 * (Real.sqrt 2)) + (Real.sqrt 2) * (m₀ : ℝ) / 2 := by
    field_simp [hspos.ne']
    nlinarith [hssq]
  have hnn : 0 ≤ (s - (Real.sqrt 2) * (m₀ : ℝ)) ^ 2 / (2 * (Real.sqrt 2)) + (Real.sqrt 2) * (m₀ : ℝ) / 2 := by
    positivity
  linarith

def previousEarly : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∃ C : ℝ, ∀ s : ℕ, 2 ≤ s →
    (∑ i ∈ (range s).filter (fun i => i < r i),
      max 0 (Real.sqrt 2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
      (Real.log (s : ℝ) / Real.sqrt 2 + C) * (s : ℝ)

def previousEnergy : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
      Real.log (1 + ((i : ℝ) - Real.sqrt 2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
        (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
    (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
      Real.log (1 + ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
      ε * Real.log (M : ℝ)

theorem signs_from_early (h : previousEarly) : H1 := by
  intro v hv ih r hr
  obtain ⟨C,b⟩ := h v hv ih r hr
  refine ⟨C,fun s hs => ?_⟩
  let S := (range s).filter (fun i => i < r i)
  let g (i : ℕ) := r i-i
  have inj : Set.InjOn g ↑S := by
    intro i hi j hj e
    have a : i < r i := (mem_filter.mp hi).2
    have d : j < r j := (mem_filter.mp hj).2
    exact projection_inj_Y r hr _ _ (Or.inl (by dsimp [g] at e;omega))
  have sub : S.image g ⊆ Icc 1 (S.sup g) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have a : i < r i := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by dsimp [g];omega,le_sup hi⟩
  let u (k : ℕ) := max 0 ((s:ℝ)-Real.sqrt 2*k)
  have v₁ := sum_le_sum_of_subset_of_nonneg (f:=u) sub (fun k _ _ => le_max_left _ _)
  rw [sum_image inj] at v₁
  have v₂ := v₁.trans (progression_sum s (Nat.cast_nonneg _) (S.sup g))
  refine le_trans ?_ (add_le_add v₂ (b s hs))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp [u,g]
  linarith only [le_max_right 0 ((s:ℝ)-Real.sqrt 2*((r i-i:ℕ):ℝ)),
    le_max_right 0 (Real.sqrt 2*((r i-i:ℕ):ℝ)-(i:ℝ))]

theorem disjoint_from_previous (h : previousEnergy) : disjointBound := by
  intro v hv ih r hr g₀ x hx n
  obtain ⟨M,hm,b⟩ := h v hv ih r hr g₀ x hx (1/200:ℝ) (by norm_num) (n+1)
  have sub : (Icc g₀ M).filter (fun g => M ≤ x g) ⊆
      (Icc g₀ M).filter (fun g => 1 ≤ x g) := by
    intro g hg
    obtain ⟨l,u⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨l,by omega⟩
  exact ⟨M,by omega,(add_le_add (le_refl (arrivals r M))
    (sum_le_sum_of_subset_of_nonneg (f:=fun g => markCost (x g) g) sub
      (fun _ _ _ => price_nonneg _ _))).trans b⟩

theorem relax_both : (previousEarly → H1) ∧ (previousEnergy → H2) :=
  ⟨signs_from_early,fun h => from_disjoint (disjoint_from_previous h)⟩

end OMA.R_oeis_a286297_R1_H2_R2_H2_R3

example : OMA.R_oeis_a286297_R1_H2_R2_H2_R3.H1 → OMA.R_oeis_a286297_R1_H2_R2_H2_R3.H2 → OMA.R_oeis_a286297_R1_H2_R2.H2 := OMA.R_oeis_a286297_R1_H2_R2_H2_R3.main

#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.least_omission_log_cost_cesaro
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.flux_slope_ge_one_log_cost_cesaro
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.least_refuted
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.slope_refuted
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.H1
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.H2
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.surjectivity
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.main
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.observed
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.markCost
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.arrivals
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.price_nonneg
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.pending_le
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.no_late
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.arrival_piece
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.inverse_labels
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.prefix_cost
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.arrivalBound
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.from_arrivals
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.disjointBound
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.from_disjoint
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation_from_arrivals
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.permutation_from_disjoint
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.previousEarly
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.previousEnergy
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.signs_from_early
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.disjoint_from_previous
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H2_R3.relax_both
