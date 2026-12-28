import BabaiSeressMatchingCounts
import Mathlib.Data.Fintype.CardEmbedding

/-!
# 短共轭元下的配对交替路

在固定 `s` 时，对有序互异 `2s` 元组做一次同步的集合平均。
若第二个对合固定至少 `1/C` 比例的点，取 `s ≥ 64C`，在足够多的点上
能把简单交替路的起点数降至总点数的 `1/32`。词长按搬运一个元组的
给定成本 `D` 计。这允许在已有的固定点条件下进行平均。
-/

namespace BabaiSeressMatchingAverage

open Equiv Equiv.Perm Finset Function MulAction BabaiSeressShortAverage BabaiSeressMatchingPaths

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem tuple_transporter {I : Type*} [Fintype I] (room : Fintype.card I+2 ≤ Fintype.card X)
    (v w : I ↪ X) : ∃ h : alternatingGroup X, h • v=w := by
  classical
  have := alternatingGroup.isMultiplyPretransitive X
  have : IsMultiplyPretransitive (alternatingGroup X) X (Fintype.card I) :=
    isMultiplyPretransitive_of_le (n := Nat.card X-2)
      (by rw [Nat.card_eq_fintype_card]; omega) (Nat.sub_le ..)
  let e := Fintype.equivFin I
  obtain ⟨h, hit⟩ := MulAction.exists_smul_eq (alternatingGroup X)
    (e.symm.toEmbedding.trans v) (e.symm.toEmbedding.trans w)
  refine ⟨h, ?_⟩
  ext i
  simpa [Function.Embedding.smul_apply, e] using DFunLike.congr_fun hit (e i)

private theorem edges_conj (b h : Perm X) (s : ℕ) (v : Tuple s X) :
    h • v ∈ edges (h*b*h⁻¹) s ↔ v ∈ edges b s := by
  simp [edges, Function.Embedding.smul_apply, Perm.smul_def, mul_apply]

private theorem paths_product {W : ℕ → Perm X → Prop} {D s : ℕ}
    [Nonempty (Tuple s X)] (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ v w : Tuple s X, ∃ g, W D g ∧ g • v=w) (a b : Perm X) :
    ∃ h : Perm X, W (D*(2*(Fintype.card X).descFactorial (2*s)^3)) h ∧
      (Fintype.card X).descFactorial (2*s) * (edges (h*b*h⁻¹) s ∩ links a s).card ≤ (edges b s).card * (links a s).card := by
  classical
  obtain ⟨h, cost, small⟩ := short_overlap one mul move (edges b s) (links a s)
  have size : Fintype.card (Tuple s X) = (Fintype.card X).descFactorial (2*s) := by
    simp [Tuple, two_mul]
  have e : ((edges b s).filter (fun v => h • v ∈ links a s)).map
      (MulAction.toPerm h : Perm (Tuple s X)).toEmbedding = edges (h*b*h⁻¹) s ∩ links a s := by
    ext v
    simp only [mem_map, mem_filter, mem_inter, Equiv.toEmbedding_apply, MulAction.toPerm_apply]
    constructor
    · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
      exact ⟨(edges_conj ..).mpr hu, hv⟩
    · rintro ⟨hu,hv⟩
      refine ⟨h⁻¹ • v, ⟨(edges_conj b h s _).mp (by simpa using hu), by simpa⟩, by simp⟩
  have eq := congrArg Finset.card e
  rw [card_map] at eq
  rw [eq, size] at small
  exact ⟨h, by simpa only [size] using cost, small⟩

theorem sparse_paths {W : ℕ → Perm X → Prop} {D s : ℕ} (hs : 0 < s)
    [Nonempty (Tuple s X)] (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ v w : Tuple s X, ∃ g, W D g ∧ g • v=w) (a b : Perm X) :
    ∃ h : Perm X, W (D*(2*(Fintype.card X).descFactorial (2*s)^3)) h ∧
      (Fintype.card X).descFactorial (2*s) * (edges (h*b*h⁻¹) s ∩ links a s).card ≤ b.support.card^s * Fintype.card X^(s+1) := by
  obtain ⟨h,cost,bound⟩ := paths_product one mul move a b
  exact ⟨h,cost,bound.trans (Nat.mul_le_mul (edges_card b s) (links_card a hs))⟩

private theorem bernoulli (y s : ℕ) : (y+s)*y^s ≤ y*(y+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      (y+(s+1))*y^(s+1) ≤ (y+s)*y^s*(y+1) := by
        rw [pow_succ]; nlinarith only [Nat.zero_le (s*y^s)]
      _ ≤ (y*(y+1)^s)*(y+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

private theorem path_estimate {n m s C z : ℕ} (pos : 0<C) (scale : 64*C ≤ s)
    (np : 0<n) (mn : m ≤ n) (density : C*m+n ≤ C*n) (path : n^s*z ≤ n*m^s) : 32*z ≤ n := by
  have power : 32*C^s ≤ (C+1)^s := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (32*C)*C^s := by ring
      _ ≤ (C+s)*C^s := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := bernoulli C s
  have frac : (C+1)*m ≤ C*n := by rw [Nat.add_mul,one_mul]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<((C+1)*n)^s by positivity)
  calc
    _ = 32*(C+1)^s*(n^s*z) := by rw [mul_pow]; ring
    _ ≤ 32*(C+1)^s*(n*m^s) := Nat.mul_le_mul_left _ path
    _ = 32*((C+1)*m)^s*n := by rw [mul_pow]; ring
    _ ≤ 32*(C*n)^s*n := by gcongr
    _ = (32*C^s)*n^s*n := by rw [mul_pow]; ring
    _ ≤ (C+1)^s*n^s*n := by gcongr
    _ = _ := by rw [mul_pow]

theorem short_few_long_periods_exact {W : ℕ → Perm X → Prop} {D s C : ℕ}
    (pos : 0 < C) (scale : 64*C ≤ s) (room : 2*s ≤ Fintype.card X)
    [Nonempty (Tuple s X)] (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ v w : Tuple s X, ∃ g, W D g ∧ g • v=w) {a b : Perm X}
    (aa : a*a=1) (bb : b*b=1) (density : C*b.support.card + Fintype.card X ≤ C*Fintype.card X) :
    ∃ h : Perm X, W (D*(2*(Fintype.card X).descFactorial (2*s)^3)) h ∧
      16*((a*(h*b*h⁻¹))^((128*s).factorial)).support.card ≤ Fintype.card X := by
  classical
  let n := Fintype.card X
  obtain ⟨h,cost,path⟩ := paths_product one mul move a b
  have pair := BabaiSeressMatchingCounts.path_pair_count a b bb (by omega : 0<s) room
  let z := (edges (h*b*h⁻¹) s ∩ links a s).card
  have clean : n^s*z ≤ n*b.support.card^s := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.descFactorial_pos.mpr room)
    calc
      _ = n^s*(n.descFactorial (2*s)*z) := by ring
      _ ≤ n^s*((edges b s).card*(links a s).card) := Nat.mul_le_mul_left _ path
      _ = n^s*(edges b s).card*(links a s).card := (mul_assoc ..).symm
      _ ≤ _ := pair.trans_eq (mul_assoc ..)
  have count := path_estimate pos scale (by omega)
    (card_le_univ _) density clean
  let b' := h*b*h⁻¹
  have b2 : b'*b'=1 := by
    rw [show b'*b'=h*(b*b)*h⁻¹ by dsimp [b']; group, bb]; simp
  have bound := long_periods_le_paths aa b2 (by omega : 0<s) (by omega : s ≤ 64*s)
  let g := a*b'
  let L := univ.filter (fun x : X => 2*(64*s) < minimalPeriod (g : X → X) x)
  change (64*s)*L.card ≤ (64*s)*(edges b' s ∩ links a s).card + 2*s*Fintype.card X at bound
  have sub : (g^((128*s).factorial)).support ⊆ L := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! small
    have d : minimalPeriod (g : X → X) x ∣ (128*s).factorial :=
      Nat.dvd_factorial (minimalPeriod_pos_of_mem_periodicPts
        (by rw [injective_iff_periodicPts_eq_univ.mp g.injective]; exact Set.mem_univ _)) (by omega)
    have fix := isPeriodicPt_iff_minimalPeriod_dvd.mpr d
    apply mem_support.mp hx
    rw [Equiv.Perm.coe_pow]; exact fix
  have lc : 16*L.card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*s by omega)
    have c := Nat.mul_le_mul_left (2*s) count
    change 2*s*(32*(edges b' s ∩ links a s).card) ≤ _ at c
    nlinarith only [c,bound]
  exact ⟨h,cost,(Nat.mul_le_mul_left 16 (card_le_card sub)).trans lc⟩

theorem short_few_long_periods {W : ℕ → Perm X → Prop} {D s C : ℕ}
    (pos : 0 < C) (scale : 64*C ≤ s) (room : 8*C*s ≤ Fintype.card X)
    [Nonempty (Tuple s X)] (one : W 0 1)
    (mul : ∀ {i j g h}, W i g → W j h → W (i+j) (g*h))
    (move : ∀ v w : Tuple s X, ∃ g, W D g ∧ g • v=w) {a b : Perm X}
    (aa : a*a=1) (bb : b*b=1) (density : C*b.support.card + Fintype.card X ≤ C*Fintype.card X) :
    ∃ h : Perm X, W (D*(2*(Fintype.card X).descFactorial (2*s)^3)) h ∧
      16*((a*(h*b*h⁻¹))^((128*s).factorial)).support.card ≤ Fintype.card X := by
  exact short_few_long_periods_exact pos scale
    ((Nat.mul_le_mul_right s (by omega : 2 ≤ 8*C)).trans room) one mul move aa bb density

end BabaiSeressMatchingAverage

#print axioms BabaiSeressMatchingAverage.short_few_long_periods
