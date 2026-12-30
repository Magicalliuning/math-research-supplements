import Prefix
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment

/-! A finite grid near the real sup-norm sphere. The grid contains all vertices
needed by interpolation, including both endpoints of each coordinate interval. -/
noncomputable section
open Set
namespace Qutrit
abbrev Coord := Tri × Bool
abbrev Point := Coord → ℝ

def lattice (n : ℕ) : Set ℝ :=
  Set.range (fun k : Fin (2*n+1) => ((k.val : ℝ) - n) / n)

def mesh (n : ℕ) : Set Point :=
  {p | (∀ i, p i ∈ lattice n) ∧ 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1}

theorem mesh_finite (n : ℕ) : (mesh n).Finite := by
  have hf : (Set.univ.pi (fun _ : Coord => lattice n)).Finite :=
    Set.Finite.pi fun _ => finite_range _
  exact hf.subset fun _ h i _ => h.1 i

theorem lattice_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (h : x ∈ lattice n) : |x| ≤ 1 := by
  obtain ⟨k,rfl⟩ := h
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k.val : ℝ) ≤ 2*n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]

theorem bracket {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ l ∈ lattice n, ∃ u ∈ lattice n, l ≤ x ∧ x ≤ u ∧ u - l ≤ (n : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let y := x * n + n
  have hy0 : 0 ≤ y := by unfold y; nlinarith [(abs_le.mp hx).1]
  have hy : y ≤ (2 : ℝ) * n := by unfold y; nlinarith [(abs_le.mp hx).2]
  let k := ⌊y⌋₊
  have hk : (k : ℝ) ≤ y := Nat.floor_le hy0
  have hk' : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have hkn : k ≤ 2*n := by exact_mod_cast hk.trans hy
  let l := ((k : ℝ) - n) / n
  have hl : l ∈ lattice n := ⟨⟨k,Nat.lt_succ_of_le hkn⟩,rfl⟩
  have hlx : l ≤ x := (div_le_iff₀ hp).mpr (by unfold y at hk; linarith)
  rcases hkn.eq_or_lt with he|he
  · have hke : (k : ℝ) = 2*n := by exact_mod_cast he
    exact ⟨l,hl,l,hl,hlx,(le_div_iff₀ hp).mpr (by unfold y at hy; linarith),
      by rw [sub_self]; positivity⟩
  · refine ⟨l,hl,_,⟨⟨k+1,by omega⟩,rfl⟩,hlx,?_,?_⟩
    · apply (le_div_iff₀ hp).mpr
      change x * n ≤ ((k+1 : ℕ) : ℝ) - n
      push_cast
      unfold y at hk'
      linarith
    · change (((k+1 : ℕ) : ℝ) - n) / n - ((k : ℝ) - n) / n ≤ _
      rw [← sub_div, ← one_div]
      push_cast
      exact le_of_eq (by ring)

def nearby (n : ℕ) (x : Point) : Set Point :=
  {p | p ∈ mesh n ∧ dist p x ≤ (n : ℝ)⁻¹}

theorem mesh_cover {n : ℕ} (hn : 2 ≤ n) {x : Point} (hx : ‖x‖ = 1) :
    x ∈ convexHull ℝ (nearby n x) := by
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxa (i : Coord) : |x i| ≤ 1 :=
    (norm_le_pi_norm x i).trans_eq hx
  have hb (i : Coord) : ∃ l u : ℝ, l ∈ lattice n ∧ u ∈ lattice n ∧
      l ≤ x i ∧ x i ≤ u ∧ u-l ≤ (n : ℝ)⁻¹ := by
    obtain ⟨l,hl,u,hu,h⟩ := bracket hn0 (hxa i)
    exact ⟨l,u,hl,hu,h⟩
  choose l u hl hu hlo hup hlen using hb
  let T := Set.univ.pi (fun i => ({l i,u i} : Set ℝ))
  have hc : x ∈ convexHull ℝ T := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair, segment_eq_Icc ((hlo i).trans (hup i))]
    exact ⟨hlo i,hup i⟩
  apply convexHull_mono _ hc
  intro p hp
  have hval (i : Coord) : p i = l i ∨ p i = u i := hp i (mem_univ _)
  have hlat (i : Coord) : p i ∈ lattice n :=
    (hval i).elim (fun h => h.symm ▸ hl i) (fun h => h.symm ▸ hu i)
  have hdist : dist p x ≤ (n : ℝ)⁻¹ := by
    apply (dist_pi_le_iff (by positivity : 0 ≤ (n : ℝ)⁻¹)).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    rcases hval i with e|e <;> constructor <;> linarith [hlo i,hup i,hlen i]
  have hh : (n : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn'
  refine ⟨⟨hlat,?_,?_⟩,hdist⟩
  · have hp' := norm_sub_norm_le x p
    rw [← dist_eq_norm, dist_comm] at hp'
    linarith
  · exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      fun i => lattice_bound hn0 (hlat i)

theorem near_dist {n : ℕ} {x a b : Point} (ha : a ∈ nearby n x) (hb : b ∈ nearby n x) :
    dist a b ≤ 2 / (n : ℝ) := by
  calc
    _ ≤ dist a x + dist b x := by rw [dist_comm b]; exact dist_triangle _ _ _
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ)⁻¹ := add_le_add ha.2 hb.2
    _ = _ := by ring

def vec (p : Point) : LocalVec := fun i => (p (i,false) : ℂ) + (p (i,true) : ℂ) * Complex.I

def coords (a : LocalVec) : Point := fun p => if p.2 then (a p.1).im else (a p.1).re

@[simp] theorem vec_coords (a : LocalVec) : vec (coords a) = a := by
  ext i; simp [vec,coords]
@[simp] theorem coords_vec (p : Point) : coords (vec p) = p := by
  funext ⟨i,b⟩; cases b <;> simp [vec,coords]

theorem vec_add (a c : Point) : vec (a+c) = vec a + vec c := by
  funext i
  simp [vec]
  ring
theorem vec_scale (s : ℝ) (a : Point) : vec (s • a) = s • vec a := by
  funext i
  simp [vec,Complex.real_smul]
  ring

theorem vec_ne {a : Point} (ha : 0 < ‖a‖) : vec a ≠ 0 := by
  intro h
  have hz : a = 0 := by rw [← coords_vec a,h]; ext; simp [coords]
  exact ha.ne' (by simp [hz])

theorem vec_factor {a : LocalVec} (ha : a ≠ 0) :
    ∃ p : Point, ‖p‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ a = r • vec p := by
  have hn : coords a ≠ 0 := by
    intro h
    apply ha
    rw [← vec_coords a,h]
    ext; simp [vec]
  let r := ‖coords a‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  refine ⟨r⁻¹ • coords a, ?_, r, hr, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  · rw [vec_scale,vec_coords,smul_inv_smul₀ hr.ne']

#print axioms mesh_cover
end Qutrit
