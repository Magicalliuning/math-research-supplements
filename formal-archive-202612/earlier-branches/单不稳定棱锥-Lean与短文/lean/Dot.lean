import Vertices
namespace Pyramid
open Finset
def radial (G p q : Vtx) : ℝ :=
  (p.1-G.1)*(q.1-p.1)+(p.2.1-G.2.1)*(q.2.1-p.2.1)+(p.2.2-G.2.2)*(q.2.2-p.2.2)
def strictVertex (V : Finset Vtx) (G p : Vtx) : Prop :=
  p ∈ V ∧ ∀ q ∈ V, p ≠ q → radial G p q < 0
def flipY (p : Vtx) : Vtx := (p.1,-p.2.1,p.2.2)
theorem reflected_dot (h : ℝ) (p q : Vtx) :
    radial (0,0,h/4) (flipY p) (flipY q) = radial (0,0,h/4) p q := by
  simp only [radial,flipY];ring
theorem vertices_mem (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) (p : Vtx) :
    p ∈ vertices k X Y a h ↔
    p = (a,0,h) ∨ (∃ i, i ≤ k ∧ p=upPoint X Y i) ∨ (∃ i, i ≤ k ∧ p=downPoint X Y i) := by
  simp only [vertices,mem_insert,mem_union,mem_image,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro (he|⟨i,hi,hp⟩|⟨i,hi,hp⟩)
    · exact .inl he
    · exact .inr (.inl ⟨i,hi,hp.symm⟩)
    · exact .inr (.inr ⟨i,hi,hp.symm⟩)
  · rintro (he|⟨i,hi,hp⟩|⟨i,hi,hp⟩)
    · exact .inl he
    · exact .inr (.inl ⟨i,hi,hp.symm⟩)
    · exact .inr (.inr ⟨i,hi,hp.symm⟩)

theorem flip_mem {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} {p : Vtx}
    (hp : p ∈ vertices k X Y a h) : flipY p ∈ vertices k X Y a h := by
  rw [vertices_mem] at hp ⊢
  rcases hp with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · left; simp [flipY]
  · exact .inr (.inr ⟨i,hi,rfl⟩)
  · exact .inr (.inl ⟨i,hi,by simp [flipY,upPoint,downPoint]⟩)

theorem flip_strict {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} {p : Vtx}
    (hp : strictVertex (vertices k X Y a h) (0,0,h/4) p) :
    strictVertex (vertices k X Y a h) (0,0,h/4) (flipY p) := by
  refine ⟨flip_mem hp.1,?_⟩
  intro q hq he
  have h2 : flipY (flipY q) = q := by simp [flipY]
  have hne : p ≠ flipY q := by intro h'; exact he ((congrArg flipY h').trans h2)
  have h' := hp.2 _ (flip_mem hq) hne
  rwa [← reflected_dot,h2] at h'

namespace Graph
variable {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h)
include g

theorem ynonneg (i : ℕ) (hi : i ≤ k) : 0 ≤ Y i := by
  by_cases h0 : i=0
  · simpa [h0] using g.y0
  rcases eq_or_lt_of_le hi with he|he
  · rw [he]; exact g.yk
  · exact (g.inside i (by omega) he).le

theorem all_upper (i : ℕ) (hi : i ≤ k) (hc : corner k X Y a h i)
    (j : ℕ) (hj : j ≤ k) (hne : i ≠ j) :
    block (X i) (Y i) (X j) (Y j) < 0 := by
  have hy := g.ynonneg i hi
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hik : i < k := by omega
    by_cases he : j=i+1
    · subst j;exact hc.2.1 hik
    have h1 := mul_le_mul_of_nonneg_left (g.sides i hik j hj hne.symm he).le hy
    have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr (g.strictX i j hij hj)) (hc.2.1 hik)
    apply neg_of_mul_neg_right _ (sub_nonneg.mpr (g.inc i hik).le)
    unfold block at *
    linarith only [h1,h2]
  · cases i with
    | zero => omega
    | succ i =>
      by_cases he : j=i
      · subst j; exact hc.1 i rfl
      have h1 := mul_le_mul_of_nonneg_left (g.sides i hi j hj he hne.symm).le hy
      have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr (g.strictX _ _ hji hi)) (hc.1 i rfl)
      apply neg_of_mul_neg_right _ (sub_nonneg.mpr (g.inc i hi).le)
      unfold block at *
      linarith only [h1,h2]

theorem corner_iff (i : ℕ) (hi : i ≤ k) :
    corner k X Y a h i ↔ strictVertex (vertices k X Y a h) (0,0,h/4) (upPoint X Y i) := by
  constructor
  · intro hc
    refine ⟨(vertices_mem _ _ _ _ _ _).mpr (.inr (.inl ⟨i,hi,rfl⟩)),?_⟩
    intro q hq hne
    rw [vertices_mem] at hq
    rcases hq with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · have ht := hc.2.2
      simp only [radial,upPoint,sub_zero]
      unfold block at ht
      linarith
    · have hij : i ≠ j := by rintro rfl; exact hne rfl
      simpa [radial,upPoint,block] using (g.all_upper i hi hc j hj hij)
    · by_cases he : i=j
      · subst j
        have hn : Y i ≠ 0 := by
          intro h'
          exact hne (by simp [upPoint,downPoint,h'])
        simp only [radial,upPoint,downPoint]
        nlinarith [sq_pos_of_ne_zero hn]
      · have hb := g.all_upper i hi hc j hj he
        unfold block at hb
        simp only [radial,upPoint,downPoint]
        linarith only [hb,mul_nonneg (g.ynonneg i hi) (g.ynonneg j hj)]
  · intro hu
    have hr : ∀ j, j ≤ k → i ≠ j → block (X i) (Y i) (X j) (Y j) < 0 := by
      intro j hj hne
      have hm := (vertices_mem k X Y a h (upPoint X Y j)).mpr (.inr (.inl ⟨j,hj,rfl⟩))
      have ht := hu.2 _ hm (fun he => hne (g.injX i j hi hj (congrArg Prod.fst he)))
      simpa [radial,upPoint,block] using ht
    refine ⟨fun j hj => hr j (by omega) (by omega), fun hik => hr _ hik (by omega),?_⟩
    have hm := (vertices_mem k X Y a h (a,0,h)).mpr (.inl rfl)
    have ht := hu.2 _ hm (fun he => g.height.ne (congrArg (fun q : Vtx => q.2.2) he))
    simp only [radial,upPoint] at ht
    unfold block;linarith only [ht]
end Graph
#print axioms reflected_dot
#print axioms vertices_mem
#print axioms flip_mem
#print axioms flip_strict
#print axioms Graph.ynonneg
#print axioms Graph.all_upper
#print axioms Graph.corner_iff
end Pyramid
