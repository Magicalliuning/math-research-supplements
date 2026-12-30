import EndpointGame
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Single-seed mixed trials. No off-range data from the endpoint vector
are used once the seed is formed. -/
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def space (K : E →ₗ[ℝ] E) (h : E) (n : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin n => (K ^ (i : ℕ)) h)

theorem space_le (K : E →ₗ[ℝ] E) (h : E) {m n : ℕ} (hm : m ≤ n) :
    space K h m ≤ space K h n := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩,rfl⟩

theorem seed_mem (K : E →ₗ[ℝ] E) (h : E) (n : ℕ) : h ∈ space K h (n+1) := by
  apply Submodule.subset_span
  exact ⟨⟨0,Nat.zero_lt_succ n⟩,by simp⟩

theorem shift_mem (K : E →ₗ[ℝ] E) (h : E) {n : ℕ} {u : E}
    (hu : u ∈ space K h n) : K u ∈ space K h (n+1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,by simp only [pow_succ']; rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem dim_le (K : E →ₗ[ℝ] E) (h : E) (n : ℕ) :
    Module.finrank ℝ (space K h n) ≤ n := by
  have hh := finrank_range_le_card (R := ℝ) (fun i : Fin n => (K ^ (i : ℕ)) h)
  rw [Fintype.card_fin] at hh
  exact hh

def vector (K : E →ₗ[ℝ] E) (h : E) (b : ℝ) : ℕ → E
  | 0 => 0
  | 1 => h
  | n+2 => (2:ℝ) • (K (vector K h b (n+1)) + cheb b (n+1) • h) - vector K h b n

def ritzTrial (K : E →ₗ[ℝ] E) (h : E) (b : ℝ) (n : ℕ) :=
  (cheb b n)⁻¹ • vector K h b n

theorem in_space (K : E →ₗ[ℝ] E) (h : E) (b : ℝ) (n : ℕ) :
    ritzTrial K h b n ∈ space K h n := by
  unfold ritzTrial
  apply Submodule.smul_mem
  induction n using Nat.twoStepInduction with
  | zero => exact Submodule.zero_mem _
  | one => exact seed_mem K h 0
  | more n hn hn1 =>
    rw [vector]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.add_mem _ (shift_mem K h hn1)
        (Submodule.smul_mem _ _ (seed_mem K h (n+1))))) (space_le K h (by omega : n ≤ n+2) hn)

theorem recurrence (K : E →ₗ[ℝ] E) (h : E) (b : ℝ) (n : ℕ) :
    cheb b n • h - b • vector K h b n + K (vector K h b n) = (wave K h n).1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,vector,wave]
  | one => simp [cheb,vector,wave_one]
  | more n hn hn1 =>
    rw [vector,cheb,wave_next,← hn1,← hn]
    simp only [map_smul,map_add,map_sub]
    module

def defectAt (K : E →ₗ[ℝ] E) (h : E) (b : ℝ) (u : E) := h - b • u + K u

theorem exact_residual (K : E →ₗ[ℝ] E) (h : E) {b : ℝ} (hb : 1 < b) (n : ℕ) :
    cheb b n • defectAt K h b (ritzTrial K h b n) = (wave K h n).1 := by
  rw [defectAt, smul_add,smul_sub,smul_comm (cheb b n) b,← map_smul,
    ritzTrial,smul_inv_smul₀ (grows hb n).1.ne',recurrence]

theorem compress_range (D P : Projector E) (z : E) (n : ℕ) :
    ∀ u ∈ space (twist D P) (P.f z) n, P.f u = u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    suffices ∀ m : ℕ, P.f ((twist D P ^ m) (P.f z)) = (twist D P ^ m) (P.f z) from this _
    intro m
    induction m with
    | zero => simp [P.idem]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, twist_eq, map_sub,map_smul,P.idem,ih]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,hx]

end Clone2.Bounds
