import CutGap
import ExtensionHeight
import JoinSplit
import Mathlib.Tactic.FieldSimp

/-! A necessary condition on variable two-terminal extensions at a fixed pair.
The ratio of successive split probabilities lies in a band indexed by the
minimum edge cut of the extension. All probabilities below are rational. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {k l n : ℕ} {f : Fin k ↪ Fin n} {j : Fin l ↪ Fin n}
variable {a b : Fin k} {s t : Fin l} {H : Graph k} {K : Graph l}

def beta (G : Graph n) (u v : Fin n) : ℚ := spl G u v / total G

theorem growth (F : Frame f j a b s t) (hne : a ≠ b) (hK : ¬ K.Adj s t) :
    beta (H.map f ⊔ K.map j) (f a) (f b) = beta H a b * beta K s t := by
  have hd := frame_disjoint F H hK
  have ht : total (H.map f ⊔ K.map j) = total H * total K := by
    unfold total
    exact_mod_cast joined_total hd
  unfold beta spl
  rw [split_product F hne hK, ht, Nat.cast_mul, div_mul_div_comm]

private lemma band_aux (C B N D M A : ℚ)
    (hb : 0 ≤ B) (hw : C + B ≤ N)
    (hn : 0 < N) (hd : 0 < D) (hm : 0 < M) (ha : 0 ≤ A)
    (hs : (D*B-N)^2 ≤ 2*D^2*N*(N-C-B))
    (he : M*(B+C) + 2*A*C = M*N) :
    (B/N - 1/D)^2 ≤ 4 * (A/M) := by
  have h₁ : M * (N-C-B) = 2*A*C := by linarith
  have h₂ : M * (D*B-N)^2 ≤ 4*A*N^2*D^2 := by
    calc
      _ ≤ M * (2*D^2*N*(N-C-B)) := mul_le_mul_of_nonneg_left hs hm.le
      _ = (2*D^2*N)*(2*A*C) := by rw [← h₁]; ring
      _ ≤ (2*D^2*N)*(2*A*N) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (show C ≤ N by linarith) (by positivity))
          (by positivity)
      _ = _ := by ring
  field_simp
  linarith

theorem extension_band (F : Frame f j a b s t) (hd : Disjoint (H.map f) (K.map j))
    (hH : IsHalfConnected H) (hG : IsHalfConnected (H.map f ⊔ K.map j))
    {r : ℕ} (hr : 0 < r) (hm : MinCut K s t r) :
    (beta K s t - 1/(2:ℚ)^r)^2 ≤ 4 * beta H a b := by
  obtain ⟨_,hb,hw⟩ := mass_bounds K s t
  exact band_aux _ _ _ _ _ _ hb hw (total_pos K) (by positivity)
    (total_pos H) (mass_bounds H a b).2.1 (near_power K s t hr hm) (by
      unfold total spl conn
      exact_mod_cast extension_counts F hd hH hG)

theorem half_to_half (F : Frame f j a b s t) (hne : a ≠ b) (hK : ¬K.Adj s t)
    (hH : IsHalfConnected H) (hG : IsHalfConnected (H.map f ⊔ K.map j))
    {r : ℕ} (hr : 0 < r) (hm : MinCut K s t r) :
    (beta (H.map f ⊔ K.map j) (f a) (f b) - beta H a b / (2:ℚ)^r)^2 ≤
      4 * (beta H a b)^3 := by
  have hi := extension_band F (frame_disjoint F H hK) hH hG hr hm
  rw [growth F hne hK]
  have he : beta H a b * beta K s t - beta H a b / (2:ℚ)^r =
      beta H a b * (beta K s t - 1/(2:ℚ)^r) := by rw [mul_sub, mul_one_div]
  rw [he, mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  exact le_of_eq (by ring)

#print axioms growth
#print axioms extension_band
#print axioms half_to_half
end OMA.S_half_connected_spanning_subgraphs.CutFlower
