import WindowCounts
/-!
# Forced-prefix saturation and sharp decimal length upper bound on A303462

Liuning Peng (Magicalliuning), with Antigravity (continuing from OpenAI Codex).
Uses `crop`, `Painted.forced`, and `Painted.free` from `Repaint.lean`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Forced-prefix saturation bound: at any offset `o` and half-window length `v ≥ 1`,
at most `2 * N / 10^(v - 1)` distinct pairs `(forcedWindow p o v, (cut p + o) % 2)`
occur among terms `p < N` with room `o + 2*v + 2 ≤ (W p).length`.
Each realized pair forces `10^(v - 1)` distinct earlier terms `(i, par)` in `range N × Fin 2`. -/
theorem forced_prefix_saturation_bound {N o v : ℕ} (vpos : 0 < v) :
    (((Finset.range N).filter fun p => o + 2 * v + 2 ≤ (W p).length).image
      (fun p => (forcedWindow p o v, (⟨(cut p + o) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)))).card *
      10 ^ (v - 1) ≤ 2 * N := by
  let S := (Finset.range N).filter fun p => o + 2 * v + 2 ≤ (W p).length
  let U := S.image fun p =>
    (forcedWindow p o v, (⟨(cut p + o) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
  have hrep : ∀ z ∈ U, ∃ p ∈ S,
      (forcedWindow p o v, (⟨(cut p + o) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = z := by
    intro z hz
    exact Finset.mem_image.mp hz
  let rep (z : (Fin v → ℕ) × Fin 2) : ℕ :=
    if h : z ∈ U then Classical.choose (hrep z h) else 0
  have rep_spec {z} (hz : z ∈ U) :
      rep z ∈ S ∧
      forcedWindow (rep z) o v = z.1 ∧
      (cut (rep z) + o) % 2 = z.2.val := by
    have h := Classical.choose_spec (hrep z hz)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [rep, hz, ↓reduceDIte] using h.1
    · simpa only [rep, hz, ↓reduceDIte] using congrArg Prod.fst h.2
    · simpa only [rep, hz, ↓reduceDIte] using congrArg Fin.val (congrArg Prod.snd h.2)
  let dom := U ×ˢ (Finset.univ : Finset (Fin (v - 1) → Fin 10))
  let cod := (Finset.range N) ×ˢ (Finset.univ : Finset (Fin 2))
  have hdom : dom.card = U.card * 10 ^ (v - 1) := by
    simp [dom, Finset.card_product]
  have hcod : cod.card = 2 * N := by
    simp [cod, Finset.card_product, mul_comm]
  have hex : ∀ x : ((Fin v → ℕ) × Fin 2) × (Fin (v - 1) → Fin 10),
      x ∈ dom → ∃ i < rep x.1, Painted (rep x.1) o v i x.2 := by
    intro x hx
    have hz : x.1 ∈ U := (Finset.mem_product.mp hx).1
    exact crop vpos (Finset.mem_filter.mp (rep_spec hz).1).2 x.2
  let pick (x : ((Fin v → ℕ) × Fin 2) × (Fin (v - 1) → Fin 10)) : ℕ :=
    if h : x ∈ dom then Classical.choose (hex x h) else 0
  have pick_spec {x} (hx : x ∈ dom) :
      pick x < rep x.1 ∧ Painted (rep x.1) o v (pick x) x.2 := by
    simpa only [pick, hx, ↓reduceDIte] using Classical.choose_spec (hex x hx)
  have hcard : dom.card ≤ cod.card := by
    apply Finset.card_le_card_of_injOn (fun x => (pick x, x.1.2))
    · intro x hx
      have hz : x.1 ∈ U := (Finset.mem_product.mp hx).1
      have hp : rep x.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp (rep_spec hz).1).1
      have hlt : pick x < rep x.1 := (pick_spec hx).1
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hlt.trans hp), Finset.mem_univ _⟩
    · intro x hx y hy hxy
      have hpick : pick x = pick y := (Prod.mk.inj hxy).1
      have hpar : x.1.2 = y.1.2 := (Prod.mk.inj hxy).2
      have hzx : x.1 ∈ U := (Finset.mem_product.mp hx).1
      have hzy : y.1 ∈ U := (Finset.mem_product.mp hy).1
      have hsx := rep_spec hzx
      have hsy := rep_spec hzy
      have hpx := (pick_spec hx).2
      have hpy := (pick_spec hy).2
      rw [hpick] at hpx
      have hu : x.1.1 = y.1.1 := by
        funext j
        rw [← hsx.2.1, ← hsy.2.1]
        unfold forcedWindow
        rw [← hpx.forced j, ← hpy.forced j, hsx.2.2, hsy.2.2, congrArg Fin.val hpar]
      have hz_eq : x.1 = y.1 := Prod.ext hu hpar
      have hf_eq : x.2 = y.2 := by
        rw [hz_eq] at hpx
        exact painted_free_eq hpx hpy
      exact Prod.ext hz_eq hf_eq
  rwa [hdom, hcod] at hcard

/-- Single-term base-10 upper bound on digit length: every `p ≥ 1` satisfies
`10^(((W p).length - 2) / 2 - 1) ≤ p`, improving the binary bound
`2 * Nat.log 2 p + 7` to `2 * Nat.log 10 p + 5`. -/
theorem length_le_two_log10 {p : ℕ} (_hp : 0 < p) :
    (W p).length ≤ 2 * Nat.log 10 p + 5 := by
  by_cases hsmall : (W p).length < 4
  · omega
  let v := ((W p).length - 2) / 2
  have vpos : 0 < v := by dsimp [v]; omega
  have hroom : 0 + 2 * v + 2 ≤ (W p).length := by dsimp [v]; omega
  have hex : ∀ f : Fin (v - 1) → Fin 10, ∃ i < p, Painted p 0 v i f :=
    fun f => crop vpos hroom f
  let pick (f : Fin (v - 1) → Fin 10) : ℕ := Classical.choose (hex f)
  have pick_spec (f : Fin (v - 1) → Fin 10) : pick f < p ∧ Painted p 0 v (pick f) f :=
    Classical.choose_spec (hex f)
  have hcard : (Finset.univ : Finset (Fin (v - 1) → Fin 10)).card ≤ (Finset.range p).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro f _
      exact Finset.mem_range.mpr (pick_spec f).1
    · intro f _ g _ heq
      have hf := (pick_spec f).2
      have hg := (pick_spec g).2
      rw [heq] at hf
      exact painted_free_eq hf hg
  have hpow : 10 ^ (v - 1) ≤ p := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_range] using hcard
  have hlog : v - 1 ≤ Nat.log 10 p := Nat.le_log_of_pow_le (by decide) hpow
  dsimp [v] at hlog
  omega

/-- Combined with `base` and `length_le_two_log10`, any term `p ≥ 1` has at most
`2 * Nat.log 10 p + 5` digits, so `cut N` is bounded by `N * (2 * Nat.log 10 N + 5)`. -/
theorem cut_le_log10 (N : ℕ) : cut N ≤ N * (2 * Nat.log 10 N + 5) := by
  induction N with
  | zero => simp [cut0]
  | succ k ih =>
    rw [add]
    have hmono : Nat.log 10 k ≤ Nat.log 10 (k + 1) := Nat.log_mono_right (Nat.le_succ k)
    have hstep : (W k).length ≤ 2 * Nat.log 10 (k + 1) + 5 := by
      by_cases hk : k = 0
      · subst hk
        have h0 := cap 0
        rw [cut0] at h0
        omega
      · exact (length_le_two_log10 (by omega)).trans (by omega)
    have hk_le : k * (2 * Nat.log 10 k + 5) ≤ k * (2 * Nat.log 10 (k + 1) + 5) :=
      Nat.mul_le_mul_left k (by omega)
    rw [Nat.succ_mul]
    omega

end
end Suffix303
#print axioms Suffix303.forced_prefix_saturation_bound
#print axioms Suffix303.length_le_two_log10
#print axioms Suffix303.cut_le_log10
