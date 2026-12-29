import Repaint
/-!
# Recoverability counting bounds and multiscale free-digit windows on A303462

Liuning Peng (Magicalliuning), with Antigravity (continuing from OpenAI Codex).
Uses `Painted.crop`, `Painted.free`, `Painted.forced`, and `Painted.recover`
from `Repaint.lean`, together with `projection_density` from `Peaks.lean`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- The `v - 1` mutable free digits of term `p` inside `[o, o + 2*v)`. -/
def freeDigits (p o v : ℕ) : Fin (v - 1) → Fin 10 :=
  fun j => ⟨(W p).getD (o + 2 * (j.val + 1) + (1 - (cut p + o) % 2)) 0, word_bound _ _⟩

/-- The half-scale forced window recovered from a painted output. -/
def forcedWindow (p o v : ℕ) : Fin v → ℕ :=
  windowAt ((cut p + o + 1) / 2) v

theorem spare_one_zero {p : ℕ} (pos : 0 < (W p).length) (cb : cutBack p = 1) :
    spare p 1 = ⟨0, by decide⟩ := by
  apply Fin.ext
  change (W p).getD (keepLen p + 1) 0 = 0
  have eq : keepLen p + 1 = (W p).length := by unfold keepLen; omega
  rw [eq, List.getD_eq_default _ _ le_rfl]

theorem painted_window_eq {p q o v i : ℕ} {f g : Fin (v - 1) → Fin 10}
    (h : Painted p o v i f) (h' : Painted q o v i g)
    (par : (cut p + o) % 2 = (cut q + o) % 2)
    (eqFree : freeDigits p o v = freeDigits q o v) :
    windowAt (cut p + o) (2 * v) = windowAt (cut q + o) (2 * v) := by
  have hp_in := h.inner
  have hq_in := h'.inner
  have hp_sp := h.space
  have hq_sp := h'.space
  funext t
  change D (cut p + o + t.val) = D (cut q + o + t.val)
  rw [Nat.add_assoc, Nat.add_assoc (cut q), digit p _ (by omega), digit q _ (by omega)]
  by_cases fixed : t.val < 2 ∨ (cut p + (o + t.val)) % 2 = 0
  · have e := (h.copy (o + t.val) (by omega)).symm.trans (h'.copy (o + t.val) (by omega))
    rw [update, if_neg (by omega), update, if_neg (by omega)] at e
    exact e
  · let j : Fin (v - 1) := ⟨t.val / 2 - 1, by omega⟩
    have hj : o + t.val = o + 2 * (j.val + 1) + (1 - (cut p + o) % 2) := by dsimp [j]; omega
    have hj' : o + t.val = o + 2 * (j.val + 1) + (1 - (cut q + o) % 2) := by
      rw [← par]; exact hj
    have e := congrArg Fin.val (congrFun eqFree j)
    change (W p).getD (o + 2 * (j.val + 1) + (1 - (cut p + o) % 2)) 0 =
      (W q).getD (o + 2 * (j.val + 1) + (1 - (cut q + o) % 2)) 0 at e
    rwa [← hj, ← hj'] at e

theorem painted_forced_eq {p q o v i : ℕ} {f g : Fin (v - 1) → Fin 10}
    (h : Painted p o v i f) (h' : Painted q o v i g)
    (par : (cut p + o) % 2 = (cut q + o) % 2) :
    forcedWindow p o v = forcedWindow q o v := by
  funext j
  unfold forcedWindow
  rw [← h.forced j, ← h'.forced j, par]

theorem painted_free_eq {p o v i : ℕ} {f g : Fin (v - 1) → Fin 10}
    (h : Painted p o v i f) (h' : Painted p o v i g) : f = g := by
  funext j
  apply Fin.ext
  rw [← h.free j, ← h'.free j]

/-- Core recoverability counting bound.
Any property `Bad` of `(forcedWindow, freeDigits)` whose `freeDigits` fiber
over every fixed forced window has cardinality at most `M` can hold for at most
`220 * N * M / 10^(v - 1)` terms below `N` having room for `[o, o + 2*v + 2)`. -/
theorem free_fiber_bound {N o v M : ℕ} (vpos : 0 < v)
    (Bad : (Fin v → ℕ) → (Fin (v - 1) → Fin 10) → Prop)
    (hM : ∀ u : Fin v → ℕ, (Finset.univ.filter (fun g => Bad u g)).card ≤ M) :
    ((Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)).card *
      10 ^ (v - 1) ≤ 220 * N * M := by
  let S := (Finset.range N).filter fun p =>
    o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)
  let dom : Finset (ℕ × (Fin (v - 1) → Fin 10)) := S ×ˢ Finset.univ
  have dom_card : dom.card = S.card * 10 ^ (v - 1) := by
    simp [dom, Finset.card_product]
  let cod : Finset (ℕ × Fin 2 × (Fin 10 ⊕ (Fin 2 → Fin 10))) :=
    (Finset.range N) ×ˢ (Finset.univ ×ˢ Finset.univ)
  have cod_card : cod.card = 220 * N := by
    simp only [cod, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_fun]
    ring
  have ex : ∀ x : ℕ × (Fin (v - 1) → Fin 10),
      x ∈ dom → ∃ i < x.1, Painted x.1 o v i x.2 := by
    intro x hx
    have hp : x.1 ∈ S := (Finset.mem_product.mp hx).1
    exact crop vpos (Finset.mem_filter.mp hp).2.1 x.2
  let pick (x : ℕ × (Fin (v - 1) → Fin 10)) : ℕ :=
    if h : x ∈ dom then Classical.choose (ex x h) else 0
  have pick_spec {x} (hx : x ∈ dom) : pick x < x.1 ∧ Painted x.1 o v (pick x) x.2 := by
    simpa [pick, hx] using Classical.choose_spec (ex x hx)
  let tagSpare (p : ℕ) : Fin 10 ⊕ (Fin 2 → Fin 10) :=
    if cutBack p = 1 then Sum.inl (spare p 0) else Sum.inr (spare p)
  let key (x : ℕ × (Fin (v - 1) → Fin 10)) : ℕ × Fin 2 × (Fin 10 ⊕ (Fin 2 → Fin 10)) :=
    (pick x, ⟨(cut x.1 + o) % 2, Nat.mod_lt _ (by decide)⟩, tagSpare x.1)
  have maps : ∀ x ∈ dom, key x ∈ cod := by
    intro x hx
    have hp : x.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1
    have hlt := (pick_spec hx).1
    simp only [cod, key, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  have fiber : ∀ b ∈ cod, (dom.filter fun x => key x = b).card ≤ M := by
    intro b _
    let F := dom.filter fun x => key x = b
    by_cases hne : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_dom : x₀ ∈ dom := (Finset.mem_filter.mp hx₀).1
      have hx₀_key : key x₀ = b := (Finset.mem_filter.mp hx₀).2
      have hx₀_paint := (pick_spec hx₀_dom).2
      let u := forcedWindow x₀.1 o v
      have hcard : F.card ≤ (Finset.univ.filter fun g => Bad u g).card := by
        apply Finset.card_le_card_of_injOn (fun x => freeDigits x.1 o v)
        · intro x hx
          have hx_dom : x ∈ dom := (Finset.mem_filter.mp hx).1
          have hx_eq : key x = key x₀ := (Finset.mem_filter.mp hx).2.trans hx₀_key.symm
          have hpick : pick x = pick x₀ := congrArg Prod.fst hx_eq
          have hpar : (cut x.1 + o) % 2 = (cut x₀.1 + o) % 2 :=
            congrArg Fin.val (congrArg (fun z => z.2.1) hx_eq)
          have hx_paint := (pick_spec hx_dom).2
          rw [hpick] at hx_paint
          have hu : forcedWindow x.1 o v = u := painted_forced_eq hx_paint hx₀_paint hpar
          have hbad := (Finset.mem_filter.mp (Finset.mem_product.mp hx_dom).1).2.2
          rw [hu] at hbad
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
        · intro x hx y hy hfg
          have hx_dom : x ∈ dom := (Finset.mem_filter.mp hx).1
          have hy_dom : y ∈ dom := (Finset.mem_filter.mp hy).1
          have hxy : key x = key y :=
            (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
          have hpick : pick x = pick y := congrArg Prod.fst hxy
          have hpar : (cut x.1 + o) % 2 = (cut y.1 + o) % 2 :=
            congrArg Fin.val (congrArg (fun z => z.2.1) hxy)
          have hsp : tagSpare x.1 = tagSpare y.1 := congrArg (fun z => z.2.2) hxy
          have hx_paint := (pick_spec hx_dom).2
          have hy_paint := (pick_spec hy_dom).2
          rw [hpick] at hx_paint
          have hcbx : cutBack x.1 = 1 ∨ cutBack x.1 = 2 := by unfold cutBack; omega
          have hcby : cutBack y.1 = 1 ∨ cutBack y.1 = 2 := by unfold cutBack; omega
          have hback : cutBack x.1 = cutBack y.1 := by
            unfold tagSpare at hsp
            rcases hcbx with hx1 | hx2 <;> rcases hcby with hy1 | hy2
            · exact hx1.trans hy1.symm
            · simp [hx1, hy2] at hsp
            · simp [hx2, hy1] at hsp
            · exact hx2.trans hy2.symm
          have hextra : spare x.1 = spare y.1 := by
            unfold tagSpare at hsp
            rcases hcbx with hx1 | hx2
            · have hy1 : cutBack y.1 = 1 := hback.symm.trans hx1
              simp only [hx1, hy1, ↓reduceIte, Sum.inl.injEq] at hsp
              funext j
              fin_cases j
              · exact hsp
              · exact (spare_one_zero (by have := hx_paint.space; omega) hx1).trans
                  (spare_one_zero (by have := hy_paint.space; omega) hy1).symm
            · have hy2 : cutBack y.1 = 2 := hback.symm.trans hx2
              simpa [hx2, hy2] using hsp
          have hwin := painted_window_eq hx_paint hy_paint hpar hfg
          have hpq : x.1 = y.1 := Painted.recover hx_paint hy_paint hback hextra hwin
          have h2 : x.2 = y.2 := by
            cases x; cases y
            dsimp only at hpq
            subst hpq
            exact painted_free_eq hx_paint hy_paint
          exact Prod.ext hpq h2
      exact hcard.trans (hM u)
    · change F.card ≤ M
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have bound := Finset.card_le_mul_card_image_of_maps_to maps M fiber
  rw [dom_card, cod_card] at bound
  simpa only [mul_comm M, mul_left_comm] using bound

/-- Special case: an arbitrary subset `G` of the `v - 1` free digits at offset `o`. -/
theorem free_pattern_bound {N o v : ℕ} (vpos : 0 < v)
    (G : Finset (Fin (v - 1) → Fin 10)) :
    ((Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ freeDigits p o v ∈ G).card *
      10 ^ (v - 1) ≤ 220 * N * G.card := by
  have h := free_fiber_bound (N := N) (o := o) (v := v) (M := G.card) vpos
    (fun _ g => g ∈ G) fun _ => by
      apply Finset.card_le_card
      intro g hg
      exact ((@Finset.mem_filter _ (fun g => g ∈ G)
        (fun a => Classical.propDecidable (a ∈ G)) _ g).mp hg).2
  convert h using 3
  ext p
  simp only [Finset.mem_filter]

/-- Repetition upper bound for a fixed full window `w` of length `2*v` at offset `o`. -/
theorem window_repetition_bound {N o v : ℕ} (vpos : 0 < v) (w : Fin (2 * v) → ℕ) :
    ((Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ windowAt (cut p + o) (2 * v) = w).card *
      10 ^ (v - 1) ≤ 220 * N := by
  let S := (Finset.range N).filter fun p =>
    o + 2 * v + 2 ≤ (W p).length ∧ windowAt (cut p + o) (2 * v) = w
  let dom : Finset (ℕ × (Fin (v - 1) → Fin 10)) := S ×ˢ Finset.univ
  have dom_card : dom.card = S.card * 10 ^ (v - 1) := by
    simp [dom, Finset.card_product]
  let cod : Finset (ℕ × Fin 2 × (Fin 10 ⊕ (Fin 2 → Fin 10))) :=
    (Finset.range N) ×ˢ (Finset.univ ×ˢ Finset.univ)
  have cod_card : cod.card = 220 * N := by
    simp only [cod, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_fun]
    ring
  have ex : ∀ x : ℕ × (Fin (v - 1) → Fin 10),
      x ∈ dom → ∃ i < x.1, Painted x.1 o v i x.2 := by
    intro x hx
    exact crop vpos (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2.1 x.2
  let pick (x : ℕ × (Fin (v - 1) → Fin 10)) : ℕ :=
    if h : x ∈ dom then Classical.choose (ex x h) else 0
  have pick_spec {x} (hx : x ∈ dom) : pick x < x.1 ∧ Painted x.1 o v (pick x) x.2 := by
    simpa [pick, hx] using Classical.choose_spec (ex x hx)
  let tagSpare (p : ℕ) : Fin 10 ⊕ (Fin 2 → Fin 10) :=
    if cutBack p = 1 then Sum.inl (spare p 0) else Sum.inr (spare p)
  let key (x : ℕ × (Fin (v - 1) → Fin 10)) : ℕ × Fin 2 × (Fin 10 ⊕ (Fin 2 → Fin 10)) :=
    (pick x, ⟨(cut x.1 + o) % 2, Nat.mod_lt _ (by decide)⟩, tagSpare x.1)
  have bound : dom.card ≤ cod.card := by
    apply Finset.card_le_card_of_injOn key
    · intro x hx
      have hp : x.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1
      have hlt := (pick_spec hx).1
      simp only [cod, key, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true]
      exact hlt.trans hp
    · intro x hx y hy hxy
      have hpick : pick x = pick y := congrArg Prod.fst hxy
      have hsp : tagSpare x.1 = tagSpare y.1 := congrArg (fun z => z.2.2) hxy
      have hx_paint := (pick_spec hx).2
      have hy_paint := (pick_spec hy).2
      rw [hpick] at hx_paint
      have hcbx : cutBack x.1 = 1 ∨ cutBack x.1 = 2 := by unfold cutBack; omega
      have hcby : cutBack y.1 = 1 ∨ cutBack y.1 = 2 := by unfold cutBack; omega
      have hback : cutBack x.1 = cutBack y.1 := by
        unfold tagSpare at hsp
        rcases hcbx with hx1 | hx2 <;> rcases hcby with hy1 | hy2
        · exact hx1.trans hy1.symm
        · simp [hx1, hy2] at hsp
        · simp [hx2, hy1] at hsp
        · exact hx2.trans hy2.symm
      have hextra : spare x.1 = spare y.1 := by
        unfold tagSpare at hsp
        rcases hcbx with hx1 | hx2
        · have hy1 : cutBack y.1 = 1 := hback.symm.trans hx1
          simp only [hx1, hy1, ↓reduceIte, Sum.inl.injEq] at hsp
          funext j
          fin_cases j
          · exact hsp
          · exact (spare_one_zero (by have := hx_paint.space; omega) hx1).trans
              (spare_one_zero (by have := hy_paint.space; omega) hy1).symm
        · have hy2 : cutBack y.1 = 2 := hback.symm.trans hx2
          simpa [hx2, hy2] using hsp
      have hwx : windowAt (cut x.1 + o) (2 * v) = w :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2.2
      have hwy : windowAt (cut y.1 + o) (2 * v) = w :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2.2
      have hpq : x.1 = y.1 := Painted.recover hx_paint hy_paint hback hextra (hwx.trans hwy.symm)
      have h2 : x.2 = y.2 := by
        cases x; cases y
        dsimp only at hpq
        subst hpq
        exact painted_free_eq hx_paint hy_paint
      exact Prod.ext hpq h2
  rwa [dom_card, cod_card] at bound

/-- Summing `free_fiber_bound` over all legal offsets below `atScale s`. -/
theorem free_fiber_any_offset {s v M : ℕ} (vpos : 0 < v)
    (Bad : (Fin v → ℕ) → (Fin (v - 1) → Fin 10) → Prop)
    (hM : ∀ u : Fin v → ℕ, (Finset.univ.filter (fun g => Bad u g)).card ≤ M) :
    ((Finset.range (atScale s + 1)).filter fun p =>
      ∃ o, o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)).card *
      10 ^ (v - 1) ≤ 220 * (2 * s + 7) * (atScale s + 1) * M := by
  let off := Finset.range (2 * s + 7)
  let piece (o : ℕ) := (Finset.range (atScale s + 1)).filter fun p =>
    o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)
  have sub : ((Finset.range (atScale s + 1)).filter fun p =>
      ∃ o, o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)) ⊆
      off.biUnion piece := by
    intro p hp
    obtain ⟨hpr, o, hspace, hbad⟩ := Finset.mem_filter.mp hp
    have ple : p ≤ 2 ^ s := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)).trans (Nat.findGreatest_le _)
    have hw := width_by_index ple
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hpr, hspace, hbad⟩⟩
  calc
    _ ≤ (off.biUnion piece).card * 10 ^ (v - 1) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    _ ≤ (∑ o ∈ off, (piece o).card) * 10 ^ (v - 1) :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ o ∈ off, (piece o).card * 10 ^ (v - 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _o ∈ off, (220 * (atScale s + 1) * M) :=
      Finset.sum_le_sum (fun o _ => free_fiber_bound vpos Bad hM)
    _ = (2 * s + 7) * (220 * (atScale s + 1) * M) := by
      simp [off, Finset.sum_const, smul_eq_mul]
    _ = 220 * (2 * s + 7) * (atScale s + 1) * M := by ring

/-- Fixed window repetition upper bound allowing any internal offset below `atScale s`. -/
theorem window_anywhere_bound {s v : ℕ} (vpos : 0 < v) (w : Fin (2 * v) → ℕ) :
    ((Finset.range (atScale s + 1)).filter fun p =>
      ∃ o, o + 2 * v + 2 ≤ (W p).length ∧ windowAt (cut p + o) (2 * v) = w).card *
      10 ^ (v - 1) ≤ 220 * (2 * s + 7) * (atScale s + 1) := by
  let off := Finset.range (2 * s + 7)
  let piece (o : ℕ) := (Finset.range (atScale s + 1)).filter fun p =>
    o + 2 * v + 2 ≤ (W p).length ∧ windowAt (cut p + o) (2 * v) = w
  have sub : ((Finset.range (atScale s + 1)).filter fun p =>
      ∃ o, o + 2 * v + 2 ≤ (W p).length ∧ windowAt (cut p + o) (2 * v) = w) ⊆
      off.biUnion piece := by
    intro p hp
    obtain ⟨hpr, o, hspace, hwin⟩ := Finset.mem_filter.mp hp
    have ple : p ≤ 2 ^ s := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)).trans (Nat.findGreatest_le _)
    have hw := width_by_index ple
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hpr, hspace, hwin⟩⟩
  calc
    _ ≤ (off.biUnion piece).card * 10 ^ (v - 1) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    _ ≤ (∑ o ∈ off, (piece o).card) * 10 ^ (v - 1) :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ o ∈ off, (piece o).card * 10 ^ (v - 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _o ∈ off, (220 * (atScale s + 1)) :=
      Finset.sum_le_sum (fun o _ => window_repetition_bound vpos w)
    _ = (2 * s + 7) * (220 * (atScale s + 1)) := by
      simp [off, Finset.sum_const, smul_eq_mul]
    _ = 220 * (2 * s + 7) * (atScale s + 1) := by ring

/-- Avoiding any single digit `d` in the `v - 1` free digits decays as `(9/10)^(v - 1)`. -/
theorem free_avoid_digit_bound {N o v : ℕ} (vpos : 0 < v) (d : Fin 10) :
    ((Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ ∀ j : Fin (v - 1), freeDigits p o v j ≠ d).card *
      10 ^ (v - 1) ≤ 220 * N * 9 ^ (v - 1) := by
  let G : Finset (Fin (v - 1) → Fin 10) := Finset.univ.filter (fun g => ∀ j, g j ≠ d)
  have hG : G.card = 9 ^ (v - 1) := by
    let α := {c : Fin 10 // c ≠ d}
    have hα : Fintype.card α = 9 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin,
        show Fintype.card {x : Fin 10 // x = d} = 1 by simp]
    have e : G ≃ (Fin (v - 1) → α) :=
      { toFun := fun g j => ⟨g.val j, (Finset.mem_filter.mp g.property).2 j⟩
        invFun := fun f => ⟨fun j => (f j).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_fun, hα, Fintype.card_fin] at this
    exact this
  simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and, hG] using
    free_pattern_bound (N := N) (o := o) vpos G

/-- At most `10^L` terms in the entire sequence have fewer than `L` decimal digits. -/
theorem short_terms_card (N L : ℕ) :
    ((Finset.range N).filter fun p => (W p).length < L).card ≤ 10 ^ L := by
  have h := Finset.card_le_card_of_injOn (fun p => a (p + 1))
    (s := (Finset.range N).filter fun p => (W p).length < L)
    (t := Finset.range (10 ^ L))
    (fun p hp => by
      have hl : (Nat.digits 10 (a (p + 1))).length < L := by
        simpa [W, word] using (Finset.mem_filter.mp hp).2
      have hlt : a (p + 1) < 10 ^ (Nat.digits 10 (a (p + 1))).length :=
        Nat.lt_base_pow_length_digits (by decide : 1 < 10)
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hl.le)))
    (fun p _ q _ heq => same_word_index (by simp [W, heq]))
  simpa only [Finset.card_range] using h

/-- Lower bound on the length of the depth-`j` projection of term `p`. -/
theorem proj_len_lower (j p : ℕ) :
    (W p).length + 1 ≤ 2 ^ j * (project j (p + 1) - project j p + 1) := by
  induction j with
  | zero =>
    simp only [proj_zero, pow_zero, one_mul, add]
    omega
  | succ j ih =>
    have h1 := projected_next j p
    have h2 := projected_next j (p + 1)
    have hstep : project j (p + 1) - project j p + 1 ≤
        2 * (project (j + 1) (p + 1) - project (j + 1) p + 1) := by
      have hm : project j p ≤ project j (p + 1) := proj_mono j (Nat.le_succ p)
      omega
    calc
      (W p).length + 1 ≤ 2 ^ j * (project j (p + 1) - project j p + 1) := ih
      _ ≤ 2 ^ j * (2 * (project (j + 1) (p + 1) - project (j + 1) p + 1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (j + 1) * (project (j + 1) (p + 1) - project (j + 1) p + 1) := by
        rw [pow_succ]; ring

/-- Length-threshold corollary: `(W p).length ≥ 2^j * (2*v + 3)` guarantees a
depth-`j` projection of length at least `2*v + 2`. -/
theorem proj_has_room {j p v : ℕ} (hl : 2 ^ j * (2 * v + 3) ≤ (W p).length) :
    2 * v + 2 ≤ project j (p + 1) - project j p := by
  have h := proj_len_lower j p
  have hp : 0 < 2 ^ j := by positivity
  by_contra! hlt
  have : 2 ^ j * (project j (p + 1) - project j p + 1) ≤ 2 ^ j * (2 * v + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hlt2 : 2 ^ j * (2 * v + 2) < 2 ^ j * (2 * v + 3) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hp
  omega

/-- The unique old term containing `project j p`. -/
def projOwner (j p : ℕ) : ℕ :=
  Nat.findGreatest (fun q => cut q ≤ project j p) (project j p)

theorem projOwner_spec (j p : ℕ) :
    cut (projOwner j p) ≤ project j p ∧ project j p < cut (projOwner j p + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun q => cut q ≤ project j p)
      (Nat.zero_le _) (by rw [cut0]; exact Nat.zero_le _)
  · by_contra! h
    have e : projOwner j p + 1 ≤ project j p := (longer_tape _).trans h
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest e h)

theorem projOwner_contains {j p : ℕ} (clean : ¬Crosses j p) :
    cut (projOwner j p) ≤ project j p ∧ project j (p + 1) ≤ cut (projOwner j p + 1) := by
  have h := projOwner_spec j p
  exact ⟨h.1, le_of_not_gt (fun e => clean ⟨projOwner j p + 1, h.2, e⟩)⟩

theorem projOwner_le_atScale {j s p : ℕ} (js : j ≤ s) (hp : p < atScale s) :
    projOwner j p ≤ atScale (s - j) := by
  have lim : project j (atScale s) ≤ 2 ^ (s - j) := by
    rw [up_iff, ← pow_add, Nat.sub_add_cancel js]
    exact cut_le _
  have le : cut (projOwner j p) ≤ 2 ^ (s - j) :=
    (projOwner_spec j p).1.trans ((proj_mono j hp.le).trans lim)
  exact Nat.le_findGreatest ((longer_tape _).trans le) le

/-- Multiscale recoverability bound: among terms `p ∈ inside J (atScale s)` long
enough to have room `2*v + 2` at depth `j < J`, at most
`220 * (2*s + 7)^2 * (atScale (s - j) + 1) * M / 10^(v - 1)` can exhibit a `Bad`
window inside the projection at depth `j`. -/
theorem multiscale_bad_bound {J s j v M : ℕ} (js : J ≤ s) (hj : j < J) (vpos : 0 < v)
    (Bad : (Fin v → ℕ) → (Fin (v - 1) → Fin 10) → Prop)
    (hM : ∀ u : Fin v → ℕ, (Finset.univ.filter (fun g => Bad u g)).card ≤ M) :
    ((inside J (atScale s)).filter fun p =>
      2 ^ J * (2 * v + 3) ≤ (W p).length ∧
      Bad (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
          (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)).card *
      10 ^ (v - 1) ≤ 220 * (2 * s + 7) ^ 2 * (atScale (s - j) + 1) * M := by
  let S := (inside J (atScale s)).filter fun p =>
    2 ^ J * (2 * v + 3) ≤ (W p).length ∧
    Bad (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
        (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)
  let T := (Finset.range (atScale (s - j) + 1)).filter fun q =>
    ∃ o, o + 2 * v + 2 ≤ (W q).length ∧ Bad (forcedWindow q o v) (freeDigits q o v)
  have maps : ∀ p ∈ S, projOwner j p ∈ T := by
    intro p hp
    have hin : p ∈ inside J (atScale s) := (Finset.mem_filter.mp hp).1
    have hlen : 2 ^ J * (2 * v + 3) ≤ (W p).length := (Finset.mem_filter.mp hp).2.1
    have hbad := (Finset.mem_filter.mp hp).2.2
    have hpr : p < atScale s := Finset.mem_range.mp (Finset.mem_filter.mp hin).1
    have hclean : ¬Crosses j p := (Finset.mem_filter.mp hin).2 j hj.le
    have hcont := projOwner_contains hclean
    have hroom : 2 * v + 2 ≤ project j (p + 1) - project j p :=
      proj_has_room ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le)).trans hlen)
    have hspace : (project j p - cut (projOwner j p)) + 2 * v + 2 ≤ (W (projOwner j p)).length := by
      have := add (projOwner j p)
      omega
    have hq : projOwner j p < atScale (s - j) + 1 :=
      Nat.lt_succ_of_le (projOwner_le_atScale (by omega) hpr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, _, hspace, hbad⟩
  have fiber : ∀ q ∈ T, (S.filter fun p => projOwner j p = q).card ≤ 2 * s + 7 := by
    intro q hq
    have hq_le : q ≤ 2 ^ (s - j) :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)).trans
        (Nat.findGreatest_le _)
    have hw : (W q).length ≤ 2 * s + 7 := by
      have := width_by_index hq_le
      omega
    have hcard : (S.filter fun p => projOwner j p = q).card ≤ (W q).length := by
      have hsub := Finset.card_le_card_of_injOn (fun p => project j p - cut q)
        (s := S.filter fun p => projOwner j p = q)
        (t := Finset.range (W q).length)
        (fun p hp => by
          have ho : projOwner j p = q := (Finset.mem_filter.mp hp).2
          have hspec := projOwner_spec j p
          rw [ho] at hspec
          have := add q
          exact Finset.mem_range.mpr (by dsimp only; omega))
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have ho₁ : projOwner j p₁ = q := (Finset.mem_filter.mp hp₁).2
          have ho₂ : projOwner j p₂ = q := (Finset.mem_filter.mp hp₂).2
          have hs₁ := projOwner_spec j p₁; rw [ho₁] at hs₁
          have hs₂ := projOwner_spec j p₂; rw [ho₂] at hs₂
          have hdiff : project j p₁ - cut q = project j p₂ - cut q := heq
          have hp_eq : project j p₁ = project j p₂ := by omega
          have hlen₁ : 2 ^ J * (2 * v + 3) ≤ (W p₁).length :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
          have hlen₂ : 2 ^ J * (2 * v + 3) ≤ (W p₂).length :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
          have hr₁ := proj_has_room
            ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le)).trans hlen₁)
          have hr₂ := proj_has_room
            ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le)).trans hlen₂)
          rcases lt_trichotomy p₁ p₂ with hlt | he | hlt
          · have := proj_mono j (show p₁ + 1 ≤ p₂ from hlt); omega
          · exact he
          · have := proj_mono j (show p₂ + 1 ≤ p₁ from hlt); omega)
      simpa only [Finset.card_range] using hsub
    exact hcard.trans hw
  have hS : S.card ≤ (2 * s + 7) * T.card :=
    Finset.card_le_mul_card_image_of_maps_to maps (2 * s + 7) fiber
  have hT := free_fiber_any_offset (s := s - j) vpos Bad hM
  have hTw : T.card * 10 ^ (v - 1) ≤ 220 * (2 * s + 7) * (atScale (s - j) + 1) * M :=
    hT.trans (by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega)
  calc
    S.card * 10 ^ (v - 1) ≤ ((2 * s + 7) * T.card) * 10 ^ (v - 1) :=
      Nat.mul_le_mul_right _ hS
    _ = (2 * s + 7) * (T.card * 10 ^ (v - 1)) := by ring
    _ ≤ (2 * s + 7) * (220 * (2 * s + 7) * (atScale (s - j) + 1) * M) :=
      Nat.mul_le_mul_left _ hTw
    _ = 220 * (2 * s + 7) ^ 2 * (atScale (s - j) + 1) * M := by ring

/-- Combining `projection_density` with `multiscale_bad_bound`: for any fixed
depth `J ≥ 1` and any family of bad sets `Bad v` with exponentially small free
fibers, arbitrarily late scales `s` have at least `atScale s / (2*C)` terms in
`inside J (atScale s)` whose projections at EVERY depth `j < J` avoid `Bad`. -/
theorem multiscale_dense_good {J : ℕ} (Jpos : 0 < J)
    (Bad : ∀ v : ℕ, (Fin v → ℕ) → (Fin (v - 1) → Fin 10) → Prop)
    (M : ℕ → ℕ)
    (hM : ∀ v u, (Finset.univ.filter (fun g => Bad v u g)).card ≤ M v)
    (decay : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ v, 0 < v → (M v : ℝ) ≤ 2 * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1)) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ s > B,
      let v := Nat.sqrt s + 2
      atScale s ≤ 2 * C * ((inside J (atScale s)).filter fun p =>
        2 ^ J * (2 * v + 3) ≤ (W p).length ∧
        ∀ j < J, ¬ Bad v
          (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
          (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)).card := by
  obtain ⟨C, Cpos, hdens⟩ := projection_density J
  obtain ⟨ρ, ρpos, ρlt, hρ⟩ := decay
  refine ⟨C, Cpos, ?_⟩
  intro B
  have hdec : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ρ ^ n) Filter.atTop (nhds 0) := by
    have hinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨ρpos, ρlt⟩
    simpa only [inv_pow, inv_inv, div_eq_mul_inv] using
      tendsto_pow_const_div_const_pow_of_one_lt 4 hinv
  have hsmall_nat : ∀ᶠ s : ℕ in Filter.atTop,
      ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) < (1 : ℝ) / (4 * C) := by
    have hsqrt : Filter.Tendsto (fun s : ℕ => Nat.sqrt s + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      refine ⟨K * K, fun s hs => ?_⟩
      have := Nat.le_sqrt.mpr hs
      omega
    have hev := (hdec.comp hsqrt).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * C * (440 * J * 100))))
    filter_upwards [hev, Filter.eventually_ge_atTop 16] with s hs hs16
    have hs_le : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
      exact_mod_cast (show s ≤ (Nat.sqrt s + 1) ^ 2 by nlinarith)
    have h2s : (2 * (s : ℝ) + 7) ≤ 3 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ s := by exact_mod_cast hs16
      linarith
    have hsq : (2 * (s : ℝ) + 7) ^ 2 ≤ 9 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4 := by
      nlinarith
    have hcoeff : ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ) ≤
        (440 * J * 100 : ℝ) * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4 := by
      calc
        ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ)
            = (440 * (J : ℝ) * 2) * (2 * (s : ℝ) + 7) ^ 2 := by push_cast; ring
        _ ≤ (440 * (J : ℝ) * 2) * (9 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 18 * ((440 * (J : ℝ)) * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4) := by ring
        _ ≤ 100 * ((440 * (J : ℝ)) * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (440 * (J : ℝ) * 100) * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4 := by ring
    have := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ ρ ^ (Nat.sqrt s + 1))
    have hlt : ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 4 * ρ ^ (Nat.sqrt s + 1) <
        1 / (4 * C * (440 * J * 100)) := hs
    have hpos : (0 : ℝ) < 440 * J * 100 := by positivity
    have := mul_lt_mul_of_pos_left hlt hpos
    have hsimp : (440 * (J : ℝ) * 100) * (1 / (4 * C * (440 * J * 100))) = 1 / (4 * C) := by
      field_simp
    linarith
  have hshort_ev : ∀ᶠ s : ℕ in Filter.atTop,
      4 * C * (2 * s + 7) * 10 ^ (2 ^ J * (2 * (Nat.sqrt s + 2) + 3)) < 2 ^ s := by
    have hbase : Filter.Tendsto (fun s : ℕ => ((s : ℝ) ^ 2) / (2 : ℝ) ^ (s / 2))
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
      have h2 : Filter.Tendsto (fun s : ℕ => s / 2) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        exact fun K => ⟨2 * K, fun s hs => by omega⟩
      have h3 := (h1.comp h2).const_mul 9
      refine squeeze_zero_norm' ?_ (by simpa using h3)
      filter_upwards [Filter.eventually_ge_atTop 4] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by
        have : s ≤ 3 * (s / 2) := by omega
        exact_mod_cast this
      have hsq : (s : ℝ) ^ 2 ≤ 9 * ((s / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      change (s : ℝ) ^ 2 / (2 : ℝ) ^ (s / 2) ≤ 9 * (((s / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (s / 2))
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hdom : ∀ᶠ s : ℕ in Filter.atTop,
        8 * (2 ^ J * (2 * (Nat.sqrt s + 2) + 3)) ≤ s := by
      let A := 2 ^ J * 4
      let D := 2 ^ J * 14
      filter_upwards [Filter.eventually_ge_atTop ((8 * A + 1) ^ 2 + 8 * D + 16)] with s hs
      have hsq_le : 4 * A * Nat.sqrt s ≤ s / 2 := by
        have h2 : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
        have h3 : 8 * A < Nat.sqrt s := by
          have : (8 * A + 1) * (8 * A + 1) ≤ s := by
            rw [show (8 * A + 1) * (8 * A + 1) = (8 * A + 1) ^ 2 by ring]; omega
          have := Nat.le_sqrt.mpr this
          omega
        have hle_s : 8 * A * Nat.sqrt s ≤ s :=
          (Nat.mul_le_mul_right _ h3.le).trans h2
        have hdouble : 2 * (4 * A * Nat.sqrt s) = 8 * A * Nat.sqrt s := by ring
        omega
      have hlin : 4 * D ≤ s / 2 := by omega
      change 8 * (2 ^ J * (2 * (Nat.sqrt s + 2) + 3)) ≤ s
      have heq : 8 * (2 ^ J * (2 * (Nat.sqrt s + 2) + 3)) = 4 * A * Nat.sqrt s + 4 * D := by
        dsimp [A, D]; ring
      omega
    have hev2 := hbase.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (36 * C)))
    filter_upwards [hdom, hev2, Filter.eventually_ge_atTop 16] with s hs_dom hs_ev hs16
    have h10 : 10 ^ (2 ^ J * (2 * (Nat.sqrt s + 2) + 3)) ≤ 2 ^ (s / 2) := by
      let e := 2 ^ J * (2 * (Nat.sqrt s + 2) + 3)
      have h10_16 : 10 ^ e ≤ 16 ^ e := Nat.pow_le_pow_left (by decide) e
      have h16_2 : 16 ^ e = 2 ^ (4 * e) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
      rw [h16_2] at h10_16
      exact h10_16.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2split : 2 ^ (s / 2) * 2 ^ (s / 2) ≤ 2 ^ s := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hreal : (4 * (C : ℝ) * (2 * (s : ℝ) + 7)) < (2 : ℝ) ^ (s / 2) := by
      have hs_pos : (16 : ℝ) ≤ s := by exact_mod_cast hs16
      have hnum : (4 * (C : ℝ) * (2 * (s : ℝ) + 7)) ≤ 36 * (C : ℝ) * (s : ℝ) ^ 2 := by
        have hCnn : (0 : ℝ) ≤ C := by positivity
        have hs2 : 2 * (s : ℝ) + 7 ≤ 9 * (s : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 4 * (C : ℝ))]
      have hdiv : (s : ℝ) ^ 2 / (2 : ℝ) ^ (s / 2) < 1 / (36 * (C : ℝ)) := hs_ev
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hdiv
      linarith
    have hnat : 4 * C * (2 * s + 7) < 2 ^ (s / 2) := by exact_mod_cast hreal
    calc
      4 * C * (2 * s + 7) * 10 ^ (2 ^ J * (2 * (Nat.sqrt s + 2) + 3))
          ≤ 4 * C * (2 * s + 7) * 2 ^ (s / 2) := Nat.mul_le_mul_left _ h10
      _ < 2 ^ (s / 2) * 2 ^ (s / 2) := Nat.mul_lt_mul_of_pos_right hnat (by positivity)
      _ ≤ 2 ^ s := h2split
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (hsmall_nat.and (hshort_ev.and (Filter.eventually_ge_atTop (max (B + 1) (max J 16)))))
  obtain ⟨s, hs, hgood_card⟩ := hdens S₀
  obtain ⟨hbad_small, hshort_small, hB_J⟩ := hS₀ s hs.le
  have hsB : B < s := by
    have : B + 1 ≤ s := le_trans (le_max_left _ _) hB_J
    omega
  have hsJ : J ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB_J)
  have hs16 : 16 ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB_J)
  let v := Nat.sqrt s + 2
  let Good := (inside J (atScale s)).filter fun p =>
    2 ^ J * (2 * v + 3) ≤ (W p).length ∧
    ∀ j < J, ¬ Bad v
      (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
      (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)
  let Short := (Finset.range (atScale s)).filter fun p => (W p).length < 2 ^ J * (2 * v + 3)
  let BadAt (j : ℕ) := (inside J (atScale s)).filter fun p =>
    2 ^ J * (2 * v + 3) ≤ (W p).length ∧
    Bad v (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
          (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)
  have hcover : inside J (atScale s) ⊆ Good ∪ Short ∪ (Finset.range J).biUnion BadAt := by
    intro p hp
    by_cases hlen : 2 ^ J * (2 * v + 3) ≤ (W p).length
    · by_cases hall : ∀ j < J, ¬ Bad v
          (forcedWindow (projOwner j p) (project j p - cut (projOwner j p)) v)
          (freeDigits (projOwner j p) (project j p - cut (projOwner j p)) v)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hlen, hall⟩))
      · push Not at hall
        obtain ⟨j, hj, hbj⟩ := hall
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hp, hlen, hbj⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by omega⟩))
  have hcard_in : (inside J (atScale s)).card ≤
      Good.card + Short.card + ∑ j ∈ Finset.range J, (BadAt j).card := by
    calc
      (inside J (atScale s)).card
          ≤ (Good ∪ Short ∪ (Finset.range J).biUnion BadAt).card := Finset.card_le_card hcover
      _ ≤ (Good ∪ Short).card + ((Finset.range J).biUnion BadAt).card := Finset.card_union_le _ _
      _ ≤ Good.card + Short.card + ∑ j ∈ Finset.range J, (BadAt j).card :=
        Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have hShort_le : 4 * C * Short.card ≤ atScale s := by
    have h1 := short_terms_card (atScale s) (2 ^ J * (2 * v + 3))
    have hcap := capacity_scale s
    have h2 : 4 * C * (2 * s + 7) * Short.card < (atScale s + 1) * (2 * s + 7) :=
      calc
        4 * C * (2 * s + 7) * Short.card
            ≤ 4 * C * (2 * s + 7) * 10 ^ (2 ^ J * (2 * v + 3)) :=
              Nat.mul_le_mul_left _ h1
        _ < 2 ^ s := hshort_small
        _ < (atScale s + 1) * (2 * s + 7) := hcap
    have h3 : 4 * C * Short.card < atScale s + 1 := by
      have hpos : 0 < 2 * s + 7 := by omega
      nlinarith
    omega
  have hBad_real : (4 * C : ℝ) * (∑ j ∈ Finset.range J, (BadAt j).card : ℝ) ≤ (atScale s : ℝ) := by
    have hat_pos : 1 ≤ atScale s := by
      have h2 := capacity_scale s
      have hlin : 4 * C * (2 * s + 7) < 2 ^ s :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by decide))) hshort_small
      by_contra! hz
      have hzero : atScale s = 0 := by omega
      rw [hzero] at h2
      have hC1 : 1 ≤ C := Cpos
      have : 2 * s + 7 ≤ 4 * C * (2 * s + 7) := by nlinarith
      omega
    have hsum_nat : (∑ j ∈ Finset.range J, (BadAt j).card) * 10 ^ (v - 1) ≤
        J * (220 * (2 * s + 7) ^ 2 * (atScale s + 1) * M v) := by
      rw [Finset.sum_mul]
      calc
        ∑ j ∈ Finset.range J, (BadAt j).card * 10 ^ (v - 1)
            ≤ ∑ _j ∈ Finset.range J, (220 * (2 * s + 7) ^ 2 * (atScale s + 1) * M v) :=
              Finset.sum_le_sum (fun j hj => by
                have hjm := Finset.mem_range.mp hj
                have hb := multiscale_bad_bound hsJ hjm (show 0 < v by dsimp [v]; omega) (Bad v) (hM v)
                have hmono : atScale (s - j) ≤ atScale s := atScale_mono (Nat.sub_le s j)
                exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
        _ = J * (220 * (2 * s + 7) ^ 2 * (atScale s + 1) * M v) := by
          simp [Finset.sum_const, smul_eq_mul]
    have hsum_real : (∑ j ∈ Finset.range J, ((BadAt j).card : ℝ)) * (10 : ℝ) ^ (v - 1) ≤
        (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ)) * (M v : ℝ)) := by
      have h1 : ((∑ j ∈ Finset.range J, (BadAt j).card : ℕ) : ℝ) * (10 : ℝ) ^ (v - 1) ≤
          ((J * (220 * (2 * s + 7) ^ 2 * (atScale s + 1) * M v) : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      push_cast at h1
      have ha : (atScale s : ℝ) + 1 ≤ 2 * (atScale s : ℝ) := by
        have : (1 : ℝ) ≤ atScale s := by exact_mod_cast hat_pos
        linarith
      refine h1.trans ?_
      have hpos : (0 : ℝ) ≤ (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2) * (M v : ℝ) := by positivity
      calc
        (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * ((atScale s : ℝ) + 1) * (M v : ℝ))
            = (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2) * (M v : ℝ) * ((atScale s : ℝ) + 1) := by ring
        _ ≤ (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2) * (M v : ℝ) * (2 * (atScale s : ℝ)) :=
            mul_le_mul_of_nonneg_left ha hpos
        _ = (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ)) * (M v : ℝ)) := by ring
    have hMv := hρ v (show 0 < v by dsimp [v]; omega)
    have hsub : (∑ j ∈ Finset.range J, ((BadAt j).card : ℝ)) * (10 : ℝ) ^ (v - 1) ≤
        ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) *
        (atScale s : ℝ) * (10 : ℝ) ^ (v - 1) := by
      have hvp : v - 1 = Nat.sqrt s + 1 := rfl
      refine hsum_real.trans ?_
      have hnn : (0 : ℝ) ≤ (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ))) := by
        positivity
      calc
        (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ)) * (M v : ℝ))
            = (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ))) * (M v : ℝ) := by ring
        _ ≤ (J : ℝ) * (220 * (2 * (s : ℝ) + 7) ^ 2 * (2 * (atScale s : ℝ))) *
            (2 * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1)) := mul_le_mul_of_nonneg_left hMv hnn
        _ = ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) *
            (atScale s : ℝ) * (10 : ℝ) ^ (v - 1) := by
          rw [hvp]; push_cast; ring
    have hcancel : ∑ j ∈ Finset.range J, ((BadAt j).card : ℝ) ≤
        ((440 * J * (2 * s + 7) ^ 2 * 2 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) * (atScale s : ℝ) :=
      le_of_mul_le_mul_right hsub (by positivity)
    have hfin := hcancel.trans
      (mul_le_mul_of_nonneg_right hbad_small.le (by positivity : (0 : ℝ) ≤ atScale s))
    have hCpos : (0 : ℝ) < 4 * C := by positivity
    calc
      (4 * (C : ℝ)) * (∑ j ∈ Finset.range J, ((BadAt j).card : ℝ))
          ≤ (4 * (C : ℝ)) * (1 / (4 * C) * (atScale s : ℝ)) :=
            mul_le_mul_of_nonneg_left hfin hCpos.le
      _ = (atScale s : ℝ) := by field_simp
  have hBad_nat : 4 * C * ∑ j ∈ Finset.range J, (BadAt j).card ≤ atScale s := by
    exact_mod_cast hBad_real
  refine ⟨s, hsB, ?_⟩
  have hmul : atScale s ≤ C * Good.card + C * Short.card +
      C * ∑ j ∈ Finset.range J, (BadAt j).card := by
    have := Nat.mul_le_mul_left C hcard_in
    linarith
  have h4 := Nat.mul_le_mul_left 4 hmul
  have h2 : 2 * atScale s ≤ 4 * C * Good.card := by linarith
  have hdouble : 4 * C * Good.card = 2 * (2 * C * Good.card) := by ring
  change atScale s ≤ 2 * C * Good.card
  omega

end
end Suffix303
#print axioms Suffix303.free_fiber_bound
#print axioms Suffix303.window_repetition_bound
#print axioms Suffix303.window_anywhere_bound
#print axioms Suffix303.free_avoid_digit_bound
#print axioms Suffix303.multiscale_bad_bound
#print axioms Suffix303.multiscale_dense_good
