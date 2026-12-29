import Marker
import MissingEnding

/-!
# Weakening Marker.lean (R1.H2.R3.H2) and unifying FullGrowth bridges
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.
-/

namespace Sum301.WeakMarker
open OMA.S_oeis_a301743

private def H12 (a : ℕ → ℕ) : ℕ :=
  (Finset.range 12).sup (fun i => (Nat.digits 10 (a i)).length)

private theorem exists_l_of_target {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    (h1 : ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n)
    {m H : ℕ} (_hm : 0 < m) (w : List ℕ) (hw : ∀ d ∈ w, d < 10) :
    ∃ s l, (Nat.digits 10 (a s)).reverse =
      l ++ (Nat.digits 10 m).reverse ++ 1 :: (List.replicate H 1 ++ w) := by
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let z := List.replicate H 1
  let tail := 1 :: (z ++ w)
  let target := D m ++ tail
  have valid (x : ℕ) (t : ℕ) (ht : t ∈ D x) : t < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (by simpa [D] using ht : t ∈ Nat.digits 10 x)
  have legal : ∀ t ∈ target ++ [1], t < 10 := by
    intro t ht
    simp only [target, tail, z, List.mem_append, List.mem_cons] at ht
    rcases ht with (h | h | h | h) | h
    · exact valid m _ h
    · omega
    · rw [(List.mem_replicate.mp h).2]; decide
    · exact hw _ h
    · simp at h; omega
  obtain ⟨i, hi, l, v, hv'⟩ :=
    OMA.R_oeis_a301743_R1_H2_R3.inside_term hv.2.1 h1 _ legal (by simp) 12
  have ht : D (a i) = (l ++ target) ++ 1 :: v := by
    change _ = D (a i) at hv'
    rw [← hv']; simp
  have norm : ∃ b, 0 < b ∧ D b = l ++ target := by
    let L := l ++ target
    have hne : L ≠ [] := by simp [L, target, tail]
    have hd : ∀ t ∈ L, t < 10 := fun t h => valid (a i) t (by rw [ht]; exact List.mem_append_left _ h)
    have lead : ∀ u, L ≠ 0 :: u := by
      intro u eq
      have hn : Nat.digits 10 (a i) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (hv.1 i).ne'
      have hx := Nat.getLast_digit_ne_zero 10 (hv.1 i).ne'
      rw [List.getLast_eq_head_reverse hn] at hx
      have bad : (Nat.digits 10 (a i)).reverse = 0 :: (u ++ 1 :: v) := by
        change D (a i) = _
        rw [ht, show l ++ target = 0 :: u from eq]; rfl
      simp [bad] at hx
    have eq : D (Nat.ofDigits 10 L.reverse) = L := by
      unfold D
      rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using hd) ?_, List.reverse_reverse]
      have aux (A : List ℕ) (g : ∀ t, A ≠ 0 :: t) (hn : A.reverse ≠ []) :
          A.reverse.getLast hn ≠ 0 := by
        cases A with
        | nil => simp at hn
        | cons d t =>
          have hnz : d ≠ 0 := fun h => g t (by rw [h])
          rw [List.getLast_eq_head_reverse hn]
          simpa using hnz
      exact aux L lead
    refine ⟨_, ?_, eq⟩
    by_contra! h
    have hh : Nat.ofDigits 10 L.reverse = 0 := by omega
    rw [hh] at eq
    exact hne (by simpa [D] using eq.symm)
  obtain ⟨b, hb, hbe⟩ := norm
  rw [← hbe] at ht
  obtain ⟨s, _, hs⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv hi hb (by decide : (1 : ℕ) ≠ 0) ht
  refine ⟨s, l, ?_⟩
  change D (a s) = _
  rw [hs, hbe]
  simp [target, tail, z, D, List.append_assoc]

/-- Weakened peeling lemma returning `prefixTarget` directly as a prefix of
some term: once the target appears at the front (even as a prefix), peeling
terminates immediately. -/
theorem peel_to_prefix {a : ℕ → ℕ} {I H : ℕ}
    (hH : ∀ j < I, (Nat.digits 10 (a j)).reverse.length ≤ H)
    (w prefixTarget : List ℕ)
    (shift : ∀ i ≥ I, ∀ p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
      (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ c ∈ z, c = 0) → e ≠ 0 →
      (∃ j, (Nat.digits 10 (a j)).reverse = e :: u) ∨
      (prefixTarget <+: e :: u ∧ ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse))
    (e : ℕ) (he : e ≠ 0) (u0 l : List ℕ) (i : ℕ)
    (hlong : H < (e :: (u0 ++ w)).length)
    (hpre_ok : prefixTarget <+: e :: (u0 ++ w))
    (hit : (Nat.digits 10 (a i)).reverse = l ++ e :: (u0 ++ w)) :
    ∃ j, prefixTarget <+: (Nat.digits 10 (a j)).reverse := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l i with
  | h n ih =>
    have hi_ge : I ≤ i := by
      by_contra! hlt
      have hle := hH i hlt
      rw [hit, List.length_append] at hle
      omega
    cases l with
    | nil => exact ⟨i, by rw [hit]; simpa using hpre_ok⟩
    | cons d tail =>
      have endw : (Nat.digits 10 (a i)).reverse = (d :: tail ++ e :: u0) ++ w := by
        rw [hit]; simp [List.append_assoc]
      rcases OMA.R_oeis_a301743_R1_H2_R3.after_zeros tail with hz | ⟨z, b, u, hz, zero, hb⟩
      · rcases shift i hi_ge _ d tail e (u0 ++ w) endw
            (by simpa [List.append_assoc] using hit) hz he with ⟨j, hj⟩ | ⟨_, j, hj⟩
        · exact ⟨j, hj ▸ hpre_ok⟩
        · exact ⟨j, hpre_ok.trans hj⟩
      · subst tail
        rcases shift i hi_ge _ d z b (u ++ e :: (u0 ++ w)) endw
            (by rw [hit]; simp [List.append_assoc]) zero hb with ⟨j, hj⟩ | ⟨hpre_b, j, hj⟩
        · exact ih (b :: u).length (by simp at hn ⊢; omega) (b :: u) j hj rfl
        · exact ⟨j, hpre_b.trans hj⟩

/-- Weakened peeling lemma for interior markers: requires only returning a
**prefix** (not an exact whole term) at every step, while keeping `w` inside
the remaining tail `v ++ w ++ t`. -/
theorem peel_marked_prefix {a : ℕ → ℕ} {I H : ℕ}
    (hH : ∀ j < I, (Nat.digits 10 (a j)).reverse.length ≤ H)
    (w : List ℕ)
    (shift : ∀ i ≥ I, ∀ p t d z e u, (Nat.digits 10 (a i)).reverse = p ++ w ++ t →
      (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ c ∈ z, c = 0) → e ≠ 0 → ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse)
    (e : ℕ) (he : e ≠ 0) (v l t : List ℕ) (i : ℕ)
    (hlong : H < (e :: (v ++ w)).length)
    (hit : (Nat.digits 10 (a i)).reverse = l ++ e :: (v ++ w ++ t)) :
    ∃ j, e :: (v ++ w ++ t) <+: (Nat.digits 10 (a j)).reverse := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l t i with
  | h n ih =>
    have hi_ge : I ≤ i := by
      by_contra! hlt
      have hle := hH i hlt
      rw [hit] at hle
      simp only [List.length_append, List.length_cons] at hle hlong
      omega
    cases l with
    | nil => exact ⟨i, ⟨[], by simpa using hit.symm⟩⟩
    | cons d tail =>
      rcases OMA.R_oeis_a301743_R1_H2_R3.after_zeros tail with hz | ⟨z, b, u, hz, zero, hb⟩
      · exact shift i hi_ge (d :: tail ++ e :: v) t d tail e (v ++ w ++ t)
          (by rw [hit]; simp [List.append_assoc])
          (by simpa [List.append_assoc] using hit) hz he
      · subst tail
        obtain ⟨j, s, hs⟩ := shift i hi_ge (d :: z ++ b :: u ++ e :: v) t
          d z b (u ++ e :: (v ++ w ++ t))
          (by rw [hit]; simp [List.append_assoc])
          (by rw [hit]; simp [List.append_assoc]) zero hb
        have hrew : (Nat.digits 10 (a j)).reverse =
            (b :: u) ++ e :: (v ++ w ++ (t ++ s)) := by
          rw [← hs]; simp [List.append_assoc]
        obtain ⟨j', hj'⟩ := ih (b :: u).length (by simp at hn ⊢; omega) (b :: u) (t ++ s) j hrew rfl
        exact ⟨j', List.IsPrefix.trans ⟨s, by simp [List.append_assoc]⟩ hj'⟩

/-- Strictly weaker form of `OMA.R_oeis_a301743_R1_H2_R3.H2`:
1. The terminal marker `w` may depend on the target integer `m` and may be empty.
2. Finite exceptions `i < I` are ignored (`I` may depend on `m`).
3. Whenever the remaining word already begins with `D m ++ 1 :: replicate (H12 a) 1`,
   only a prefix witness `e :: u <+: D (a j)` is required (not whole-term equality). -/
def WeakMarkerH2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ m : ℕ, 0 < m →
      ∃ w : List ℕ, ∃ I : ℕ, (∀ d ∈ w, d < 10) ∧
        ∀ i ≥ I, ∀ p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
          (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
          (∀ c ∈ z, c = 0) → e ≠ 0 →
          (∃ j, (Nat.digits 10 (a j)).reverse = e :: u) ∨
          ((Nat.digits 10 m).reverse ++ 1 :: List.replicate (H12 a) 1 <+: e :: u ∧
            ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse)

/-- Interior-marker variant: never requires exact whole-term equality at any
step (only prefix witnesses `e :: u <+: D (a j)`), while allowing `w` and `I`
to depend on `m`, at the cost of quantifying over interior occurrences `p ++ w ++ t`. -/
def WeakInteriorMarkerH2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ m : ℕ, 0 < m →
      ∃ w : List ℕ, ∃ I : ℕ, (∀ d ∈ w, d < 10) ∧
        ∀ i ≥ I, ∀ p t d z e u, (Nat.digits 10 (a i)).reverse = p ++ w ++ t →
          (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
          (∀ c ∈ z, c = 0) → e ≠ 0 →
          ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse

/-- Exact literal implication from upstream `R1.H2.R3.H2` (`Marker.lean`). -/
theorem weak_of_marker (h2 : OMA.R_oeis_a301743_R1_H2_R3.H2) : WeakMarkerH2 := by
  intro a ha hv m _
  obtain ⟨w, _, hw, shift⟩ := h2 a ha hv
  exact ⟨w, 0, hw, fun i _ p d z e u hp hd hz he => Or.inl (shift i p d z e u hp hd hz he)⟩

private theorem find_via_weak_marker {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    (h1 : ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n)
    {m : ℕ} (hm : 0 < m)
    {w : List ℕ} {I : ℕ} (hw : ∀ d ∈ w, d < 10)
    (shift : ∀ i ≥ I, ∀ p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
      (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ c ∈ z, c = 0) → e ≠ 0 →
      (∃ j, (Nat.digits 10 (a j)).reverse = e :: u) ∨
      ((Nat.digits 10 m).reverse ++ 1 :: List.replicate (H12 a) 1 <+: e :: u ∧
        ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse)) :
    ∃ q, a q = m := by
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let H := (Finset.range (max 12 I)).sup (fun i => (D (a i)).length)
  let z := List.replicate H 1
  obtain ⟨s, l, hs⟩ := exists_l_of_target ha hv h1 (H := H) hm w hw
  have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have nz := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse hn] at nz
  have dw : D m ≠ [] := fun eq => hn (List.reverse_eq_nil_iff.mp eq)
  let e := (D m).head dw
  let u := (D m).tail
  have hm' : D m = e :: u := (List.cons_head_tail dw).symm
  have hH_I : ∀ j < I, (D (a j)).length ≤ H := fun j hj =>
    Finset.le_sup (f := fun i => (D (a i)).length) (Finset.mem_range.mpr (by omega))
  have hH12_le : H12 a ≤ H := by
    apply Finset.sup_le
    intro j hj
    have h1 := Finset.le_sup (f := fun i => (D (a i)).length)
      (Finset.mem_range.mpr (show j < max 12 I by have := Finset.mem_range.mp hj; omega))
    simpa [H, D] using h1
  have start : D (a s) = l ++ e :: ((u ++ 1 :: z) ++ w) := by
    change D (a s) = _ at hs
    change (Nat.digits 10 m).reverse = e :: u at hm'
    rw [hs, hm']; simp [z, List.append_assoc]
  have hlong : H < (e :: ((u ++ 1 :: z) ++ w)).length := by
    simp only [z, List.length_cons, List.length_append, List.length_replicate]
    omega
  let ptar := D m ++ 1 :: List.replicate (H12 a) 1
  have hpre_ok : ptar <+: e :: ((u ++ 1 :: z) ++ w) := by
    refine ⟨List.replicate (H - H12 a) 1 ++ w, ?_⟩
    have hrep : List.replicate (H12 a) 1 ++ List.replicate (H - H12 a) 1 = z := by
      rw [← List.replicate_add, Nat.add_sub_of_le hH12_le]
    dsimp only [ptar]
    rw [hm']
    simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
    rw [← List.append_assoc, hrep]
  obtain ⟨j, t_end, hj⟩ := peel_to_prefix hH_I w ptar shift e nz (u ++ 1 :: z) l s hlong hpre_ok start
  have hj' : D (a j) = D m ++ 1 :: (List.replicate (H12 a) 1 ++ t_end) := by
    change _ = D (a j) at hj
    rw [← hj]; simp [ptar, List.append_assoc]
  have late : 12 ≤ j := by
    by_contra! h
    have le : (Nat.digits 10 (a j)).length ≤ H12 a :=
      Finset.le_sup (f := fun i => (Nat.digits 10 (a i)).length) (Finset.mem_range.mpr h)
    have hlen := congrArg List.length hj'
    simp only [D, List.length_reverse, List.length_append, List.length_cons, List.length_replicate] at hlen
    omega
  obtain ⟨q, _, hq⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv late hm (by decide : (1 : ℕ) ≠ 0) hj'
  exact ⟨q, hq⟩

private theorem find_via_weak_interior_marker {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    (h1 : ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n)
    {m : ℕ} (hm : 0 < m)
    {w : List ℕ} {I : ℕ} (hw : ∀ d ∈ w, d < 10)
    (shift : ∀ i ≥ I, ∀ p t d z e u, (Nat.digits 10 (a i)).reverse = p ++ w ++ t →
      (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ c ∈ z, c = 0) → e ≠ 0 →
      ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse) :
    ∃ q, a q = m := by
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let H := (Finset.range (max 12 I)).sup (fun i => (D (a i)).length)
  let z := List.replicate H 1
  obtain ⟨s, l, hs⟩ := exists_l_of_target ha hv h1 (H := H) hm w hw
  have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have nz := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse hn] at nz
  have dw : D m ≠ [] := fun eq => hn (List.reverse_eq_nil_iff.mp eq)
  let e := (D m).head dw
  let u := (D m).tail
  have hm' : D m = e :: u := (List.cons_head_tail dw).symm
  have hH_I : ∀ j < I, (D (a j)).length ≤ H := fun j hj =>
    Finset.le_sup (f := fun i => (D (a i)).length) (Finset.mem_range.mpr (by omega))
  have hH_12 : ∀ j < 12, (D (a j)).length ≤ H := fun j hj =>
    Finset.le_sup (f := fun i => (D (a i)).length) (Finset.mem_range.mpr (by omega))
  have start : D (a s) = l ++ e :: ((u ++ 1 :: z) ++ w ++ []) := by
    change D (a s) = _ at hs
    change (Nat.digits 10 m).reverse = e :: u at hm'
    rw [hs, hm']; simp [z, List.append_assoc]
  have hlong : H < (e :: ((u ++ 1 :: z) ++ w)).length := by
    simp only [z, List.length_cons, List.length_append, List.length_replicate]
    omega
  obtain ⟨j, t_end, hj⟩ := peel_marked_prefix hH_I w shift e nz (u ++ 1 :: z) l [] s hlong start
  have hj' : D (a j) = D m ++ 1 :: (z ++ w ++ t_end) := by
    rw [hm']; change _ = D (a j) at hj
    rw [← hj]; simp [List.append_assoc]
  have late : 12 ≤ j := by
    by_contra! h
    have le := hH_12 j h
    rw [hj'] at le
    simp only [z, List.length_append, List.length_cons, List.length_replicate] at le
    omega
  obtain ⟨q, _, hq⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv late hm (by decide : (1 : ℕ) ≠ 0) hj'
  exact ⟨q, hq⟩

/-- `R1.H2.R3.H1` together with the strictly weaker `WeakMarkerH2` implies `R1.H2`. -/
theorem main_weak_marker (h1 : OMA.R_oeis_a301743_R1_H2_R3.H1) (h2 : WeakMarkerH2) :
    OMA.R_oeis_a301743_R1.H2 := by
  intro a ha hv m N hm _ miss
  obtain ⟨w, I, hw, shift⟩ := h2 a ha hv m hm
  obtain ⟨q, hq⟩ := find_via_weak_marker ha hv (h1 a ha hv) hm hw shift
  exact ⟨q, le_of_not_gt (fun h => miss q h hq), a, hv, fun _ _ => rfl, hq⟩

/-- `R1.H2.R3.H1` together with `WeakInteriorMarkerH2` implies `R1.H2`. -/
theorem main_weak_interior_marker (h1 : OMA.R_oeis_a301743_R1_H2_R3.H1)
    (h2 : WeakInteriorMarkerH2) :
    OMA.R_oeis_a301743_R1.H2 := by
  intro a ha hv m N hm _ miss
  obtain ⟨w, I, hw, shift⟩ := h2 a ha hv m hm
  obtain ⟨q, hq⟩ := find_via_weak_interior_marker ha hv (h1 a ha hv) hm hw shift
  exact ⟨q, le_of_not_gt (fun h => miss q h hq), a, hv, fun _ _ => rfl, hq⟩

/-- Full growth bridges directly into `R1.H2.R3.H1` (`Disjunctive a`), so
`FullGrowth` plus `WeakMarkerH2` on `a` resolves the full conjecture. -/
theorem perm_of_growth_and_weak_marker {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a))
    (h2 : ∀ m : ℕ, 0 < m →
      ∃ w : List ℕ, ∃ I : ℕ, (∀ d ∈ w, d < 10) ∧
        ∀ i ≥ I, ∀ p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
          (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
          (∀ c ∈ z, c = 0) → e ≠ 0 →
          (∃ j, (Nat.digits 10 (a j)).reverse = e :: u) ∨
          ((Nat.digits 10 m).reverse ++ 1 :: List.replicate (H12 a) 1 <+: e :: u ∧
            ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse)) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hdisj : Disjunctive a := Sum301.ZeroCost.greedy_full_growth_to_disjunctive ha hfull
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  obtain ⟨w, I, hw, shift⟩ := h2 m hm
  exact find_via_weak_marker ha hv hdisj hm hw shift

/-- `FullGrowth` plus `WeakInteriorMarkerH2` on `a` resolves the full conjecture. -/
theorem perm_of_growth_and_weak_interior_marker {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a))
    (h2 : ∀ m : ℕ, 0 < m →
      ∃ w : List ℕ, ∃ I : ℕ, (∀ d ∈ w, d < 10) ∧
        ∀ i ≥ I, ∀ p t d z e u, (Nat.digits 10 (a i)).reverse = p ++ w ++ t →
          (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
          (∀ c ∈ z, c = 0) → e ≠ 0 →
          ∃ j, e :: u <+: (Nat.digits 10 (a j)).reverse) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hdisj : Disjunctive a := Sum301.ZeroCost.greedy_full_growth_to_disjunctive ha hfull
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  obtain ⟨w, I, hw, shift⟩ := h2 m hm
  exact find_via_weak_interior_marker ha hv hdisj hm hw shift

/-- Pointwise bridge: `FullGrowth (Set.range a)` immediately supplies the exact
`R1.H2.R3.H1` disjunctivity statement on `a` (packaging
`MissingEnding.greedy_full_growth_to_disjunctive` for upstream interoperability
with PR #400589). -/
theorem growth_implies_r3_h1 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) :
    ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n :=
  Sum301.ZeroCost.greedy_full_growth_to_disjunctive ha hfull

end Sum301.WeakMarker
