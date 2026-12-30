import R1Defs

/-!
Exchange identities for the ordered sum. The mixed identity is the
DisjointSwapScore.mixed formula, here derived from one exchange so the same
calculation can also test a residual table with constant row differences.
-/

namespace Delacorte

section Swaps

variable {α β : Type} [Fintype α] [DecidableEq α]

private theorem swapSum (F : α → α → ℤ) (a b : α) (ab : a ≠ b) :
    (∑ i, F i i) - (∑ i, F i (Equiv.swap a b i)) =
      F a a - F a b + (F b b - F b a) := by
  have term (i : α) :
      F i i - F i (Equiv.swap a b i) =
        (if i = a then F a a - F a b else 0) +
        (if i = b then F b b - F b a else 0) := by
    by_cases ia : i = a
    · subst i
      simp [ab]
    by_cases ib : i = b
    · subst i
      simp [ab.symm]
    simp [Equiv.swap_apply_def, ia, ib]
  rw [← Finset.sum_sub_distrib]
  simp [term, Finset.sum_add_distrib]

omit [DecidableEq α] in
private theorem form_symm (A : α → α → ℤ) (B : β → β → ℤ)
    (ha : Sym A) (hb : Sym B) (p q : α → β) : form A B p q = form A B q p := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ha j i, hb (p j) (q i)]

def slope (A : α → α → ℤ) (a b j : α) : ℤ := A a j - A b j

private theorem form_swap (A : α → α → ℤ) (B : β → β → ℤ)
    (p q : α → β) (a b : α) (ab : a ≠ b) :
    form A B p q - form A B (p ∘ Equiv.swap a b) q =
      ∑ j, slope A a b j * slope B (p a) (p b) (q j) := by
  unfold form
  simp only [Function.comp_apply]
  rw [swapSum (fun i k => ∑ j, A i j * B (p k) (q j)) a b ab]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold slope
  ring

theorem single_swap (A : α → α → ℤ) (B : β → β → ℤ)
    (ha : Sym A) (hb : Sym B) (p : α → β) (a b : α) (ab : a ≠ b) :
    value A B p - value A B (p ∘ Equiv.swap a b) =
      ∑ j, slope A a b j * (slope B (p a) (p b) (p j) +
        slope B (p a) (p b) (p (Equiv.swap a b j))) := by
  let q := p ∘ Equiv.swap a b
  have first := form_swap A B p p a b ab
  have second := form_swap A B p q a b ab
  have flip := form_symm A B ha hb q p
  simp only [mul_add, Finset.sum_add_distrib]
  change form A B p p - form A B q q =
    (∑ j, slope A a b j * slope B (p a) (p b) (p j)) +
    ∑ j, slope A a b j * slope B (p a) (p b) (q j)
  rw [← first, ← second]
  change form A B p p - form A B q q =
    form A B p p - form A B q p + (form A B p q - form A B q q)
  rw [flip]
  ring

omit [Fintype α] in
private theorem disjoint_swap (a b c d : α) (sep : Apart a b c d) (j : α) :
    Equiv.swap c d (Equiv.swap a b j) = Equiv.swap a b (Equiv.swap c d j) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  by_cases ja : j = a
  · subst j
    simp [Equiv.swap_apply_def, ac, ad, bc, bd]
  by_cases jb : j = b
  · subst j
    simp [Equiv.swap_apply_def, ac, ad, bc, bd]
  by_cases jc : j = c
  · subst j
    simp [Equiv.swap_apply_def, ja, jb, ad.symm, bd.symm]
  by_cases jd : j = d
  · subst j
    simp [Equiv.swap_apply_def, ja, jb, ac.symm, bc.symm]
  simp [Equiv.swap_apply_def, ja, jb, jc, jd]

theorem mixed_swap (A : α → α → ℤ) (B : β → β → ℤ)
    (ha : Sym A) (hb : Sym B) (p : α → β) (a b c d : α)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d) :
    let s := Equiv.swap a b
    let t := Equiv.swap c d
    (value A B p - value A B (p ∘ s)) -
        (value A B (p ∘ t) - value A B ((p ∘ t) ∘ s)) =
      2 * rect A a b c d * rect B (p a) (p b) (p c) (p d) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  have ta : Equiv.swap c d a = a := Equiv.swap_apply_of_ne_of_ne ac ad
  have tb : Equiv.swap c d b = b := Equiv.swap_apply_of_ne_of_ne bc bd
  have sc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
  have sd : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm
  let F (i j : α) := slope A a b i * (slope B (p a) (p b) (p j) +
      slope B (p a) (p b) (p (Equiv.swap a b j)))
  dsimp only
  rw [single_swap A B ha hb p a b ab, single_swap A B ha hb (p ∘ Equiv.swap c d) a b ab]
  simp only [Function.comp_apply, ta, tb, disjoint_swap a b c d ⟨ac, ad, bc, bd⟩]
  change (∑ i, F i i) - (∑ i, F i (Equiv.swap c d i)) = _
  rw [swapSum F c d cd]
  simp only [F, sc, sd, slope, rect]
  ring

end Swaps

private theorem inject_four {α : Type} (a b c d : α) (ab : a ≠ b) (cd : c ≠ d)
    (sep : Apart a b c d) : Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  intro i j eqn
  fin_cases i <;> fin_cases j <;> simp_all

variable {n : ℕ}

theorem arrange_four (a b c d : Label n) (x y z w : Cell n)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d)
    (xy : x ≠ y) (zw : z ≠ w) (dis : Apart x y z w) :
    ∃ p : Layout n, p a = x ∧ p b = y ∧ p c = z ∧ p d = w := by
  let e : Label n ≃ Cell n := finProdFinEquiv.symm
  let f : Fin 4 → Cell n := e ∘ ![a, b, c, d]
  let t : Fin 4 → Cell n := ![x, y, z, w]
  have hf : Function.Injective f := e.injective.comp (inject_four a b c d ab cd sep)
  have ht : Function.Injective t := inject_four x y z w xy zw dis
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f t hf ht
  exact ⟨e.trans q, hq 0, hq 1, hq 2, hq 3⟩

theorem compare_rect (A A' : Label n → Label n → ℤ) (B B' : Cell n → Cell n → ℤ)
    (ha : Sym A) (ha' : Sym A') (hb : Sym B) (hb' : Sym B')
    (same : ∀ p : Layout n, value A B p = value A' B' p)
    (a b c d : Label n) (x y z w : Cell n)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d)
    (xy : x ≠ y) (zw : z ≠ w) (dis : Apart x y z w) :
    rect A a b c d * rect B x y z w = rect A' a b c d * rect B' x y z w := by
  obtain ⟨p, ex, ey, ez, ew⟩ := arrange_four a b c d x y z w ab cd sep xy zw dis
  let s := Equiv.swap a b
  let t := Equiv.swap c d
  have l := mixed_swap A B ha hb p a b c d ab cd sep
  have r := mixed_swap A' B' ha' hb' p a b c d ab cd sep
  change (value A B p - value A B (s.trans p)) -
    (value A B (t.trans p) - value A B (s.trans (t.trans p))) =
    2 * rect A a b c d * rect B (p a) (p b) (p c) (p d) at l
  rw [same p, same (s.trans p), same (t.trans p), same (s.trans (t.trans p))] at l
  have eqn := l.symm.trans r
  rw [ex, ey, ez, ew, mul_assoc, mul_assoc] at eqn
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) eqn

/-- Pull back the unit gcd rectangle 1,2,3,4. This gives a scalar
without dividing by a possibly unknown image rectangle. -/
theorem cross_law (hn : 3 ≤ n) (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n))
    (hu : Paired g h) : ∃ r : ℤ, CrossLaw h r := by
  have hn' : 4 ≤ n * n := by nlinarith
  let u : Label n := ⟨0, by omega⟩
  let v : Label n := ⟨1, by omega⟩
  let m : Label n := ⟨2, by omega⟩
  let l : Label n := ⟨3, by omega⟩
  let a := g.symm u
  let b := g.symm v
  let c := g.symm m
  let d := g.symm l
  have inj := g.symm.injective
  have ab : a ≠ b := inj.ne (by simp [u, v])
  have cd : c ≠ d := inj.ne (by simp [m, l])
  have sep : Apart a b c d := by
    unfold Apart a b c d
    refine ⟨inj.ne ?_, inj.ne ?_, inj.ne ?_, inj.ne ?_⟩ <;> simp [u, v, m, l]
  have unit : rect (pull weight g) a b c d = 1 := by
    simp only [rect, pull, a, b, c, d, Equiv.apply_symm_apply]
    change ((Nat.gcd 1 3 : ℕ) : ℤ) - Nat.gcd 1 4 - Nat.gcd 2 3 + Nat.gcd 2 4 = 1
    decide
  refine ⟨rect weight a b c d, ?_⟩
  intro x y z w dis
  by_cases xy : x = y
  · subst y
    simp [cross]
  by_cases zw : z = w
  · subst w
    simp [cross]
  have eqn := compare_rect (pull weight g) weight (pull distSq h) distSq
    (fun i j => weight_symm _ _) weight_symm (fun i j => dist_symm _ _) dist_symm
    ((paired_iff_value g h).mp hu) a b c d x y z w ab cd sep xy zw dis
  rw [unit, one_mul] at eqn
  change rect distSq (h x) (h y) (h z) (h w) = _ at eqn
  rw [dist_rect, dist_rect, mul_left_comm (rect weight a b c d)] at eqn
  exact mul_left_cancel₀ (by decide : (-2 : ℤ) ≠ 0) eqn

end Delacorte
