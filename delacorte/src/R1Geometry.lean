import R1Defs

/-!
A disjoint cross law determines all squared distances on a square grid.
The complement of any four cells contains more than a full row, even at n = 3.
-/

namespace Delacorte

variable {n : ℕ}

/-- A nonzero linear functional cannot be constant at more than n grid points. -/
theorem grid_test (s : Finset (Cell n)) (large : n < s.card) (u v : ℤ)
    (test : ∀ p ∈ s, ∀ q ∈ s, u * (X p - X q) + v * (Y p - Y q) = 0) :
    u = 0 ∧ v = 0 := by
  have collision (f : Cell n → Fin n) (hf : Set.InjOn f (s : Set (Cell n))) : False := by
    have bound := Finset.card_le_univ (s.image f)
    rw [Finset.card_image_iff.mpr hf, Fintype.card_fin] at bound
    exact (not_lt.mpr bound) large
  constructor
  · by_contra hu
    apply collision Prod.snd
    intro p hp q hq e
    have eqn := test p hp q hq
    have ey : Y p = Y q := congrArg (fun i : Fin n => (i.val : ℤ)) e
    rw [ey, sub_self, mul_zero, add_zero] at eqn
    have ex := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left hu)
    unfold X at ex
    exact Prod.ext (Fin.ext (by exact_mod_cast ex)) e
  · by_contra hv
    apply collision Prod.fst
    intro p hp q hq e
    have eqn := test p hp q hq
    have ex : X p = X q := congrArg (fun i : Fin n => (i.val : ℤ)) e
    rw [ex, sub_self, mul_zero, zero_add] at eqn
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left hv)
    unfold Y at ey
    exact Prod.ext e (Fin.ext (by exact_mod_cast ey))

/-- Equality of directed differences is transported even for overlapping pairs. -/
theorem transport_diff (hn : 3 ≤ n) (h : Equiv.Perm (Cell n)) (r : ℤ)
    (law : CrossLaw h r) (a b c d : Cell n)
    (ex : X a - X b = X c - X d) (ey : Y a - Y b = Y c - Y d) :
    X (h a) - X (h b) = X (h c) - X (h d) ∧
    Y (h a) - Y (h b) = Y (h c) - Y (h d) := by
  let banned : Finset (Cell n) := {a, b, c, d}
  let rest := Finset.univ \ banned
  have bound : banned.card ≤ 4 := by
    have e₁ := Finset.card_insert_le a ({b, c, d} : Finset (Cell n))
    have e₂ := Finset.card_insert_le b ({c, d} : Finset (Cell n))
    have e₃ := Finset.card_insert_le c ({d} : Finset (Cell n))
    rw [Finset.card_singleton] at e₃
    unfold banned
    omega
  have large : n < (rest.image h).card := by
    rw [Finset.card_image_of_injective _ h.injective]
    unfold rest
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ banned), Finset.card_univ]
    simp only [Cell, Fintype.card_prod, Fintype.card_fin]
    have : n + 4 < n * n := by nlinarith
    omega
  let u := (X (h a) - X (h b)) - (X (h c) - X (h d))
  let v := (Y (h a) - Y (h b)) - (Y (h c) - Y (h d))
  have test (p : Cell n) (hp : p ∈ rest.image h) (q : Cell n) (hq : q ∈ rest.image h) :
      u * (X p - X q) + v * (Y p - Y q) = 0 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    simp [rest, banned] at hi hj
    have e : cross a b i j = cross c d i j := by
      unfold cross
      rw [ex, ey]
    have first := law a b i j ⟨Ne.symm hi.1, Ne.symm hj.1, Ne.symm hi.2.1, Ne.symm hj.2.1⟩
    have second := law c d i j
      ⟨Ne.symm hi.2.2.1, Ne.symm hj.2.2.1, Ne.symm hi.2.2.2, Ne.symm hj.2.2.2⟩
    rw [e, ← second] at first
    unfold cross at first
    unfold u v
    linear_combination first
  obtain ⟨ux, vy⟩ := grid_test _ large u v test
  exact ⟨sub_eq_zero.mp ux, sub_eq_zero.mp vy⟩

private theorem avoid_two (hn : 3 ≤ n) (a b : Fin n) :
    ∃ k : Fin n, k ≠ a ∧ k ≠ b := by
  by_contra! hc
  have sub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
    intro i _
    by_cases e : i = a
    · simp [e]
    · simp [hc i e]
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le a {b})
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at bound
  omega

private theorem split_cross (a b u v w z : Cell n)
    (ex : X a - X b = (X u - X v) + (X w - X z))
    (ey : Y a - Y b = (Y u - Y v) + (Y w - Y z)) :
    distSq a b = cross a b u v + cross a b w z := by
  unfold distSq cross
  linear_combination (X a - X b) * ex + (Y a - Y b) * ey

/-- Move the horizontal part to a spare row, the vertical part to a spare
column. Both resulting pairs can be tested against the original pair. -/
theorem scale_distance (hn : 3 ≤ n) (h : Equiv.Perm (Cell n)) (r : ℤ)
    (law : CrossLaw h r) (a b : Cell n) :
    distSq (h a) (h b) = r * distSq a b := by
  obtain ⟨row, ra, rb⟩ := avoid_two hn a.2 b.2
  obtain ⟨col, ca, cb⟩ := avoid_two hn a.1 b.1
  let m : Cell n := (b.1, a.2)
  let u : Cell n := (a.1, row)
  let v : Cell n := (b.1, row)
  let w : Cell n := (col, a.2)
  let z : Cell n := (col, b.2)
  have hor : Apart a b u v := by
    unfold Apart
    exact ⟨fun e => ra (congrArg Prod.snd e.symm), fun e => ra (congrArg Prod.snd e.symm),
      fun e => rb (congrArg Prod.snd e.symm), fun e => rb (congrArg Prod.snd e.symm)⟩
  have ver : Apart a b w z := by
    unfold Apart
    exact ⟨fun e => ca (congrArg Prod.fst e.symm), fun e => ca (congrArg Prod.fst e.symm),
      fun e => cb (congrArg Prod.fst e.symm), fun e => cb (congrArg Prod.fst e.symm)⟩
  obtain ⟨hx, hy⟩ := transport_diff hn h r law a m u v rfl (by simp [Y, m, u, v])
  obtain ⟨vx, vy⟩ := transport_diff hn h r law m b w z (by simp [X, m, w, z]) rfl
  have orig := split_cross a b u v w z (by simp [X, u, v, w, z]) (by simp [Y, u, v, w, z])
  have moved := split_cross (h a) (h b) (h u) (h v) (h w) (h z) (by omega) (by omega)
  rw [moved, orig, law a b u v hor, law a b w z ver, mul_add]

theorem recover_distance (hn : 3 ≤ n) (h : Equiv.Perm (Cell n)) (r : ℤ)
    (law : CrossLaw h r) : PreservesDistance h := by
  let o : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let a : Cell n := (o, o)
  let b : Cell n := (i, o)
  have unit : distSq a b = 1 := by norm_num [distSq, X, Y, a, b, o, i]
  have image := scale_distance hn h r law a b
  have preimage := scale_distance hn h r law (h.symm a) (h.symm b)
  rw [unit, mul_one] at image
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, unit] at preimage
  have nonneg : 0 ≤ r := by
    rw [← image]
    unfold distSq
    positivity
  have divides : r ∣ (1 : ℤ) := ⟨_, preimage⟩
  have size := Int.natAbs_eq_of_dvd_dvd divides (one_dvd r)
  have er : r = 1 := by omega
  intro x y
  rw [scale_distance hn h r law x y, er, one_mul]

end Delacorte
