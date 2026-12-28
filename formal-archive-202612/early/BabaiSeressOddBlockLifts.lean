import BabaiSeressHalfOrder

/-!
# Short lifts of even-order actions on a finite mark

All costs are measured in the original undirected Cayley graph. The selected
fibers are preserved setwise. The marked points may lie anywhere in the ambient set.
-/

namespace BabaiSeressOddBlockLifts

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer
open scoped Classical

universe u v w t

variable {X : Type u} [Fintype X] [DecidableEq X]
variable {Y : Type v} {M : Type w} {ι : Type t}

/-- Preserve each selected fiber individually. -/
def Preserves (π : X → Y) (A : Finset Y) (g : Perm X) : Prop :=
  ∀ x, π x ∈ A → π (g x) = π x

omit [Fintype X] [DecidableEq X] in
private theorem preserves_mul {π : X → Y} {A : Finset Y} {a b : Perm X}
    (ha : Preserves π A a) (hb : Preserves π A b) : Preserves π A (a * b) := by
  intro x hx
  have h := hb x hx
  exact (ha (b x) (h ▸ hx)).trans h

omit [DecidableEq X] in
private theorem preserves_inv {π : X → Y} {A : Finset Y} {g : Perm X}
    (h : Preserves π A g) : Preserves π A g⁻¹ := by
  have powers (k : ℕ) : Preserves π A (g ^ k) := by
    induction k with
    | zero => simp [Preserves]
    | succ k ih => exact pow_succ g k ▸ preserves_mul ih h
  have cancel : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  have eq : g ^ (orderOf g - 1) = g⁻¹ := by
    calc
      _ = (g ^ (orderOf g - 1) * g) * g⁻¹ := by group
      _ = g⁻¹ := by rw [cancel, one_mul]
  exact eq ▸ powers _

/-- The marked permutation is the restriction of the actual permutation along `e`. -/
def Tracks (e : M ↪ X) (g : Perm X) (p : Perm M) : Prop :=
  ∀ z, g (e z) = e (p z)

omit [Fintype X] [DecidableEq X] in
private theorem tracks_mul {e : M ↪ X} {a b : Perm X} {p r : Perm M}
    (ha : Tracks e a p) (hb : Tracks e b r) : Tracks e (a * b) (p * r) := by
  intro z
  rw [mul_apply, hb, ha, mul_apply]

omit [Fintype X] [DecidableEq X] in
private theorem tracks_inv {e : M ↪ X} {g : Perm X} {p : Perm M}
    (h : Tracks e g p) : Tracks e g⁻¹ p⁻¹ := by
  intro z
  apply g.injective
  simpa using (h (p⁻¹ z)).symm

omit [Fintype X] [DecidableEq X] in
private theorem tracks_order_dvd {e : M ↪ X} {g : Perm X} {p : Perm M}
    (h : Tracks e g p) : orderOf p ∣ orderOf g := by
  have powers (k : ℕ) : Tracks e (g ^ k) (p ^ k) := by
    induction k with
    | zero => simp [Tracks]
    | succ k ih => simpa only [pow_succ] using tracks_mul ih h
  apply orderOf_dvd_of_pow_eq_one
  ext z
  apply e.injective
  simpa using (powers (orderOf g) z).symm

/-- Lift any element of the generated marked image. Only the marked Cayley graph
is searched; every lifted edge preserves every selected fiber. -/
theorem short_marked_lift [Fintype M] {S : Set (alternatingGroup X)} {R : ℕ}
    (π : X → Y) (A : Finset Y) (e : M ↪ X)
    (a : ι → alternatingGroup X) (b : ι → Perm M)
    (cost : ∀ i, Short S R (a i)) (stable : ∀ i, Preserves π A (a i).val)
    (label : ∀ i, Tracks e (a i).val (b i))
    {p : Perm M} (hp : p ∈ Subgroup.closure (Set.range b)) :
    ∃ g : alternatingGroup X, Short S (((Fintype.card M).factorial - 1) * R) g ∧
      Preserves π A g.val ∧ Tracks e g.val p := by
  classical
  let Γ := BabaiSeressConjectures.cayleyGraph (Set.range b)
  have reach : ∀ p ∈ Subgroup.closure (Set.range b), ∀ x, Γ.Reachable x (x * p) := by
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      intro x
      exact SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) (short_generator hv x))
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; simpa [mul_assoc] using (ha x).trans (hb (x*a))
    | inv a _ ha => intro x; simpa [mul_assoc] using (ha (x*a⁻¹)).symm
  have edge {x y : Perm M} (h : Γ.Adj x y) :
      ∃ g : alternatingGroup X, Short S R g ∧ Preserves π A g.val ∧ Tracks e g.val (x⁻¹*y) := by
    change (SimpleGraph.fromRel _).Adj x y at h
    rcases h.2 with ⟨i, eq⟩ | ⟨i, eq⟩
    · exact ⟨a i, cost i, stable i, eq ▸ label i⟩
    · refine ⟨(a i)⁻¹, short_inv (cost i), preserves_inv (stable i), ?_⟩
      simpa only [Subgroup.coe_inv, eq, mul_inv_rev, inv_inv] using tracks_inv (label i)
  have liftPath {x y : Perm M} (w : Γ.Walk x y) :
      ∃ g : alternatingGroup X, Short S (w.length * R) g ∧
        Preserves π A g.val ∧ Tracks e g.val (x⁻¹*y) := by
    induction w with
    | nil => exact ⟨1, fun _ => by simp, fun _ _ => rfl, by simp [Tracks]⟩
    | cons h w ih =>
      obtain ⟨c, cc, cs, cm⟩ := edge h
      obtain ⟨d, dc, ds, dm⟩ := ih
      exact ⟨c*d, by simpa [Nat.add_mul, Nat.add_comm] using short_mul cc dc,
        preserves_mul cs ds, by simpa [mul_assoc] using tracks_mul cm dm⟩
  obtain ⟨walk⟩ := reach p hp 1
  obtain ⟨g, gc, gs, gm⟩ := liftPath walk.toPath.val
  have len := walk.toPath.property.length_lt
  rw [Fintype.card_perm] at len
  exact ⟨g, short_mono (Nat.mul_le_mul_right R (by omega)) gc, gs, by simpa using gm⟩

/-- An even-order element in the marked image gives an even-order original word. -/
theorem short_even_order_lift [Fintype M] {S : Set (alternatingGroup X)} {R : ℕ}
    (π : X → Y) (A : Finset Y) (e : M ↪ X)
    (a : ι → alternatingGroup X) (b : ι → Perm M)
    (cost : ∀ i, Short S R (a i)) (stable : ∀ i, Preserves π A (a i).val)
    (label : ∀ i, Tracks e (a i).val (b i))
    (even : ∃ p ∈ Subgroup.closure (Set.range b), 2 ∣ orderOf p) :
    ∃ g : alternatingGroup X, Short S (((Fintype.card M).factorial - 1) * R) g ∧
      Preserves π A g.val ∧ 2 ∣ orderOf g.val := by
  obtain ⟨p, hp, ord⟩ := even
  obtain ⟨g, gc, gs, gm⟩ := short_marked_lift π A e a b cost stable label hp
  exact ⟨g, gc, gs, ord.trans (tracks_order_dvd gm)⟩

/-- The exponent depends only on the block cap, mark cap and original letter-cost exponent. -/
theorem diameter_of_marked_odd_blocks (K B D : ℕ) (kp : 0 < K) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X] (S : Set (alternatingGroup X)),
      Subgroup.closure S = ⊤ →
      ∀ (Y : Type v) [DecidableEq Y] (π : X → Y) (A : Finset Y),
      (∀ y ∈ A, Odd (Fintype.card {x : X // π x = y}) ∧ Fintype.card {x : X // π x = y} ≤ K) →
      4 * (univ.filter fun x : X => π x ∉ A).card ≤ Fintype.card X →
      ∀ (M : Type w) [Fintype M] (e : M ↪ X), Fintype.card M ≤ B →
      ∀ (ι : Type t) (a : ι → alternatingGroup X) (b : ι → Perm M),
      (∀ i, Short S (Fintype.card X ^ D) (a i)) → (∀ i, Preserves π A (a i).val) →
      (∀ i, Tracks e (a i).val (b i)) →
      (∃ p ∈ Subgroup.closure (Set.range b), 2 ∣ orderOf p) →
      (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X ^ C := by
  classical
  choose exponent valid using fun i : Fin K =>
    BabaiSeressHalfOrder.diameter_of_bounded_odd_blocks.{u,v} (i.val+1) (B+D) (Nat.succ_pos _)
  refine ⟨univ.sup exponent, ?_⟩
  intro X _ _ S gen Y _ π A fibers cover M _ e mb ι a b cost stable label even
  obtain ⟨g, gc, gs, ge⟩ := short_even_order_lift π A e a b cost stable label even
  have ne : g.val ≠ 1 := by intro h; simp [h] at ge
  have two := (two_le_card_support_of_ne_one ne).trans (card_le_univ g.val.support)
  have pos : 0 < Fintype.card X := by omega
  have mn := Fintype.card_le_of_injective e e.injective
  have fac : (Fintype.card M).factorial ≤ Fintype.card X ^ B :=
    (Fintype.card M).factorial_le_pow.trans
      ((Nat.pow_le_pow_left mn _).trans (Nat.pow_le_pow_right pos mb))
  have charged : Short S (Fintype.card X ^ (B+D)) g := by
    apply short_mono _ gc
    rw [pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans fac)
  let i : Fin K := ⟨min K (Fintype.card X) - 1, by omega⟩
  have cap : i.val + 1 = min K (Fintype.card X) := by dsimp [i]; omega
  apply le_trans _ (Nat.pow_le_pow_right pos (Finset.le_sup (f := exponent) (mem_univ i)))
  apply valid i X S gen (cap ▸ min_le_right ..) g charged ge Y π A _ gs cover
  intro y hy
  refine ⟨(fibers y hy).1, cap ▸ le_min (fibers y hy).2 ?_⟩
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private theorem short_power {S : Set (alternatingGroup X)} {g : alternatingGroup X} {R : ℕ}
    (cost : Short S R g) (k : ℕ) : Short S (k * R) (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => simpa only [Nat.succ_mul, pow_succ] using short_mul ih cost

/-- Consecutive orbit positions give coordinates on the whole ambient set. -/
private theorem seven_chart (a : Perm X) (cyc : a.IsCycle) (full : a.support = univ)
    {q : ℕ} (degree : Fintype.card X = 7*q) (x₀ : X) :
    ∃ chart : (Fin q × Fin 7) ≃ X,
      ∀ i z, chart (i,z) = (a ^ (7*i.val + z.val)) x₀ := by
  have moved : a x₀ ≠ x₀ := mem_support.mp (full ▸ mem_univ x₀)
  let l := a.toList x₀
  have len : l.length = 7*q := by simp [l, cyc.cycleOf_eq moved, full, degree]
  let index (v : Fin q × Fin 7) : Fin l.length :=
    ⟨7*v.1.val + v.2.val, by have := v.1.isLt; have := v.2.isLt; omega⟩
  have inj : Function.Injective index := by
    intro v w eq
    have h := congrArg Fin.val eq
    change 7*v.1.val + v.2.val = 7*w.1.val + w.2.val at h
    have := v.2.isLt
    have := w.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have embed := (List.nodup_iff_injective_get.mp (nodup_toList a x₀)).comp inj
  have cards : Fintype.card (Fin q × Fin 7) = Fintype.card X := by simp [degree, Nat.mul_comm]
  let chart := Equiv.ofBijective (l.get ∘ index)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨embed, cards⟩)
  refine ⟨chart, fun i z => ?_⟩
  exact getElem_toList a x₀ _ (index (i,z)).isLt

/-- One short full cycle and one short word preserving its consecutive seven-point blocks.
The family of restrictions only has to generate a group containing an even-order element. -/
theorem diameter_of_full_cycle_seven_blocks (D : ℕ) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X] (S : Set (alternatingGroup X)),
      Subgroup.closure S = ⊤ → ∀ (q : ℕ), 0 < q → Fintype.card X = 7*q →
      ∀ a u : alternatingGroup X, Short S (Fintype.card X ^ D) a →
      Short S (Fintype.card X ^ D) u → a.val.IsCycle → a.val.support = univ →
      ∀ (x₀ : X) (b : Fin q → Perm (Fin 7)),
      (∀ (i : Fin q) (z : Fin 7), u.val ((a.val ^ (7*i.val + z.val)) x₀) =
        (a.val ^ (7*i.val + (b i z).val)) x₀) →
      (∃ p ∈ Subgroup.closure (Set.range b), 2 ∣ orderOf p) →
      (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X ^ C := by
  classical
  obtain ⟨C, valid⟩ := diameter_of_marked_odd_blocks.{u,0,0,0} 7 7 (2+D) (by decide)
  refine ⟨C, ?_⟩
  intro X _ _ S gen q hq degree a u ac uc cyc full x₀ b localAction even
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨chart, coord⟩ := seven_chart a.val cyc full degree x₀
  have period : a.val ^ (7*q) = 1 := by
    have ord : orderOf a.val = 7*q := by rw [cyc.orderOf, full, card_univ, degree]
    rw [← ord, pow_orderOf_eq_one]
  let shift (i : Fin q) := a ^ (7*i.val)
  have shiftRow (i k : Fin q) (z : Fin 7) :
      (shift i).val (chart (k,z)) = chart (k+i,z) := by
    rw [coord, coord]
    change (a.val ^ (7*i.val)) ((a.val ^ (7*k.val + z.val)) x₀) = _
    rw [← mul_apply, ← pow_add]
    have reduce : 7*i.val + (7*k.val + z.val) =
        (7*(k+i).val + z.val) + (7*q)*((k.val+i.val)/q) := by
      rw [Fin.val_add, Nat.mul_assoc]
      have h := Nat.mod_add_div (k.val+i.val) q
      omega
    rw [reduce, pow_add, pow_mul, period, one_pow, mul_one]
  let word (i : Fin q) := (shift i)⁻¹ * u * shift i
  have action (i k : Fin q) (z : Fin 7) :
      (word i).val (chart (k,z)) = chart (k,b (k+i) z) := by
    have localRow (j : Fin q) (v : Fin 7) :
        u.val (chart (j,v)) = chart (j,b j v) := by simpa only [coord] using localAction j v
    change (shift i).val⁻¹ (u.val ((shift i).val (chart (k,z)))) = _
    rw [shiftRow, localRow]
    exact Perm.inv_eq_iff_eq.mpr (shiftRow i k (b (k+i) z)).symm
  let π (x : X) := (chart.symm x).1
  have fiberSize (i : Fin q) : Fintype.card {x : X // π x = i} = 7 := by
    let fiber : {x : X // π x = i} ≃ Fin 7 :=
      { toFun := fun x => (chart.symm x.val).2
        invFun := fun z => ⟨chart (i,z), by simp [π]⟩
        left_inv := fun x => Subtype.ext (chart.symm.injective (by
          rw [chart.symm_apply_apply]; exact Prod.ext x.property.symm rfl))
        right_inv := fun z => by simp }
    simpa using Fintype.card_congr fiber
  let mark : Fin 7 ↪ X := ⟨fun z => chart (0,z),
    fun _ _ h => congrArg Prod.snd (chart.injective h)⟩
  apply valid X S gen (Fin q) π univ
    (fun i _ => by rw [fiberSize]; decide) (by simp) (Fin 7) mark (by simp) (Fin q) word b
  · intro i
    have sc := short_power ac (7*i.val)
    have wc := short_mul (short_mul (short_inv sc) uc) sc
    apply short_mono _ wc
    rw [pow_add]
    have hi := i.isLt
    have bound : 7*i.val + 1 + 7*i.val ≤ Fintype.card X ^ 2 := by
      have n : 2 ≤ Fintype.card X := by omega
      have h := Nat.mul_le_mul_right (Fintype.card X) n
      rw [sq]
      omega
    simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right (Fintype.card X ^ D) bound
  · intro i x _
    obtain ⟨⟨k,z⟩, rfl⟩ := chart.surjective x
    simp only [π, action, chart.symm_apply_apply]
  · intro i z
    change (word i).val (chart (0,z)) = chart (0,b i z)
    simpa only [zero_add] using action i 0 z
  · exact even

end BabaiSeressOddBlockLifts

#print axioms BabaiSeressOddBlockLifts.short_even_order_lift
#print axioms BabaiSeressOddBlockLifts.diameter_of_marked_odd_blocks
#print axioms BabaiSeressOddBlockLifts.diameter_of_full_cycle_seven_blocks
