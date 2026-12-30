import OneAxis
namespace DelacorteRadialBound.Pack.Nested
open Finset
variable {n : ℕ} [NeZero n]

/-- For an unpinned class, it suffices to verify divisibility over the
    prefix and to count the distinct labels in it. -/
def describes (b : Band n) (d k : ℕ) : Prop :=
  k = n*n/d ∧ k ≤ b.count ∧ ∀ j ∈ range k, d ∣ (b.tile j).val + 1

instance (b : Band n) (d k : ℕ) : Decidable (describes b d k) := by
  unfold describes;infer_instance

theorem described {b : Band n} {k d : ℕ}
    (undo : ∀ j ∈ range b.count, b.index (b.tile j) = j)
    (h : describes b d k) : group n d = (range k).image b.tile := by
  have small (i : ℕ) (hi : i ∈ range k) : b.index (b.tile i) = i :=
    undo i (mem_range.mpr ((mem_range.mp hi).trans_le h.2.1))
  have inj : Set.InjOn b.tile ↑(range k) := by
    intro i hi j hj eq
    simpa only [small i hi,small j hj] using congrArg b.index eq
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,h.2.2 j hj⟩
  rw [card_image_of_injOn inj,card_range,group_card,h.1]

def indices (b : Band n) :=
  (List.range (n*n)).all fun z =>
    let j := b.slot[z]?.getD b.count
    decide (b.count ≤ j) || (((b.free[j]?.getD 0).val == z))

theorem back {b : Band n} (t : indices b = true) :
    ∀ i : Label n, b.index i < b.count → b.tile (b.index i) = i := by
  intro i lt
  have a := List.all_eq_true.mp t i.val (List.mem_range.mpr i.isLt)
  change (decide (b.count ≤ b.index i) || ((b.tile (b.index i)).val == i.val)) = true at a
  rw [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact Fin.ext (a.resolve_left (not_le.mpr lt))

def basic (b : Band n) (sc : ℤ) : Prop :=
  b.rate = sc * (b.d.totient : ℤ) ∧ 1 < n*n/b.d ∧ b.frozen = ∅ ∧
  (∀ j ∈ range b.count, b.index (b.tile j) = j) ∧ indices b = true ∧
  describes b b.d b.count ∧ b.bX = (b.count:ℤ)*(1-n) ∧ b.bY = b.bX

instance (b : Band n) (sc : ℤ) : Decidable (basic b sc) := by unfold basic;infer_instance

theorem accurate {b : Band n} {sc : ℤ} (v : basic b sc)
    (pins : Array (Option (Cell n))) : b.accurate pins sc := by
  obtain ⟨rate,live,empty,undo,other,desc,bx,by'⟩ := v
  refine ⟨rate,live,?_,?_,undo,back other,?_,?_,?_⟩
  · rw [empty,union_empty];exact described undo desc
  · simp [empty]
  · simp [empty]
  · simp [Band.bias,empty,bx]
  simp [Band.bias,empty,by',bx]

def relates (c : Cut n) (b : Band n) (sc : ℤ) : Prop :=
  describes b c.d c.len ∧ c.d ≤ n*n ∧ 1 < n*n/c.d ∧ c.rate = sc * (c.d.totient : ℤ) ∧
    c.frozen = ∅ ∧ c.bX = (c.len:ℤ)*(1-n) ∧ c.bY = c.bX

instance (c : Cut n) (b : Band n) (sc : ℤ) : Decidable (relates c b sc) := by
  unfold relates;infer_instance

theorem checkpoint {c : Cut n} {b : Band n} {sc : ℤ} (g : basic b sc)
    (v : relates c b sc) (pins : Array (Option (Cell n))) : c.correct b pins sc := by
  obtain ⟨d,rangeD,live,rate,e,x,y⟩ := v
  refine ⟨d.2.1,rangeD,live,rate,?_,?_,?_,?_,?_⟩
  · rw [e,union_empty];exact described g.2.2.2.1 d
  · simp [e]
  · simp [e]
  · simp [Cut.bias,e,x]
  simp [Cut.bias,e,y,x]

def short (p : Bundle n) (sc : ℤ) : Prop :=
  basic p.base sc ∧ (∀ j ∈ p.ids, relates (p.cut j) p.base sc) ∧
  (∀ i ∈ p.ids, ∀ j ∈ p.ids, p.key i = p.key j → i = j) ∧
  checked n p.base.count p.base.X p.dx (p.bill Cut.bX) = true

instance (p : Bundle n) (sc : ℤ) : Decidable (short p sc) := by unfold short;infer_instance

theorem shortcut (p : Bundle n) {pins : Array (Option (Cell n))} {sc : ℤ}
    (e : p.base.X = p.base.Y) (r : p.dx = p.dy) (a : short p sc) :
    p.check pins sc := by
  apply p.bothAxes e r
  refine ⟨accurate a.1 pins,fun j h => checkpoint a.1 (a.2.1 j h) pins,
      a.2.2.1,a.2.2.2,fun j h => ?_⟩
  exact (a.2.1 j h).2.2.2.2.2.2.symm

end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteRadialBound.Pack.Nested.described
#print axioms DelacorteRadialBound.Pack.Nested.shortcut
