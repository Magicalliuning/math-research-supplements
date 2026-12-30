import Boundary
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! Single omissions fill the endpoints. The double omission of the
two facing endpoints at a boundary selects one side of that boundary. -/

namespace Words6.EvenSide
variable {L R : Type} {E : L → R → Prop} {k : ℕ}

def Single (E : L → R → Prop) : Prop :=
  ∀ x, ∃ r, ∀ z, ¬ E z r ↔ z = x

def Doubles (E : L → R → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃ r, ∀ z, ¬ E z r ↔ z = x ∨ z = y

def Omissions (E : L → R → Prop) (k : ℕ) : Prop :=
  ∀ D : Finset L, D.Nonempty → D.card < k → ∃ r, ∀ z, ¬ E z r ↔ z ∈ D

theorem Omissions.single (h : Omissions E k) (hk : 3 ≤ k) : Single E := by
  classical
  intro x
  obtain ⟨r,q⟩ := h {x} (by simp) (by simp; omega)
  exact ⟨r,fun z => (q z).trans Finset.mem_singleton⟩

theorem Omissions.doubles (h : Omissions E k) (hk : 3 ≤ k) : Doubles E := by
  classical
  intro x y n
  obtain ⟨r,q⟩ := h {x,y} (by simp) (by rw [Finset.card_pair n]; omega)
  exact ⟨r,fun z => (q z).trans (by simp)⟩

theorem Single.triples [Fintype L] (h : Single E) (size : 4 ≤ Fintype.card L) :
    Triple E := by
  classical
  intro x y z
  have a := Finset.card_insert_le x ({y,z} : Finset L)
  have b := Finset.card_insert_le y ({z} : Finset L)
  rw [Finset.card_singleton] at b
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset L).card < Finset.univ.card by rw [Finset.card_univ]; omega)
  obtain ⟨r,q⟩ := h u
  refine ⟨r,?_,?_,?_⟩ <;> by_contra n
  · exact hu (by rw [← (q x).mp n]; simp)
  · exact hu (by rw [← (q y).mp n]; simp)
  · exact hu (by rw [← (q z).mp n]; simp)

namespace Trace

variable (T : Trace E k)

theorem miss {r : R} {s : Port k} {x : L} (h : T.cut r s x) : ¬ E x r :=
  (T.exactMiss _ _).mpr ⟨s,h⟩

/-- The first letter met from a port must belong to every nonempty cut there. -/
def Heads (f : Port k ≃ L) : Prop :=
  ∀ r s x, T.cut r s x → T.cut r s (f s)

theorem saturate [Fintype L] (size : Fintype.card L = 2*k) (h : Single E) :
    ∃ f, T.Heads f := by
  classical
  choose r hR using h
  have all : ∀ x, ∃ s, T.cut (r x) s x :=
    fun x => (T.exactMiss _ _).mp ((hR x x).mpr rfl)
  choose g hg using all
  have inj : Function.Injective g := by
    intro x y e
    rcases T.nested _ _ _ _ _ (hg x) (show T.cut (r y) (g x) y by rw [e]; exact hg y)
      with a|a
    · exact ((hR x y).mp (T.miss a)).symm
    exact (hR y x).mp (T.miss a)
  let u := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [Port,size]⟩)
  refine ⟨u.symm,fun q s x hx => ?_⟩
  have v : g (u.symm s) = s := u.apply_symm_apply s
  have p := hg (u.symm s)
  rw [v] at p
  rcases T.nested _ _ _ _ _ hx p with a|a
  · exact a
  exact ((hR _ _).mp (T.miss a)) ▸ hx

/-- A cut reaching another head on the same side must include the
opposite letter at this particular boundary. -/
def Guard (f : Port k ≃ L) (b : Bool) (i : Fin k) : Prop :=
  ∀ (r : R) (j : Fin k), j ≠ i →
    T.cut r (b,i) (f (b,j)) → ¬ E (f (!b,i)) r

theorem facing (f : Port k ≃ L) (heads : T.Heads f) (h : Doubles E) (i : Fin k) :
    ∃ b, T.Guard f b i := by
  have ne : f (true,i) ≠ f (false,i) := f.injective.ne (by simp)
  obtain ⟨r,D⟩ := h _ _ ne
  have where_cut : ∀ s x, T.cut r s x → s = (true,i) ∨ s = (false,i) := by
    intro s x hx
    exact ((D _).mp (T.miss (heads _ _ _ hx))).imp
      (fun e => f.injective e) (fun e => f.injective e)
  obtain ⟨s,a⟩ := (T.exactMiss _ _).mp ((D _).mpr (.inl rfl))
  obtain ⟨t,c⟩ := (T.exactMiss _ _).mp ((D _).mpr (.inr rfl))
  have cross : ∃ b : Bool, T.cut r (b,i) (f (!b,i)) := by
    rcases where_cut s _ a with e|e
    · subst s
      rcases where_cut t _ c with u|u
      · subst t; exact ⟨true,c⟩
      subst t; exact (T.one r i _ _ a c).elim
    subst s; exact ⟨false,a⟩
  obtain ⟨b,hb⟩ := cross
  refine ⟨b,fun q j ji hj => ?_⟩
  rcases T.nested _ _ _ _ _ hj hb with a'|a'
  · exact T.miss a'
  exfalso
  rcases (D _).mp (T.miss a') with g|g <;> exact ji (congrArg Prod.snd (f.injective g))

end Trace

#print axioms Trace.saturate
#print axioms Trace.facing
end Words6.EvenSide
