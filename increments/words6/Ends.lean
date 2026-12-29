import Alignment
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

namespace Words6
notation "L6" => Fin 6
notation "I3" => Fin 3
abbrev Slot := Bool × I3
abbrev Row := I3 → L6 → ℤ

def score (P : Row) (s : Slot) (x : L6) : ℤ :=
  if s.1 then P s.2 x else -P s.2 x

def Head (P : Row) (x : L6) (s : Slot) : Prop :=
  ∀ z, z ≠ x → score P s x < score P s z

def Near (P : Row) (x y : L6) (s : Slot) : Prop :=
  ∀ z, z ≠ x → z ≠ y → score P s x < score P s z

structure Orders (P : Row) : Prop where
  sep : ∀ s x y, x ≠ y → score P s x ≠ score P s y
  turn : ∀ b x y, x ≠ y → ∃ i, score P (b,i) x < score P (b,i) y

variable {P : Row} {x y : L6} {s t : Slot}

theorem Head.unique (a : Head P x s) (b : Head P y s) : x = y := by
  by_contra n
  exact lt_asymm (a y (Ne.symm n)) (b x n)

theorem Near.other (a : Near P x y s) (h : Orders P) (n : ¬ Head P x s) :
    score P s y < score P s x ∧ Head P y s := by
  have e : x ≠ y := by
    rintro rfl
    exact n (fun z hz => a z hz hz)
  have d : score P s y < score P s x := by
    by_contra he
    apply n
    intro z hz
    by_cases f : z = y
    · subst z; exact lt_of_le_of_ne (le_of_not_gt he) (h.sep s x y e)
    exact a z hz f
  refine ⟨d, fun z hz => ?_⟩
  by_cases g : z = x
  · subst z; exact d
  exact lt_trans d (a z g hz)

theorem flip_lt {b : Bool} {i : I3} :
    score P (!b,i) x < score P (!b,i) y ↔ score P (b,i) y < score P (b,i) x := by
  cases b <;> simp [score]

private theorem spare (x y z t : L6) : ∃ u, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ t := by
  by_contra! h
  have incl : Finset.univ ⊆ ({x,y,z,t} : Finset L6) := by
    intro a _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases p : a = x
    · exact .inl p
    by_cases q : a = y
    · exact .inr (.inl q)
    by_cases r : a = z
    · exact .inr (.inr (.inl r))
    exact .inr (.inr (.inr (h a p q r)))
  have h1 := Finset.card_le_card incl
  have h2 := Finset.card_insert_le x ({y,z,t} : Finset L6)
  have h3 := Finset.card_insert_le y ({z,t} : Finset L6)
  have h4 := Finset.card_insert_le z ({t} : Finset L6)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at *
  omega

/-- Three distinct partners cannot all be immediately outside the same
non-endpoint in a system of three permutations with no fixed pair order. -/
private theorem two_same (h : Orders P) {z w : L6} {b : Bool} {i j : I3}
    (n : ∀ s, ¬ Head P x s)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (hxw : x ≠ w)
    (a : Near P x y (b,i)) (c : Near P x z (b,j)) (d : Near P x w t) : False := by
  have hij : i ≠ j := by
    rintro rfl
    exact hyz ((a.other h (n _)).2.unique (c.other h (n _)).2)
  obtain ⟨u,hu,huy,huz,huw⟩ := spare x y z w
  obtain ⟨k,hk⟩ := h.turn b u x hu
  have hki : k ≠ i := by rintro rfl; exact lt_asymm hk (a u hu huy)
  have hkj : k ≠ j := by rintro rfl; exact lt_asymm hk (c u hu huz)
  obtain ⟨f,l⟩ := t
  by_cases e : f = b
  · subst f
    have hli : l ≠ i := by
      rintro rfl
      exact hyw ((a.other h (n _)).2.unique (d.other h (n _)).2)
    have hlj : l ≠ j := by
      rintro rfl
      exact hzw ((c.other h (n _)).2.unique (d.other h (n _)).2)
    have hlk : l ≠ k := by rintro rfl; exact lt_asymm hk (d u hu huw)
    omega
  · have he : f = !b := by cases b <;> cases f <;> simp_all
    subst f
    have hli : l ≠ i := by
      rintro rfl
      exact lt_asymm (flip_lt.mp (d u hu huw)) (a u hu huy)
    have hlj : l ≠ j := by
      rintro rfl
      exact lt_asymm (flip_lt.mp (d u hu huw)) (c u hu huz)
    obtain ⟨p,hp⟩ := h.turn b w x (Ne.symm hxw)
    have hpi : p ≠ i := by rintro rfl; exact lt_asymm hp (a w hxw.symm hyw.symm)
    have hpj : p ≠ j := by rintro rfl; exact lt_asymm hp (c w hxw.symm hzw.symm)
    have heq : p = l := by omega
    subst p
    exact lt_asymm hp (flip_lt.mp (d.other h (n _)).1)

theorem end_of_three (h : Orders P) {z w : L6} {u : Slot}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (a : Near P x y s) (c : Near P x z t) (d : Near P x w u) :
    ∃ q, Head P x q := by
  by_contra! n
  obtain ⟨b,i⟩ := s
  obtain ⟨f,j⟩ := t
  obtain ⟨g,k⟩ := u
  by_cases e : b = f
  · subst f; exact two_same h n hyz hyw hzw hxw a c d
  by_cases e' : b = g
  · subst g; exact two_same h n hyw hyz hzw.symm hxz a d c
  have : f = g := by cases b <;> cases f <;> cases g <;> simp_all
  subst g
  exact two_same h n hzw hyz.symm hyw.symm hxy c d a

theorem slots (h : ∀ x, ∃ s, Head P x s) :
    ∃ f : L6 ≃ Slot, ∀ x, Head P x (f x) := by
  choose g hg using h
  have inj : Function.Injective g := by
    intro x y e
    exact (hg x).unique (e.symm ▸ hg y : Head P y (g x))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [Slot]⟩), hg⟩

/-- The second letter from an end cannot itself lead from that side. -/
theorem own_slot (h : Orders P) (f : L6 ≃ Slot) (heads : ∀ x, Head P x (f x))
    {b : Bool} {i : I3} (a : Near P x y (b,i))
    (hx : (f x).1 = b) (hy : (f y).1 = b) : f x = (b,i) := by
  by_contra n
  obtain ⟨j,hj⟩ : ∃ j, f x = (b,j) := ⟨(f x).2, by simp [← hx]⟩
  have hji : j ≠ i := by rintro rfl; exact n hj
  obtain ⟨k,hk⟩ : ∃ k : I3, k ≠ i ∧ k ≠ j := by
    by_cases p : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,p.1.symm,p.2.symm⟩
    by_cases q : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,q.1.symm,q.2.symm⟩
    exact ⟨2,by omega,by omega⟩
  let z := f.symm (!b,k)
  have hz : f z = (!b,k) := f.apply_symm_apply _
  have zx : z ≠ x := by
    intro he
    rw [he,hj] at hz
    exact hk.2 (congrArg Prod.snd hz.symm)
  have zy : z ≠ y := by
    intro he
    have eq := congrArg Prod.fst hz
    rw [he,hy] at eq
    cases b <;> simp at eq
  obtain ⟨l,hl⟩ := h.turn b z x zx
  have hli : l ≠ i := by rintro rfl; exact lt_asymm hl (a z zx zy)
  have hlj : l ≠ j := by
    rintro rfl
    exact lt_asymm hl ((hj ▸ heads x : Head P x (b,l)) z zx)
  have hlk : l = k := by omega
  subst l
  have g : Head P z (!b,k) := hz ▸ heads z
  exact lt_asymm hl (flip_lt.mp (g x zx.symm))

#print axioms end_of_three
#print axioms slots
#print axioms own_slot
end Words6
