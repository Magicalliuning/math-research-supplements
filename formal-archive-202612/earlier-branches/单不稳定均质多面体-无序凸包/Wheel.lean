import Rays

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section


theorem firstOf {α : Type} (R : α → α → Prop) {A : Set α} (fin : A.Finite)
    (non : A.Nonempty) (total : ∀ a ∈ A, ∀ b ∈ A, a≠b → R a b ∨ R b a)
    (tr : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R a c) :
    ∃ a ∈ A, ∀ b ∈ A, b ≠ a → R a b := by
  classical
  induction A,fin using Set.Finite.induction_on with
  | empty => exact False.elim (Set.not_nonempty_empty non)
  | @insert x A _ _ ih =>
    by_cases h : A.Nonempty
    · have m := Set.subset_insert x A
      obtain ⟨a,ha,H⟩ := ih h (fun a ha b hb => total a (m ha) b (m hb))
        (fun a ha b hb c hc => tr a (m ha) b (m hb) c (m hc))
      by_cases g : R x a
      · refine ⟨x,Set.mem_insert _ _,?_⟩
        rintro b (rfl|hb) ne
        · exact False.elim (ne rfl)
        by_cases e : b=a
        · exact e.symm ▸ g
        exact tr x (Set.mem_insert _ _) a (m ha) b (m hb) g (H b hb e)
      refine ⟨a,m ha,?_⟩
      rintro b (rfl|hb) ne
      · exact (total _ (Set.mem_insert _ _) _ (m ha) ne).resolve_left g
      exact H _ hb ne
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨x,by simp,by simp⟩

/-- A directed edge supported by all the other extreme points. -/
structure Wheel (S : Set Plane) where
  next : sites S → sites S
  prev : sites S → sites S
  back : Function.LeftInverse prev next
  forth : Function.RightInverse prev next
  move : ∀ a, next a ≠ a
  edge : ∀ a b, b≠a → b≠next a → 0<det a (next a) b

variable {S : Set Plane}

theorem successor (fin : S.Finite) (dim : full S) (a : sites S) :
    ∃ b : sites S, b≠a ∧ ∀ c : sites S, c≠a → c≠b → 0<det a b c := by
  let _ := (finiteSites fin).fintype
  let _ : Nontrivial (sites S) := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1<3) (large fin dim))
  obtain ⟨z,hz⟩ := exists_ne a
  refine firstOf (fun b c : sites S => 0<det a b c)
    (Set.toFinite {b | b≠a}) ⟨z,hz⟩ ?_ (fun b _ c _ d _ => advance fin a b c d)
  intro b hb c hc ne
  rcases (noThree fin a b c (Ne.symm hb) (Ne.symm hc) ne).lt_or_gt with h|h
  · exact Or.inr (by rw [swap];exact neg_pos.mpr h)
  exact Or.inl h

theorem buildWheel (fin : S.Finite) (dim : full S) : Nonempty (Wheel S) := by
  classical
  choose N move edge using successor fin dim
  have inj : Function.Injective N := by
    intro a b e
    by_contra ne
    have u := edge a b (Ne.symm ne) (by rw [e];exact (move b).symm)
    have v := edge b a ne (by rw [← e];exact (move a).symm)
    rw [e,cycle,cycle,swap] at u
    linarith
  let _ := (finiteSites fin).fintype
  let g := Equiv.ofBijective N ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨N,g.symm,g.left_inv,g.right_inv,move,edge⟩

theorem Wheel.side (d : Wheel S) (a b : sites S) :
    0≤det a (d.next a) b := by
  by_cases h : b=a
  · simp [h,det,turn]
  by_cases e : b=d.next a
  · simp [e,det,turn,mul_comm]
  exact (d.edge a b h e).le

theorem Wheel.support (d : Wheel S) (fin : S.Finite) (a : sites S)
    (p : Plane) (hp : p ∈ convexHull ℝ S) : 0≤det a (d.next a) p := by
  rw [← rebuild fin] at hp
  exact extSide _ _ (fun q hq => d.side a ⟨q,hq⟩) _ hp


theorem Wheel.centre (d : Wheel S) (fin : S.Finite) (dim : full S) :
    ∃ p : Plane, ∀ a : sites S, 0<det a (d.next a) p := by
  obtain ⟨u,U,v,V,z,Z,h⟩ := triple fin dim
  refine ⟨((u.1+v.1+z.1)/3,(u.2+v.2+z.2)/3),?_⟩
  intro a
  have e : det a (d.next a) ((u.1+v.1+z.1)/3,(u.2+v.2+z.2)/3)=
    (det a (d.next a) u+det a (d.next a) v+det a (d.next a) z)/3 := by
      simp only [det,turn,pp];ring
  rw [e]
  by_contra! bad
  have ends (p : Plane) (hp : p ∈ sites S) (t : det a (d.next a) p ≤ 0) :
      p=a.val ∨ p=(d.next a).val := by
    by_contra! k
    exact t.not_gt (d.edge a ⟨p,hp⟩ (fun r => k.1 (congrArg Subtype.val r))
      (fun r => k.2 (congrArg Subtype.val r)))
  have A := d.side a ⟨u,U⟩
  have B := d.side a ⟨v,V⟩
  have C := d.side a ⟨z,Z⟩
  dsimp only at A B C
  have q := ends u U (by linarith only [A,B,C,bad])
  have r := ends v V (by linarith only [A,B,C,bad])
  have s := ends z Z (by linarith only [A,B,C,bad])
  apply h
  rcases q with rfl|rfl <;> rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
    simp [det,turn,mul_comm]

theorem Wheel.positive (d : Wheel S) {p : Plane} (h : ∀ a : sites S, 0<det a (d.next a) p)
    (a : sites S) : 0<det (d.prev a) a (d.next a) := by
  have e : d.next a ≠ d.prev a := by
    intro m
    have q := h (d.prev a)
    rw [d.forth,← m,cycle,swap] at q
    linarith only [q,h a]
  have w := d.edge (d.prev a) (d.next a) e (by rw [d.forth];exact d.move a)
  rw [d.forth] at w;exact w

end
end Unordered
