import RootedStar
import PathReservoir

/-! From a four-colour table of possible right coordinates, extract a
tuple, a common set of future rounds, fixed side paths, and a dense
set of centre paths still available. The comparisons need not factor
through any short label on the paths. -/

namespace OneFork
open Finset Function

variable {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
  {P : U → Type*} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

abbrev Code (m : ℕ) (U : Type*) := (Fin m → U) × Finset (Fin m)

def Valid (E : U → U → Bool × Bool)
    (B : ∀ x y, P x → P y → Finset (Fin m)) (F : Finset (Fin m))
    (p : ∀ u, P u) (r : Code m U) : Prop :=
  Injective r.1 ∧ (∃ c, ∀ i j, i ≠ j → E (r.1 i) (r.1 j) = c) ∧
  r.2 ⊆ F ∧ F.card ≤ 2 * r.2.card ∧
    ∀ i, i ≠ 0 → B (r.1 0) (r.1 i) (p (r.1 0)) (p (r.1 i)) = r.2

omit [DecidableEq U] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem choose_code (two : 2 ≤ m)
    (E : U → U → Bool × Bool) (sym : ∀ x y, E x y = E y x)
    (B : ∀ x y, P x → P y → Finset (Fin m)) (F : Finset (Fin m))
    (sub : ∀ x y a b, x ≠ y → B x y a b ⊆ F)
    (part : ∀ x y a b, x ≠ y → (B x y a b).card + (B y x b a).card = F.card)
    (room : 2^(20*m) ≤ Fintype.card U) (p : ∀ u, P u) :
    ∃ r, Valid E B F p r := by
  classical
  obtain ⟨c,Y,_,size,mono,x,hx,w,star⟩ := RootedStar.masked m E
    (fun x y => B x y (p x) (p y)) F sym (fun x y => part x y _ _) univ
    (by simpa using room)
  have sz : m ≤ Fintype.card Y := by simpa using size
  let e := Fintype.equivFin Y
  let g := Fin.castLEEmb sz
  let s := Equiv.swap (g 0) (e ⟨x,hx⟩)
  let f : Fin m → U := fun i => (e.symm (s (g i))).val
  have inj : Injective f := by
    intro i j eq
    exact g.injective (s.injective (e.symm.injective (Subtype.ext eq)))
  have mem : ∀ i, f i ∈ Y := fun i => (e.symm (s (g i))).property
  have cen : f 0 = x := by simp [f,s]
  have good (i : Fin m) (ne : i ≠ 0) :
      F.card ≤ 2 * (B (f 0) (f i) (p (f 0)) (p (f i))).card ∧
      B (f 0) (f i) (p (f 0)) (p (f i)) = w := by
    rw [cen]
    exact star _ (mem i) (by rw [← cen]; exact inj.ne ne)
  let t : Fin m := ⟨1,two⟩
  have nt : t ≠ 0 := by simp [t,Fin.ext_iff]
  obtain ⟨big,eq⟩ := good t nt
  rw [eq] at big
  refine ⟨(f,w),inj,⟨c,fun i j h => mono _ (mem i) _ (mem j) (inj.ne h)⟩,?_,big,
    fun i h => (good i h).2⟩
  change w ⊆ F
  rw [← eq]
  exact sub _ _ _ _ (inj.ne (Ne.symm nt))

/-- Pin the side paths and retain the centre coordinate with density at
least the reciprocal of the number of possible codes. -/
theorem fork (two : 2 ≤ m)
    (E : U → U → Bool × Bool) (sym : ∀ x y, E x y = E y x)
    (B : ∀ x y, P x → P y → Finset (Fin m)) (F : Finset (Fin m))
    (sub : ∀ x y a b, x ≠ y → B x y a b ⊆ F)
    (part : ∀ x y a b, x ≠ y → (B x y a b).card + (B y x b a).card = F.card)
    (room : 2^(20*m) ≤ Fintype.card U) :
    ∃ (f : Fin m → U) (S : Finset (Fin m)) (p : ∀ u, P u) (R : Finset (P (f 0))),
      Injective f ∧ (∃ c, ∀ i j, i ≠ j → E (f i) (f j) = c) ∧
      S ⊆ F ∧ F.card ≤ 2 * S.card ∧ R.Nonempty ∧
      Fintype.card (P (f 0)) ≤ (Fintype.card U ^ m * 2^m) * R.card ∧
      ∀ z ∈ R, ∀ i, i ≠ 0 → B (f 0) (f i) z (p (f i)) = S := by
  classical
  choose recd spec using choose_code two E sym B F sub part room
  obtain ⟨r,p,hr⟩ := PathReservoir.leave_free recd (fun r => r.1 0)
  let R := univ.filter (fun z => recd (update p (r.1 0) z) = r)
  have size : Fintype.card (P (r.1 0)) ≤ (Fintype.card U ^ m * 2^m) * R.card := by
    simpa only [R,Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_finset] using hr
  have ne : R.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,mul_zero] at size
    exact (Nat.not_le_of_lt Fintype.card_pos) size
  have ok (z) (hz : z ∈ R) : Valid E B F (update p (r.1 0) z) r := by
    have val := spec (update p (r.1 0) z)
    rw [(mem_filter.mp hz).2] at val
    exact val
  obtain ⟨z,hz⟩ := id ne
  obtain ⟨inj,mono,su,big,_⟩ := ok z hz
  refine ⟨r.1,r.2,p,R,inj,mono,su,big,⟨z,hz⟩,size,?_⟩
  intro v hv i hi
  have eq := (ok v hv).2.2.2.2 i hi
  rw [update_self,update_of_ne (inj.ne hi)] at eq
  exact eq

#print axioms choose_code
#print axioms fork
end OneFork
