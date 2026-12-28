import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# An order-three symmetry in the modulo-three cube colouring

Index a binary basis by triples. If an algebra automorphism cycles the three
members of every triple, the fixed vectors have constant coefficients within
each triple. Every fixed vector therefore has Hamming weight divisible by three.
The fixed vectors are closed under addition and cubing. This applies in degree
`3*m` to a normal basis, using the `m`-fold Frobenius to cycle the triples.
-/
namespace Erdos564NormalBasis
open Finset
open scoped BigOperators
noncomputable section

abbrev Bit := ZMod 2
abbrev Index (m : ℕ) := Fin 3 × Fin m

private def rotate {m : ℕ} (ij : Index m) : Index m := (ij.1 + 1, ij.2)

variable {m : ℕ} {K : Type*} [Field K] [Algebra Bit K]

def weight (B : Module.Basis (Index m) Bit K) (x : K) : ℕ :=
  (univ.filter fun ij => B.equivFun x ij ≠ 0).card

/-- An automorphism permuting the basis permutes every coordinate.
Here its action consists of disjoint triples. -/
private theorem coord_rotate (B : Module.Basis (Index m) Bit K) (s : K ≃ₐ[Bit] K)
    (cycle : ∀ ij, s (B ij) = B (rotate ij)) (x : K) (ij : Index m) :
    B.equivFun (s x) (rotate ij) = B.equivFun x ij := by
  let R : Index m ≃ Index m := (Equiv.addRight (1 : Fin 3)).prodCongr (Equiv.refl _)
  have rep : s x = B.equivFun.symm (fun j => B.equivFun x (R.symm j)) := by
    rw [B.equivFun_symm_apply, ← B.sum_equivFun x, map_sum]
    conv_rhs => rw [B.sum_equivFun x]
    simp_rw [map_smul, cycle]
    change (∑ i, B.equivFun x i • B (R i)) = _
    simpa only [R.symm_apply_apply] using R.sum_comp (fun j => B.equivFun x (R.symm j) • B j)
  rw [rep, B.equivFun.apply_symm_apply]
  change B.equivFun x (R.symm (R ij)) = _
  rw [R.symm_apply_apply]

theorem fixed_weight (B : Module.Basis (Index m) Bit K) (s : K ≃ₐ[Bit] K)
    (cycle : ∀ ij, s (B ij) = B (rotate ij)) {x : K} (hx : s x = x) :
    weight B x % 3 = 0 := by
  classical
  have h (a : Fin 3) (i : Fin m) : B.equivFun x (a,i) = B.equivFun x (0,i) := by
    have h0 := coord_rotate B s cycle x (0,i)
    have h1 := coord_rotate B s cycle x (1,i)
    rw [hx] at h0 h1
    change B.equivFun x (1,i) = _ at h0
    change B.equivFun x (2,i) = _ at h1
    fin_cases a <;> first | rfl | exact h0 | exact h1.trans h0
  let U := univ.filter (fun i : Fin m => B.equivFun x (0,i) ≠ 0)
  have he : (univ.filter fun ij => B.equivFun x ij ≠ 0) = (univ : Finset (Fin 3)) ×ˢ U := by
    ext ⟨a,i⟩
    simp only [U, mem_filter, mem_univ, true_and, mem_product, h]
  rw [weight, he, card_product]; simp

private def encode (B : Module.Basis (Index m) Bit K) (v : Fin m → Bit) : K :=
  B.equivFun.symm (fun ij => v ij.2)

private theorem encode_injective (B : Module.Basis (Index m) Bit K) : Function.Injective (encode B) := by
  intro u v huv
  have hh := B.equivFun.symm.injective huv
  exact funext fun i => congrFun hh (0,i)

private theorem encode_fixed (B : Module.Basis (Index m) Bit K) (s : K ≃ₐ[Bit] K)
    (cycle : ∀ ij, s (B ij) = B (rotate ij)) (v : Fin m → Bit) : s (encode B v) = encode B v := by
  apply B.equivFun.injective
  funext ⟨a,i⟩
  have h (b : Fin 3) := coord_rotate B s cycle (encode B v) (b,i)
  have coord (j : Index m) : B.equivFun (encode B v) j = v j.2 := by
    unfold encode
    rw [B.equivFun.apply_symm_apply]
  rw [coord]
  fin_cases a
  · exact (h 2).trans (coord (2,i))
  · exact (h 0).trans (coord (0,i))
  · exact (h 1).trans (coord (1,i))

-- The elementary two-colour graph Ramsey recursion from Erdos564PowerBasis.
private def GraphClique {V : Type*} (g : V → V → Bool) (S : Finset V) (b : Bool) (k : ℕ) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ (T : Set V).Pairwise (fun x y => g x y = b)

private theorem singletonClique {V : Type*} (g : V → V → Bool) {S : Finset V} (b : Bool)
    (hs : S.Nonempty) : GraphClique g S b 1 := by
  obtain ⟨v,hv⟩ := hs
  exact ⟨{v}, by simpa, by simp, by simp⟩

private theorem liftClique {V : Type*} [DecidableEq V] {g : V → V → Bool} {S : Finset V}
    (sym : ∀ x y, g x y = g y x) {v : V} (hv : v ∈ S) {b : Bool} {k : ℕ}
    (h : GraphClique g ((S.erase v).filter (fun x => g v x = b)) b k) :
    GraphClique g S b (k+1) := by
  obtain ⟨T,ht,hk,hp⟩ := h
  have inS {x} (hx : x ∈ T) := mem_filter.mp (ht hx)
  have hvT : v ∉ T := fun hh => (mem_erase.mp (inS hh).1).1 rfl
  refine ⟨insert v T, insert_subset hv (fun x hx => (mem_erase.mp (inS hx).1).2),
    by rw [card_insert_of_notMem hvT, hk], ?_⟩
  rw [coe_insert, Set.pairwise_insert]
  exact ⟨hp, fun y hy _ => ⟨(inS hy).2, (sym y v).trans (inS hy).2⟩⟩

private theorem weakenClique {V : Type*} {g : V → V → Bool} {S T : Finset V} {b : Bool} {k : ℕ}
    (h : GraphClique g T b k) (ht : T ⊆ S) : GraphClique g S b k := by
  obtain ⟨U,hu,hk,hp⟩ := h
  exact ⟨U, fun _ hx => ht (hu hx), hk, hp⟩

private theorem graphRamsey {V : Type*} [DecidableEq V] (g : V → V → Bool)
    (sym : ∀ x y, g x y = g y x) (r b : ℕ) (S : Finset V) (hs : 2^(r+b) ≤ S.card) :
    GraphClique g S true (r+1) ∨ GraphClique g S false (b+1) := by
  have hpos : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
  match r, b with
  | 0, _ => exact Or.inl (singletonClique g true hpos)
  | _+1, 0 => exact Or.inr (singletonClique g false hpos)
  | r+1, b+1 =>
    obtain ⟨v,hv⟩ := hpos
    let A := (S.erase v).filter (fun x => g v x = true)
    let B := (S.erase v).filter (fun x => g v x = false)
    have hsum : A.card + B.card = S.card - 1 := by
      simpa [A,B,card_erase_of_mem hv] using
        (card_filter_add_card_filter_not (s := S.erase v) (p := fun x => g v x = true))
    have ha : A ⊆ S := fun _ hx => (mem_erase.mp (mem_filter.mp hx).1).2
    have hb : B ⊆ S := fun _ hx => (mem_erase.mp (mem_filter.mp hx).1).2
    have he : 2^((r+1)+(b+1)) = 2^(r+(b+1))*2 := by rw [show (r+1)+(b+1) = r+(b+1)+1 by omega, pow_succ]
    by_cases hA : 2^(r+(b+1)) ≤ A.card
    · rcases graphRamsey g sym r (b+1) A hA with h | h
      · exact Or.inl (liftClique sym hv h)
      · exact Or.inr (weakenClique h ha)
    · have hB : 2^((r+1)+b) ≤ B.card := by rw [show r+1+b = r+(b+1) by omega]; omega
      rcases graphRamsey g sym (r+1) b B hB with h | h
      · exact Or.inl (weakenClique h hb)
      · exact Or.inr (liftClique sym hv h)
termination_by r+b

/-- A fixed subfield on `2^m` vertices forces `r+1` monochromatic vertices for
an arbitrary symmetric pair correction, as soon as `2*r ≤ m`. -/
theorem monochromatic_set (B : Module.Basis (Index m) Bit K) (s : K ≃ₐ[Bit] K)
    (cycle : ∀ ij, s (B ij) = B (ij.1 + 1, ij.2)) (r : ℕ) (hr : 2*r ≤ m)
    (decode : ℕ → Bool) (g : K → K → Bool) (sym : ∀ x y, g x y = g y x) :
    ∃ T : Finset K, T.card = r+1 ∧ ∃ b : Bool,
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
        (decode (weight B ((x+y+z)^3) % 3) ^^ g x y ^^ g x z ^^ g y z) = b := by
  classical
  let S := univ.image (encode B)
  have hS : S.card = 2^m := by simp [S, card_image_of_injective _ (encode_injective B), Bit, ZMod.card]
  have size : 2^(r+r) ≤ S.card := by
    rw [hS]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c,T,ht,hcard,pw⟩ : ∃ c, GraphClique g S c (r+1) := by
    rcases graphRamsey g sym r r S size with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have fixed {x} (hx : x ∈ T) : s x = x := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp (ht hx)
    exact encode_fixed B s cycle v
  refine ⟨T,hcard,decode 0 ^^ c ^^ c ^^ c,?_⟩
  intro x hx y hy z hz hxy hxz hyz
  rw [pw hx hy hxy, pw hx hz hxz, pw hy hz hyz, fixed_weight B s cycle (by simp [fixed hx, fixed hy, fixed hz])]

end
end Erdos564NormalBasis
