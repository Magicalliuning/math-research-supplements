import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A restricted colouring in Erdős problem 564

In a polynomial basis over the binary field, colour a triple using the Hamming weight
of the cube of its sum modulo three, followed by an arbitrary Boolean function and an
arbitrary symmetric correction on each of its three pairs. The theorem `monochromatic_set`
forces a set of `r + 1` vertices of one colour whenever `78 * r ≤ f.natDegree + 26` and
`0 < r`. Its vertices are distinct canonical representatives modulo the monic polynomial `f`.
Taking `f` irreducible gives the finite field of degree `f.natDegree`.

The encoding spaces the input coefficients thirteen positions apart. After cubing,
the multiplier fills nine distinct residue classes modulo thirteen, each with one copy
of the cubed input. Their combined Hamming weight is divisible by three. Graph Ramsey
on the encoded vertices then handles the symmetric pair correction.

The modulo-three decoder and pair correction are from the Left to Solve problem brief.
The unrestricted two-colour Ramsey lower bound remains open.
-/
namespace Erdos564PowerBasis
open Polynomial
open scoped BigOperators
noncomputable section

abbrev P := Polynomial (ZMod 2)

def multiplier : P := 1 + X + X ^ 4

def encode (p : P) : P := multiplier * expand (ZMod 2) 13 p

private def offsets : Finset ℕ := {0, 1, 2, 3, 4, 6, 8, 9, 12}

private theorem cube_multiplier : multiplier ^ 3 = ∑ i ∈ offsets, (X : P) ^ i := by
  simp [offsets, multiplier]
  rw [pow_succ, add_pow_char _ _ 2, add_pow_char _ _ 2]
  ring

private theorem coeff_copy (q : P) {i r : ℕ} (hi : i < 13) (hr : r < 13) (k : ℕ) :
    ((X ^ i : P) * expand (ZMod 2) 13 q).coeff (13 * k + r) =
      if i = r then q.coeff k else 0 := by
  rw [coeff_X_pow_mul', coeff_expand (by decide : 0 < 13)]
  split_ifs <;> first | rfl | (congr 1; omega)

private theorem coeff_copies (q : P) (k r : ℕ) (hr : r < 13) :
    (multiplier ^ 3 * expand (ZMod 2) 13 q).coeff (13 * k + r) =
      if r ∈ offsets then q.coeff k else 0 := by
  rw [cube_multiplier, Finset.sum_mul, finsetSum_coeff]
  calc
    _ = ∑ i ∈ offsets, (if i = r then q.coeff k else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact coeff_copy q (by simp [offsets] at hi; omega) hr k
    _ = _ := by simp

private theorem support_copies (q : P) :
    (multiplier ^ 3 * expand (ZMod 2) 13 q).support =
      (q.support ×ˢ offsets).image (fun z => 13 * z.1 + z.2) := by
  ext n
  rw [mem_support_iff]
  have hn : 13 * (n / 13) + n % 13 = n := by omega
  rw [← hn, coeff_copies q _ _ (by omega), hn]
  simp only [Finset.mem_image, Finset.mem_product, mem_support_iff]
  constructor
  · intro h
    by_cases hr : n % 13 ∈ offsets
    · exact ⟨(n / 13, n % 13), ⟨by simpa [hr] using h, hr⟩, hn⟩
    · simp [hr] at h
  · rintro ⟨⟨k,r⟩, ⟨hk,hr⟩, he⟩
    change 13*k+r = n at he
    have hr' : r < 13 := by simp [offsets] at hr; omega
    have hdiv : n / 13 = k := by omega
    have hmod : n % 13 = r := by omega
    simpa [hdiv, hmod, hr] using hk

theorem cube_weight (p : P) : ((encode p)^3).support.card = 9 * (p^3).support.card := by
  rw [encode, mul_pow, ← map_pow, support_copies]
  rw [Finset.card_image_iff.mpr ?_, Finset.card_product]
  · have : offsets.card = 9 := by decide
    rw [this, Nat.mul_comm]
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    have hi := (Finset.mem_product.mp ha).2
    have hj := (Finset.mem_product.mp hb).2
    have hil : i < 13 := by simp [offsets] at hi; omega
    have hjl : j < 13 := by simp [offsets] at hj; omega
    change 13*a+i = 13*b+j at he
    congr 1 <;> omega

private theorem multiplier_ne_zero : multiplier ≠ 0 := by
  intro h
  have hc := congrArg (fun u : P => u.coeff 0) h
  simp [multiplier, coeff_X_pow] at hc

theorem encode_injective : Function.Injective encode :=
  (mul_right_injective₀ multiplier_ne_zero).comp (expand_injective (by decide : 0 < 13))

theorem encode_add (p q : P) : encode (p + q) = encode p + encode q := by
  simp [encode, mul_add]

private theorem degree_encode_le (p : P) : (encode p).natDegree ≤ 4 + 13 * p.natDegree := by
  have h1 := natDegree_add_le (1 : P) X
  have h2 := natDegree_add_le (1 + X : P) (X ^ 4)
  simp only [natDegree_one, natDegree_X, natDegree_X_pow] at h1 h2
  have h3 : multiplier.natDegree ≤ 4 := by unfold multiplier; omega
  calc
    (encode p).natDegree ≤ multiplier.natDegree + (expand (ZMod 2) 13 p).natDegree := natDegree_mul_le
    _ ≤ 4 + 13 * p.natDegree := by rw [natDegree_expand]; omega

/-- Weight of the canonical power-basis representative after cubing in a monic quotient. -/
theorem quotient_cube_weight (f p : P) (hf : f.Monic) (m : ℕ) (hp : p.natDegree < m)
    (hd : 39 * m ≤ f.natDegree + 26) :
    (((encode p)^3 %ₘ f).support.card) = 9 * (p^3).support.card := by
  have h := degree_encode_le p
  have hc : ((encode p)^3).natDegree ≤ 3 * (encode p).natDegree := natDegree_pow_le
  rw [(modByMonic_eq_self_iff hf).mpr (degree_lt_degree (by omega)), cube_weight]

open Finset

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

/-- The power-basis model on representatives of the monic quotient. Pair colours may be arbitrary. -/
theorem monochromatic_set (f : P) (hf : f.Monic) (r : ℕ) (hr : 0 < r)
    (hd : 78*r ≤ f.natDegree + 26) (decode : ℕ → Bool)
    (g : P → P → Bool) (sym : ∀ x y, g x y = g y x) :
    ∃ T : Finset P, T.card = r+1 ∧ (∀ x ∈ T, x.degree < f.degree) ∧
      ∃ b : Bool, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
        (decode ((((x+y+z)^3 %ₘ f).support.card) % 3) ^^ g x y ^^ g x z ^^ g y z) = b := by
  classical
  let V := Fin (2*r) → ZMod 2
  let L := (degreeLTEquiv (ZMod 2) (2*r)).symm
  let E : V → P := fun u => encode (L u : P)
  let S := Finset.univ.image E
  have inj : Function.Injective E := encode_injective.comp (Subtype.val_injective.comp L.injective)
  have hS : S.card = 2^(2*r) := by simp [S, Finset.card_image_of_injective _ inj, V, ZMod.card]
  have repr (x : P) (hx : x ∈ S) : ∃ p : P, p.natDegree < 2*r ∧ x = encode p := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨L u, ?_, rfl⟩
    by_cases hzero : (L u : P) = 0
    · rw [hzero, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt hzero).mpr (mem_degreeLT.mp (L u).property)
  have size : 2^(r+r) ≤ S.card := by rw [hS, two_mul]
  obtain ⟨c,T,ht,hcard,pw⟩ : ∃ c, GraphClique g S c (r+1) := by
    rcases graphRamsey g sym r r S size with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine ⟨T,hcard,?_,decode 0 ^^ c ^^ c ^^ c,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := repr x (ht hx)
    have he := degree_encode_le p
    exact degree_lt_degree (by omega)
  · intro x hx y hy z hz hxy hxz hyz
    rw [pw hx hy hxy, pw hx hz hxz, pw hy hz hyz]
    obtain ⟨p,hp,rfl⟩ := repr x (ht hx)
    obtain ⟨q,hq,rfl⟩ := repr y (ht hy)
    obtain ⟨t,ht',rfl⟩ := repr z (ht hz)
    rw [← encode_add, ← encode_add]
    have hdeg : (p+q+t).natDegree < 2*r := by
      have := natDegree_add_le p q
      have := natDegree_add_le (p+q) t
      omega
    rw [quotient_cube_weight f _ hf (2*r) hdeg (by omega), Nat.mul_mod]
    simp

end
end Erdos564PowerBasis
