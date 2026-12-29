import Blowup
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Gap-free formulation. A k-uniform word on V is a bijection
V × Fin k ≃ Fin (|V| * k) increasing within each letter. The inverse
map, followed by first projection, reads the word in position order. -/

namespace Words6

variable {L R V : Type} {k B : ℕ}

def Adj (E : L → R → Prop) : L ⊕ R → L ⊕ R → Prop
  | .inl x, .inr y => E x y
  | .inr y, .inl x => E x y
  | _, _ => False

def Together (G : V → V → Prop) (k B : ℕ) (Z : V → Col) :=
  (∀ a, Runs k B (Z a)) ∧ ∀ a b, a ≠ b →
    Apart k (Z a) (Z b) ∧ (G a b ↔ Alternates k (Z a) (Z b))

theorem together_iff (E : L → R → Prop) (k : ℕ) :
    Rep E k ↔ ∃ B Z, Together (Adj E) k B Z := by
  constructor
  · rintro ⟨B,X,Y,A,D,F⟩
    refine ⟨B,Sum.elim X Y,?_,?_⟩
    · rintro (i|r)
      · exact A.1 i
      exact D.1 r
    rintro (i|r) (j|s) n
    · obtain ⟨a,g⟩ := A.2 i j (fun eq => n (congrArg Sum.inl eq))
      exact ⟨a,iff_of_false id g⟩
    · exact F i s
    · obtain ⟨a,g⟩ := F j r
      exact ⟨fun u v => (a v u).symm,g.trans or_comm⟩
    · obtain ⟨a,g⟩ := D.2 r s (fun eq => n (congrArg Sum.inr eq))
      exact ⟨a,iff_of_false id g⟩
  · rintro ⟨B,Z,A,F⟩
    refine ⟨B,fun i => Z (.inl i),fun r => Z (.inr r),
      ⟨fun i => A _,?_⟩,⟨fun r => A _,?_⟩,?_⟩
    · intro i j n
      obtain ⟨a,g⟩ := F (.inl i) (.inl j) (fun eq => n (Sum.inl.inj eq))
      exact ⟨a,g.mpr⟩
    · intro r s n
      obtain ⟨a,g⟩ := F (.inr r) (.inr s) (fun eq => n (Sum.inr.inj eq))
      exact ⟨a,g.mpr⟩
    exact fun i r => F (.inl i) (.inr r) (by simp)

abbrev Places (V : Type) [Fintype V] (k : ℕ) := V × Fin k ≃ Fin (Fintype.card V * k)

variable [Fintype V]

def Before (p : Places V k) (a b : V) :=
  ∀ i : Fin k, p (a,i) < p (b,i) ∧
    ∀ j : Fin k, j.val = i.val+1 → p (b,i) < p (a,j)

def Packed (G : V → V → Prop) (k : ℕ) :=
  ∃ p : Places V k, (∀ a, StrictMono fun i => p (a,i)) ∧
    ∀ a b, a ≠ b → (G a b ↔ Before p a b ∨ Before p b a)

theorem starts_iff {Z : V → Col} {p : Places V k}
    (cmp : ∀ (a b : V) (i j : Fin k), p (a,i) < p (b,j) ↔ Z a i.val < Z b j.val)
    (a b : V) : Starts k (Z a) (Z b) ↔ Before p a b := by
  constructor
  · intro h i
    refine ⟨(cmp _ _ _ _).mpr (h i).1,fun j e => (cmp _ _ _ _).mpr ?_⟩
    rw [e]
    exact (h i).2 (e ▸ j.isLt)
  · intro h i
    exact ⟨(cmp _ _ _ _).mp (h i).1,fun hi =>
      (cmp b a i ⟨i.val+1,hi⟩).mp ((h i).2 ⟨_,hi⟩ rfl)⟩

theorem Together.pack {G : V → V → Prop} {Z : V → Col} (h : Together G k B Z) :
    Packed G k := by
  let q : V × Fin k → ℕ := fun z => Z z.1 z.2.val
  have inj : Function.Injective q := by
    rintro ⟨x,i⟩ ⟨y,j⟩ hq
    change Z x i.val = Z y j.val at hq
    by_cases ne : x = y
    · subst y
      have hi : StrictMono (fun t : Fin k => Z x t.val) :=
        fun u v huv => (h.1 x).strict huv v.isLt
      exact congrArg (fun t => (x,t)) (hi.injective hq)
    exact ((h.2 x y ne).1 i j hq).elim
  let s := Finset.univ.image q
  have card : s.card = Fintype.card V * k := by
    unfold s
    rw [Finset.card_image_of_injective _ inj]
    simp
  let pos : V × Fin k → s := fun z => ⟨q z,Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩
  let e := (s.orderIsoOfFin card).symm
  let g := fun z => e (pos z)
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨fun u v he => inj (congrArg Subtype.val (e.injective he)),by simp⟩
  let p := Equiv.ofBijective g bij
  have cmp : ∀ (a b : V) (i j : Fin k), p (a,i) < p (b,j) ↔ Z a i.val < Z b j.val :=
    fun a b i j => e.lt_iff_lt (x := pos (a,i)) (y := pos (b,j))
  refine ⟨p,fun a i j hij => (cmp _ _ _ _).mpr ((h.1 a).strict hij j.isLt),fun a b ne => ?_⟩
  exact (h.2 a b ne).2.trans (or_congr (starts_iff cmp a b) (starts_iff cmp b a))

theorem Packed.unpack {G : V → V → Prop} (h : Packed G k) :
    ∃ B Z, Together G k B Z := by
  obtain ⟨p,mono,g⟩ := h
  let Z : V → Col := fun a i => if hi : i < k then (p (a,⟨i,hi⟩)).val else 0
  have eq (a : V) (i : Fin k) : Z a i.val = (p (a,i)).val := by simp [Z,i.isLt]
  have cmp : ∀ (a b : V) (i j : Fin k), p (a,i) < p (b,j) ↔ Z a i.val < Z b j.val := by
    intro a b i j
    rw [eq,eq]
    rfl
  refine ⟨Fintype.card V * k,Z,?_,?_⟩
  · intro a i
    refine ⟨by rw [eq]; exact (p (a,i)).isLt, fun hi => ?_⟩
    exact (cmp a a i ⟨_,hi⟩).mp (mono a (show i < (⟨_,hi⟩ : Fin k) from Nat.lt_succ_self _))
  · intro a b n
    refine ⟨?_,(g a b n).trans (or_congr (starts_iff cmp a b).symm (starts_iff cmp b a).symm)⟩
    intro i j he
    rw [eq,eq] at he
    exact n (congrArg Prod.fst (p.injective (Fin.ext he)))

theorem gap_free [Fintype L] [Fintype R] (E : L → R → Prop) (k : ℕ) :
    Rep E k ↔ Packed (Adj E) k := by
  rw [together_iff]
  exact ⟨fun ⟨_,_,h⟩ => h.pack,Packed.unpack⟩

#print axioms gap_free
end Words6
