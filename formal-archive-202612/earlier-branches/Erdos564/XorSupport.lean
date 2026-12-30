import Mathlib.Tactic

namespace XorSupport

/-- Choose a covering rectangle only at each diagonal entry. Rectangles
may overlap. Crossing preserves the direction, with no requirement on
the label that would be selected at an off-diagonal entry. -/
theorem diagonal {X I L : Type*} (label : I → X → L)
    (left right : I → L → Set X) (direction : I → X → X → Bool)
    (colour : I → L → Bool)
    (cover : ∀ i x, x ∈ left i (label i x) ∧ x ∈ right i (label i x))
    (mono : ∀ i l x y, x ∈ left i l → y ∈ right i l →
      direction i x y = colour i l)
    (x y : X) (same : (fun i => label i x) = (fun i => label i y)) :
    ∀ i, direction i x y = direction i x x := by
  intro i
  have ry : y ∈ right i (label i x) := by
    rw [show label i x = label i y from congrFun same i]
    exact (cover i y).2
  exact (mono i _ x y (cover i x).1 ry).trans
    (mono i _ x x (cover i x).1 (cover i x).2).symm

/-- Lexicographic substitution for a transitive relation. -/
theorem transitive_fibres {A B : Type*} (R : A → A → Prop)
    (S : A → B → B → Prop)
    (outer : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (inner : ∀ a ⦃x y z⦄, S a x y → S a y z → S a x z) :
    ∀ ⦃p q r : A × B⦄,
    (R p.1 q.1 ∨ (p.1 = q.1 ∧ S p.1 p.2 q.2)) →
    (R q.1 r.1 ∨ (q.1 = r.1 ∧ S q.1 q.2 r.2)) →
    (R p.1 r.1 ∨ (p.1 = r.1 ∧ S p.1 p.2 r.2)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
  simp only
  rintro (ab | ⟨rfl,xy⟩) (bc | ⟨rfl,yz⟩)
  · exact Or.inl (outer ab bc)
  · exact Or.inl ab
  · exact Or.inl bc
  · exact Or.inr ⟨rfl,inner a xy yz⟩

/-- A fibre intersection large enough for one fresh splitting coordinate.
Each row describes the homogeneous part of a parity query. -/
theorem fresh_direction {s q : ℕ} (test : (Fin s → ZMod 2) →+ (Fin q → ZMod 2))
    (room : q < s) : ∃ v, v ≠ 0 ∧ test v = 0 := by
  have lt : Fintype.card (Fin q → ZMod 2) < Fintype.card (Fin s → ZMod 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) room
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt test lt
  exact ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub,eq,sub_self]⟩

/-- Replacing one extreme block by t points gives a gain of t-1.
The two cases allow either colour to be supplied by the internal table. -/
theorem accumulated (a b : ℕ → ℕ) (t : ℕ)
    (gain : ∀ j, a j + t ≤ a (j+1) + 1 ∧ b j ≤ b (j+1) ∨
      b j + t ≤ b (j+1) + 1 ∧ a j ≤ a (j+1)) (n : ℕ) :
    a 0 + b 0 + n * t ≤ 2 * max (a n) (b n) + n := by
  suffices h : a 0 + b 0 + n * t ≤ a n + b n + n by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul]
    specialize gain n
    omega

/-- H, K are the outside and inside triple tables. The assumptions on
the lifted table are only needed for triples inside the chosen support. -/
def Mono {A : Type*} (h : A → A → A → Bool) (s : Set A) (c : Bool) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → h x y z = c

theorem replace_extreme {A B : Type*} [DecidableEq A] (H : A → A → A → Bool) (K : B → B → B → Bool)
    (g : B → B → Bool) (D : A → A → Bool)
    (F : A × B → A × B → A × B → Bool)
    (S : Set A) (U : Set B) (v : A) (w : B) (c b : Bool)
    (top : Mono H S c) (inside : Mono K U c)
    (same : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → g x y = b)
    (extreme : ∀ i ∈ S, i ≠ v → (b ^^ D v i) = c)
    (outside : ∀ x y z : A × B, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
      F x y z = H x.1 y.1 z.1)
    (single : ∀ x y z, F (v,x) (v,y) (v,z) = K x y z)
    (mixed : ∀ i x y z, i ≠ v → x ≠ y → F (v,x) (v,y) (i,z) = (g x y ^^ D v i))
    (cycle : ∀ x y z, F x y z = F y z x) :
    Mono F {p | p.1 ∈ S ∧ (if p.1 = v then p.2 ∈ U else p.2 = w)} c := by
  classical
  have two : ∀ i ∈ S, i ≠ v → ∀ x ∈ U, ∀ y ∈ U, ∀ z, x ≠ y →
      F (v,x) (v,y) (i,z) = c := by
    intro i hi ne x hx y hy z hxy
    rw [mixed i x y z ne hxy, same x hx y hy hxy, extreme i hi ne]
  rintro ⟨i,x⟩ ⟨hi,hx⟩ ⟨j,y⟩ ⟨hj,hy⟩ ⟨l,z⟩ ⟨hl,hz⟩ xy xz yz
  simp only at hx hy hz
  split at hx <;> split at hy <;> split at hz <;> subst_vars
  · exact (single x y z).trans (inside x hx y hy z hz
      (fun e => xy (by rw [e])) (fun e => xz (by rw [e])) (fun e => yz (by rw [e])))
  · exact two _ hl (by assumption) x hx y hy _ (fun e => xy (by rw [e]))
  · rw [cycle,cycle]
    exact two _ hj (by assumption) z hz x hx _ (fun e => xz (by rw [e]))
  · apply (outside _ _ _ ?_ ?_ ?_).trans
    · exact top _ hi _ hj _ hl (by grind) (by grind) (by grind)
    all_goals simp only; grind
  · rw [cycle]
    exact two _ hi (by assumption) y hy z hz _ (fun e => yz (by rw [e]))
  all_goals
    apply (outside _ _ _ ?_ ?_ ?_).trans
    · exact top _ hi _ hj _ hl (by grind) (by grind) (by grind)
    all_goals simp only; grind

def OrderedOn {V : Type*} (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z

def UniformCut {V : Type*} (R : V → V → Prop) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, R x y ∧ ¬ R y x

theorem join_cut {V : Type*} [DecidableEq V] {R : V → V → Prop}
    {A B : Finset V} (a : OrderedOn R A) (b : OrderedOn R B)
    (ab : UniformCut R A B) : OrderedOn R (A ∪ B) := by
  intro x hx y hy z hz xy yz
  rcases Finset.mem_union.mp hx with ax | bx <;>
    rcases Finset.mem_union.mp hy with ay | by' <;>
    rcases Finset.mem_union.mp hz with az | bz
  · exact a x ax y ay z az xy yz
  · exact (ab x ax z bz).1
  · exact ((ab z az y by').2 yz).elim
  · exact (ab x ax z bz).1
  · exact ((ab y ay x bx).2 xy).elim
  · exact ((ab y ay x bx).2 xy).elim
  · exact ((ab z az y by').2 yz).elim
  · exact b x bx y by' z bz xy yz

/-- A simultaneous ordered subset in all tournaments. The hypothesis
encodes a common split: the chosen direction may depend on i. -/
theorem simultaneous {V I : Type*} [DecidableEq V] (R : I → V → V → Prop)
    (X : Finset V) (K : ℕ)
    (split : ∀ S ⊆ X, ∀ m : ℕ, 0 < m → K * m ≤ S.card →
      ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ m ≤ A.card ∧
        m ≤ B.card ∧ ∀ i, UniformCut (R i) A B ∨ UniformCut (R i) B A)
    (d : ℕ) (room : K^d ≤ X.card) :
    ∃ Y ⊆ X, Y.card = 2^d ∧ ∀ i, OrderedOn (R i) Y := by
  induction d generalizing X with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by simpa using room)
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
    simp [OrderedOn]
  | succ d ih =>
    rw [pow_succ'] at room
    by_cases zero : K = 0
    · obtain ⟨A, B, aEmpty, _, _, large, _⟩ := split ∅ (Finset.empty_subset _) 1
        (by decide) (by simp [zero])
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card from large)
      exact (Finset.notMem_empty x (aEmpty hx)).elim
    obtain ⟨A,B,ax,bx,sep,na,nb,cut⟩ := split X (Finset.Subset.refl _) (K^d)
      (by positivity) room
    obtain ⟨P,pa,np,op⟩ := ih A (fun S sub => split S (sub.trans ax)) na
    obtain ⟨Q,qb,nq,oq⟩ := ih B (fun S sub => split S (sub.trans bx)) nb
    refine ⟨P ∪ Q, Finset.union_subset (pa.trans ax) (qb.trans bx), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (sep.mono pa qb), np, nq, pow_succ]
      omega
    · intro i
      rcases cut i with f | f
      · exact join_cut (op i) (oq i) (fun x hx y hy => f x (pa hx) y (qb hy))
      · rw [Finset.union_comm]
        exact join_cut (oq i) (op i) (fun x hx y hy => f x (qb hx) y (pa hy))

#print axioms join_cut
#print axioms simultaneous
#print axioms replace_extreme
#print axioms diagonal
#print axioms transitive_fibres
#print axioms fresh_direction
#print axioms accumulated
end XorSupport
