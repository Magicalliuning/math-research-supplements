import Gate

/-! A one-sided rank estimate rules out dense stretches of right
marks. The bound uses three distinct lists on the same finite set.
No bound on the time of return to a skipped column is assumed. -/
namespace Tri286.Advance
open Finset Tri286.Parity OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def rightBound (r : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ i, r i < i → i ≤ r i+(rights r i).card+K

def leftBound (r : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ i, i ≤ r i → r i ≤ i+(lefts r i).card+K

lemma stock (S T : Finset ℕ) (f : ℕ → ℕ) (K : ℕ)
    (inj : Set.InjOn f ↑(S ∪ T)) (apart : Disjoint S T)
    (low : ∀ i ∈ S, f i < S.card+K)
    (late : ∀ i ∈ T, f i < S.card+K) :
    T.card ≤ K := by
  have sub : (S ∪ T).image f ⊆ range (S.card+K) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((mem_union.mp hi).elim (low i) (late i))
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_union_of_disjoint apart,card_range] at h
  omega

lemma before {r : ℕ → ℕ} {x y : ℕ} (hx : r x < x) (h : x < y) :
    (rights r x).card < (rights r y).card := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono h.le),fun sub => ?_⟩
  have h₀ : x ∈ rights r y := mem_filter.mpr ⟨mem_range.mpr h,hx⟩
  exact Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp (sub h₀)).1)

variable {v : ℕ} {r : ℕ → ℕ} {K : ℕ}

lemma old_right (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : rightBound r K) (hk : 0 < K) (x : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, x ≤ i ∧ r i < i ∧ i-r i ≤ (rights r x).card) :
    S.card ≤ K := by
  apply stock (rights r x) S (fun i => i-r i)
  · have pos (i : ℕ) (hi : i ∈ rights r x ∪ S) : r i < i :=
      (mem_union.mp hi).elim (fun b => (mem_filter.mp b).2) (fun b => (hs i b).2.1)
    intro i hi j hj e
    have := pos i hi
    have := pos j hj
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e;omega))
  · exact disjoint_left.mpr (fun i hi h' => (mem_range.mp (mem_filter.mp hi).1).not_ge (hs i h').1)
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have := before b (mem_range.mp a)
    have := h i b
    omega
  intro i hi
  have := hs i hi
  have := h i this.2.1
  omega

def encode (u w : ℕ) := if w ≤ u then 2*(u-w) else 2*(w-u)-1

lemma encode_inj (u w u' w' : ℕ) (e : encode u w=encode u' w') :
    u+w'=u'+w := by unfold encode at e;split_ifs at e <;> omega

lemma pack_cost (S : Finset ℕ) (A B t : ℕ → ℕ) (m K : ℕ)
    (lost : m ≤ S.card+K) (atMost : S.card ≤ m)
    (ia : Set.InjOn A ↑S) (ib : Set.InjOn B ↑S) (it : Set.InjOn t ↑S)
    (idiff : ∀ i ∈ S, ∀ j ∈ S, A i+B j=A j+B i → i=j)
    (loc : ∀ i ∈ S, t i < m ∧ 8*(A i+B i) ≤ 17*t i+8*K ∧ B i ≤ t i+K) :
    m ≤ 68*K+1 := by
  let f (i : ℕ) := encode (A i) (B i)
  have fi : Set.InjOn f ↑S :=
    fun i hi j hj e => idiff i hi j hj (encode_inj _ _ _ _ e)
  have low (g : ℕ → ℕ) (gi : Set.InjOn g ↑S) :
      (∑ j ∈ range S.card, j) ≤ ∑ i ∈ S, g i := by
    have e := set_low_Q (S.image g) S.card (card_image_of_injOn gi)
    rwa [sum_image gi] at e
  have up : (∑ i ∈ S, t i) ≤ ∑ j ∈ range m, j := by
    rw [← sum_image (f:=fun i : ℕ => i) it]
    apply sum_le_sum_of_subset
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (loc i hi).1
  have b : (∑ i ∈ S, (4*f i+8*A i+24*B i)) ≤ ∑ i ∈ S, (34*t i+32*K) := by
    apply sum_le_sum
    intro i hi
    have := loc i hi
    dsimp [f,encode]
    split <;> omega
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at b
  have e : m*m ≤ S.card*S.card+2*K*m := by
    nlinarith [Nat.mul_le_mul_right (m+S.card) lost,Nat.mul_le_mul_left K atMost]
  by_cases hz : m=0
  · omega
  have bd : m*m ≤ (68*K+1)*m := by
    nlinarith only [e,low _ ia,low _ ib,low _ fi,up,b,twice_tri_Q m,twice_tri_Q S.card,
      Nat.mul_le_mul_right (32*K) atMost,atMost]
  exact Nat.le_of_mul_le_mul_right bd (by omega)

end Tri286.Advance
