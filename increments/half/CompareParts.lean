import OddSupport

/-! A family of high-degree neighborhoods which tests the natural
partition through the oddness of the corresponding weights. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n a b q K : ℕ} {c : Fin n → Fin a} {f : Fin a → Fin n}

def other (c : Fin n → Fin a) (i : Fin a) : Finset (Fin n) :=
  univ.filter (fun y => c y ≠ i)

@[simp] lemma other_mem (x : Fin n) (i : Fin a) : x ∈ other c i ↔ c x ≠ i := by
  simp [other]

def probe (c : Fin n → Fin a) (f : Fin a → Fin n) (x : Fin n) : Bool → Finset (Fin n)
  | false => insert x (other c (c x))
  | true => insert (f (c x)) (insert x (other c (c x)))

lemma hits_all (hf : Function.RightInverse f c) (x : Fin n) (j : Bool) :
    (probe c f x j).image c = univ := by
  ext i
  rw [iff_true_intro (mem_univ i),iff_true]
  apply mem_image.mpr
  by_cases e : i=c x
  · refine ⟨x,?_,e.symm⟩
    cases j <;> simp [probe]
  refine ⟨f i,?_,hf i⟩
  have hh : f i ∈ other c (c x) := (other_mem _ _).mpr (by rwa [hf i])
  cases j
  · exact mem_insert_of_mem hh
  exact mem_insert_of_mem (mem_insert_of_mem hh)

theorem accepted (hf : Function.RightInverse f c) (ha : Odd a) (x : Fin n) (j : Bool) :
    Odd (weight (Setoid.ker c) (probe c f x j)) := by
  rw [odd_support,hits_all hf,card_univ,Fintype.card_fin]
  exact ha

lemma clean (h : Wide c b) (hb : 2*K ≤ b) {p : Partition n} (he : internal (graph c) p < K)
    (i : Fin a) : ∃ x, c x=i ∧ ¬hit c p x := by
  have hm : misses c p = 0 := by
    by_contra hn
    have h0 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hn)
    have h1 := hit_bound h p
    omega
  by_contra! hn
  exact (filter_eq_empty_iff.mp (card_eq_zero.mp hm)) (mem_univ i) hn

lemma compare (h : Wide c b) (hf : Function.RightInverse f c) (hb : 2*K ≤ b)
    (g : Fin n → Fin q) (he : internal (graph c) (Setoid.ker g) < K)
    (ho : ∀ x j, Odd ((probe c f x j).image g).card) : Setoid.ker g = Setoid.ker c := by
  have disjoint (x : Fin n) : g x ∉ (other c (c x)).image g := by
    obtain ⟨u,hc,hu⟩ := clean h hb he (c x)
    have hn : g u ∉ (other c (c x)).image g := by
      rintro hh
      obtain ⟨y,hy,hyu⟩ := mem_image.mp hh
      apply hu
      exact ⟨y,show c u ≠ c y by rw [hc];exact ((other_mem _ _).mp hy).symm,hyu.symm⟩
    have ha := ho u false
    rw [probe,hc] at ha
    have hi := image_insert_odd u (other c (c x)) g ha
    exact fun hx => hn (hi.mpr ((image_insert_odd x (other c (c x)) g (ho x false)).mp hx))
  have co (x : Fin n) : g (f (c x))=g x := by
    have hmem := (image_insert_odd (f (c x)) (insert x (other c (c x))) g
      (ho x true)).mpr (ho x false)
    rw [image_insert,mem_insert] at hmem
    have hn := disjoint (f (c x))
    rw [hf (c x)] at hn
    exact hmem.resolve_right hn
  apply Setoid.ext
  intro x y
  change g x = g y ↔ c x = c y
  constructor
  · intro e
    by_contra hn
    exact disjoint x (mem_image.mpr ⟨y,(other_mem _ _).mpr (Ne.symm hn),e.symm⟩)
  intro e
  rw [← co x,← co y,e]

theorem rejected (h : Wide c b) (hf : Function.RightInverse f c) (hb : 2*K ≤ b)
    (p : Partition n) (hn : p ≠ Setoid.ker c) :
    K ≤ internal (graph c) p ∨ ∃ x j, 2 ∣ weight p (probe c f x j) := by
  by_cases he : K ≤ internal (graph c) p
  · exact Or.inl he
  right
  by_contra! h0
  apply hn
  rw [← ker_color p]
  refine compare h hf hb (color p) (by rw [ker_color];omega) ?_
  intro x j
  rw [← odd_support,ker_color,Nat.odd_iff]
  have := h0 x j
  omega

#print axioms accepted
#print axioms compare
#print axioms rejected
end OMA.S_half_connected_spanning_subgraphs.Tests
