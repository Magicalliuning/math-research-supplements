import Virtual

/-!
Maximal postfixed sets of auxiliary labels. The output at the maximum
must be fixed, unless it exceeds a specific cardinality bound.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou (2005).
-/
open Finset
namespace PrescribedSums

structure Problem where
  D : ℕ
  k : ℕ
  A : Bag
  count : A.card = k
  large : ∀ v ∈ A, D+k < v
  space : k < D
  room : 2*A.sum < (D+k)*(D+k+1)

namespace Problem
variable (p : Problem) (V W : Indices)

noncomputable def data : Demands := (represent p.D (p.A + labels p.D V)).choose

lemma realize : demands p.D (p.data V) = p.A + labels p.D V :=
  (represent p.D _).choose_spec

lemma size : (p.data V).a + (p.data V).b = p.k + V.card := by
  rw [← demanded_count p.D (p.data V),p.realize,Multiset.card_add,labels_card,p.count]

def valid (V : Indices) (k : ℕ) := ∀ i ∈ V, k ≤ i

lemma lower_input (h : valid V p.k) :
    ∀ w ∈ demands p.D (p.data V), p.D+p.k < w := by
  rw [p.realize]
  intro w hw
  rcases Multiset.mem_add.mp hw with ha|hb
  · exact p.large w ha
  · obtain ⟨i,hi,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := h i hi
    omega

noncomputable def resp : Matching (p.data V) := solve _
noncomputable def output : Indices := (p.resp V).S.filter (p.k ≤ ·)

lemma valid_output : valid (p.output V) p.k := fun _ hi => (mem_filter.mp hi).2

lemma response_card : (p.output V).card = after (p.resp V).S p.k := rfl

lemma compare (vw : Beyond V W) (hw : valid W p.k) : Beyond (p.output V) (p.output W) := by
  have dom : Dominates (p.data W) (p.data V) := by
    apply compare_raw (p.lower_input W hw)
    intro x
    rw [p.realize,p.realize,ge_add,ge_add,labels_tail,labels_tail]
    exact Nat.add_le_add_left (vw _) _
  intro l
  have e (Z : Indices) : after (p.output Z) l = after (p.resp Z).S (max p.k l) := by
    simp only [after,output,filter_filter,max_le_iff]
  rw [e,e]
  exact (comparison (p.resp V) (p.resp W) dom _).1

lemma bounded (cap : p.k + V.card < p.D) (small : V ⊆ range (p.A.sum+1)) :
    p.output V ⊆ range (p.A.sum+1) := by
  intro i hi
  have m := (mem_filter.mp hi).1
  rw [(p.resp V).up] at m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have e := slot_le (p.resp V).T j.val
  rw [(p.resp V).tc] at e
  have sz := p.size V
  have high : 2*p.D+1+(p.data V).u j ∈ demands p.D (p.data V) :=
    Multiset.mem_add.mpr (Or.inl (list_mem.mpr ⟨j,rfl⟩))
  rw [p.realize] at high
  rw [mem_range]
  rcases Multiset.mem_add.mp high with ha|hb
  · obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem ha
    have f := congrArg Multiset.sum hR
    rw [Multiset.sum_cons] at f
    omega
  · obtain ⟨k,hk,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := mem_range.mp (small hk)
    omega

structure Good : Prop where
  high : valid V p.k
  bounded : V ⊆ range (p.A.sum+1)
  space : p.k + V.card < p.D
  grows : Beyond V (p.output V)

lemma maximal :
    ∃ V, p.Good V ∧ (p.output V = V ∨
      (p.k + V.card + 1 = p.D ∧ V.card < (p.output V).card)) := by
  classical
  let S := (range (p.A.sum+1)).powerset.filter fun Z => p.Good Z
  have empty : p.Good ∅ := by
    refine ⟨fun _ hi => by simp at hi,empty_subset _,by simpa using p.space,?_⟩
    intro k
    simp [after]
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr empty.bounded,empty⟩⟩
  obtain ⟨V,hv,best⟩ := exists_max_image S (fun Z => total Z + Z.card) ne
  have good := (mem_filter.mp hv).2
  have cap := good.space
  have grow := good.grows
  have bound := p.bounded V cap good.bounded
  have fixed (Z : Indices) (sub : Z ⊆ p.output V) (space : p.k + Z.card < p.D)
      (le : Beyond V Z) : Z = V := by
    have high : valid Z p.k := fun i hi => p.valid_output V i (sub hi)
    have post : Beyond Z (p.output Z) := by
      refine Beyond.trans ?_ (p.compare V Z le high)
      exact fun k => card_le_card (filter_subset_filter _ sub)
    have hZ : p.Good Z := ⟨high,sub.trans bound,space,post⟩
    have m := best Z (mem_filter.mpr ⟨mem_powerset.mpr hZ.bounded,hZ⟩)
    exact (by_contra fun neq => (not_lt_of_ge m) (strict_total le (Ne.symm neq)))
  refine ⟨V,good,?_⟩
  by_cases eq : p.k + (p.output V).card < p.D
  · exact .inl (fixed _ (Subset.refl _) eq grow)
  obtain ⟨Z,sz,card,dom⟩ := truncate_dominating (cap:=p.D-p.k-1) grow (by omega) (by omega)
  have := fixed Z sz (by omega) dom
  subst Z
  exact .inr ⟨by omega,by omega⟩
end Problem
end PrescribedSums
