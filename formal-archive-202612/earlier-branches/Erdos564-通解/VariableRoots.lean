import Mathlib.Tactic

/-! A finite alternative. Either a nonempty family survives all the
required root sizes, or bounded sets attached to the permitted roots
certify the deletion of every member. -/
namespace VariableRoots
open Finset
variable {V : Type*}

def Extends (F : Finset (Finset V)) (allowed : ℕ → Prop) (w : ℕ) : Prop :=
  ∀ S ∈ F, ∀ P ⊆ S, allowed P.card → ∀ B : Finset V,
    B.card ≤ w → Disjoint P B → ∃ T ∈ F, P ⊆ T ∧ Disjoint T B

def Covers (F : Finset (Finset V)) (allowed : ℕ → Prop) (w : ℕ)
    (block : Finset V → Finset V) : Prop :=
  (∀ P, (block P).card ≤ w ∧ Disjoint P (block P)) ∧
  ∀ S ∈ F, ∃ P ⊆ S, allowed P.card ∧ ¬ Disjoint S (block P)

theorem alternative (F : Finset (Finset V)) (allowed : ℕ → Prop) (w : ℕ) :
    (∃ G ⊆ F, G.Nonempty ∧ Extends G allowed w) ∨
    ∃ block, Covers F allowed w block := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases empty : F = ∅
    · subst F
      exact Or.inr ⟨fun _ => ∅,by simp [Covers]⟩
    by_cases good : Extends F allowed w
    · exact Or.inl ⟨F,Subset.refl _,nonempty_iff_ne_empty.mpr empty,good⟩
    unfold Extends at good
    push Not at good
    obtain ⟨S,hS,P,hP,ok,B,sz,sep,blocks⟩ := good
    let U := F.filter (fun T => ¬ P ⊆ T)
    have strict : U ⊂ F := by
      refine ⟨filter_subset _ _,?_⟩
      intro h
      exact (mem_filter.mp (h hS)).2 hP
    rcases ih U strict with ⟨G,sub,ne,ext⟩ | ⟨f,hf,hit⟩
    · exact Or.inl ⟨G,sub.trans strict.1,ne,ext⟩
    right
    refine ⟨Function.update f P B,?_,?_⟩
    · intro Q
      by_cases eq : Q = P
      · subst Q
        rw [Function.update_self]
        exact ⟨sz,sep⟩
      · rw [Function.update_of_ne eq]
        exact hf Q
    · intro T ht
      by_cases pt : P ⊆ T
      · refine ⟨P,pt,ok,?_⟩
        rw [Function.update_self]
        exact blocks T ht pt
      · obtain ⟨Q,sub,allow,bad⟩ := hit T (mem_filter.mpr ⟨ht,pt⟩)
        have ne : Q ≠ P := by
          intro e
          exact pt (e ▸ sub)
        refine ⟨Q,sub,allow,?_⟩
        rw [Function.update_of_ne ne]
        exact bad

/-- At most w times the binomial number of roots, at each size.
The output is a conflict contained in the original member. -/
theorem conflict [DecidableEq V] {F : Finset (Finset V)}
    {allowed : ℕ → Prop} {w : ℕ} {block : Finset V → Finset V}
    (cov : Covers F allowed w block) (S : Finset V) (h : S ∈ F) :
    ∃ P, ∃ x ∈ block P, allowed P.card ∧ insert x P ⊆ S ∧
      (insert x P).card = P.card+1 := by
  obtain ⟨P,sub,ok,bad⟩ := cov.2 S h
  obtain ⟨x,xs,xb⟩ := not_disjoint_iff.mp bad
  exact ⟨P,x,xb,ok,insert_subset xs sub,card_insert_of_notMem
    (fun xp => disjoint_left.mp (cov.1 P).2 xp xb)⟩

theorem step_size (k i a : ℕ) (p : Finset V) (h : p.card = i)
    (S : Finset V) (sub : p ⊆ S) (size : S.card = a) (room : k + i ≤ a) :
    ∃ A ⊆ S, Disjoint p A ∧ A.card = k := by
  classical
  have enough : k ≤ (S \ p).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨A,s,card⟩ := exists_subset_card_eq enough
  refine ⟨A,s.trans sdiff_subset,?_,card⟩
  exact disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (s hb)).2 ha)

theorem ratio (i : ℕ) (hi : 3 ≤ i) :
    (4/3 : ℚ)^3 / ((i+1:ℚ)*(i+2)*(i+3)) ≤ 1/40 := by
  have h : (3:ℚ) ≤ i := by exact_mod_cast hi
  have a : (4:ℚ)*5 ≤ (i+1:ℚ)*(i+2) := by nlinarith
  have b := mul_le_mul a (show (6:ℚ) ≤ i+3 by linarith) (by norm_num) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

#print axioms alternative
#print axioms conflict
#print axioms step_size
#print axioms ratio
end VariableRoots
