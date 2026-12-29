import ClassificationByOrder
import Mathlib.Combinatorics.Graph.Basic
/-!
Application to line-graph blocks. The specific target shape follows
Deldor14's OMA reduction R3, hypothesis H3
https://github.com/lefttosolve2/open-math-agents/pull/278785
This file proves a sufficient geometric condition for a selected block.
-/

namespace Halin.Whole
variable {V X : Type} {H : SimpleGraph V} {A : X → X → Prop}
  {s : Finset X} {q : Nat} {f g : X → V}

def Ends (f g : X → V) (a : X) (x y : V) :=
  (f a = x ∧ g a = y) ∨ (f a = y ∧ g a = x)

theorem shared {a : X} {x y u v : V} (h : Ends f g a x y) (k : Ends f g a u v) :
    u = x ∨ u = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

/-- The selected elements have distinct undirected host edges.
Only the forward implication for adjacency is required. -/
def Hosted (H : SimpleGraph V) (A : X → X → Prop) (s : Finset X) :=
  ∃ f g : X → V,
    (∀ i ∈ s, H.Adj (f i) (g i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, ∀ x y, Ends f g i x y → Ends f g j x y → i = j) ∧
    (∀ i ∈ s, ∀ j ∈ s, A i j → i ≠ j ∧
      ∃ x y z, Ends f g i x y ∧ Ends f g j x z)

def LineGood (A : X → X → Prop) (s : Finset X) (q : Nat) :=
  ∃ c : X → Fin q,
    (∀ a ∈ s, ∀ b ∈ s, A a b → c a ≠ c b) ∧
    (∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, ∀ e ∈ s, A a b → A b d → A d e →
      a ≠ d → b ≠ e → c a = c d → c b ≠ c e)

theorem hosted_line (positive : 0 < q) (h : Hosted H A s) (colour : Colourable H.Adj q) :
    LineGood A s q := by
  classical
  obtain ⟨f,g,adj,inj,inc⟩ := h
  obtain ⟨E,t,w⟩ := colour
  have col : ∀ i, ∃ k : Fin q, i ∈ s → E (f i) k (g i) := by
    intro i
    by_cases hi : i ∈ s
    · have v := adj i hi
      rw [← t.support] at v
      obtain ⟨k,v⟩ := v
      exact ⟨k,fun _ => v⟩
    · exact ⟨⟨0,positive⟩,fun e => (hi e).elim⟩
  choose c hc using col
  have arc {i x y} (hi : i ∈ s) (l : Ends f g i x y) : E x (c i) y := by
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc _ hi
    · exact t.rev (hc _ hi)
  have same {i j x y z} (hi : i ∈ s) (hj : j ∈ s)
      (l : Ends f g i x y) (r : Ends f g j x z) (eq : c i = c j) : i = j := by
    have il := arc hi l
    rw [eq] at il
    obtain rfl := w.1 il (arc hj r)
    exact inj i hi j hj _ _ l r
  have proper (i) (hi : i ∈ s) (j) (hj : j ∈ s) (v : A i j) : c i ≠ c j := by
    obtain ⟨n,_,_,_,a,b⟩ := inc i hi j hj v
    exact fun eq => n (same hi hj a b eq)
  refine ⟨c,proper,?_⟩
  intro a ha b hb d hd e he ab bd de ad be eq1 eq2
  obtain ⟨_,x,y,z,u,v⟩ := inc b hb d hd bd
  obtain ⟨_,p,k,l,i,j⟩ := inc a ha b hb ab
  obtain ⟨_,p',k',l',i',j'⟩ := inc d hd e he de
  rcases shared u j with rfl|rfl
  · exact ad (same ha hd i v eq1)
  rcases shared v i' with rfl|rfl
  · exact be (same hb he u j' eq2)
  exact w.2 (proper b hb d hd bd) (arc hb u) (arc hd v)
    ⟨_,eq1 ▸ arc ha i⟩ ⟨_,eq2.symm ▸ arc he j'⟩

theorem halin_five_line [Fintype V] (h : CubicHalin H) (n : Fintype.card V ≠ 6)
    (u : Hosted H A s) : LineGood A s 5 :=
  hosted_line (by decide) u ((cubic_halin_five h).mpr n).1

theorem halin_six_line [Fintype V] (h : CubicHalin H) (u : Hosted H A s) :
    LineGood A s 6 := by
  have c := cubic_halin_index h
  split at c
  · exact hosted_line (by decide) u c.1
  · exact hosted_line (by decide) u (more c.1 (by decide))

/-- The H3 conclusion for any selected set whose incidences embed in
the line graph of a cubic Halin graph, without a block hypothesis. -/
theorem h3_hosted [Fintype V] (h : CubicHalin H) {n m : Nat}
    (G : _root_.Graph (Fin n) (Fin m)) (t : Finset G.edgeSet)
    (u : Hosted H (fun x y : G.edgeSet =>
        x ≠ y ∧ ∃ v, G.Inc x.val v ∧ G.Inc y.val v) t) :
    let B := fun x y : G.edgeSet => x ≠ y ∧ ∃ v, G.Inc x.val v ∧ G.Inc y.val v
    ∃ c : G.edgeSet → Fin 6,
      (∀ a ∈ t, ∀ b ∈ t, B a b → c a ≠ c b) ∧
      (∀ a ∈ t, ∀ b ∈ t, ∀ d ∈ t, ∀ e ∈ t, B a b → B b d → B d e →
        a ≠ d → b ≠ e → c a = c d → c b ≠ c e) :=
  halin_six_line h u

end Halin.Whole
#print axioms Halin.Whole.h3_hosted
#print axioms Halin.Whole.halin_five_line
