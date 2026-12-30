import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2

/- The Hall duality argument of the original composite reduction, with
   forbidden edges and signed integer costs. No matching of the restricted
   graph is assumed. -/
noncomputable section
namespace DelacorteFilter
open Finset
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2
variable {P R : Type} [Fintype P] [Fintype R]

structure Test (P R : Type) where
  gain : P → R → ℤ
  target : ℤ

def Test.accepts (g : Test P R) (q : P ≃ R) : Prop :=
  g.target ≤ ∑ i, g.gain i (q i)

def Test.refutes (g : Test P R) (allowed : P → R → Prop) : Prop :=
  ∃ (u : P → ℤ) (v : R → ℤ), (∀ i s, allowed i s → g.gain i s ≤ u i + v s) ∧
    (∑ i, u i) + (∑ s, v s) < g.target

theorem Test.restricted (g : Test P R) (allowed : P → R → Prop) (e : P ≃ R) :
    g.refutes allowed ↔ ∀ q : P ≃ R, (∀ i, allowed i (q i)) → ¬g.accepts q := by
  constructor
  · rintro ⟨u,v,c,h⟩ q ok accept
    have le := sum_le_sum (s:=univ) (fun i _ => c i (q i) (ok i))
    rw [sum_add_distrib,Equiv.sum_comp q v] at le
    exact h.not_ge (le_trans accept le)
  intro none
  let B := ∑ i, ∑ s, |g.gain i s|
  let K := B + |g.target| + 1
  have nn : 0 ≤ K := by unfold K B;positivity
  let tax (i : P) (s : R) := if allowed i s then (0:ℤ) else K
  let w (i : P) (s : R) := g.gain i s - tax i s
  obtain ⟨u,v,q,cost,hit⟩ := prices e w
  refine ⟨u,v,fun i s a => ?_,?_⟩
  · simpa only [w,tax,if_pos a,sub_zero] using cost i s
  rw [hit]
  by_cases ok : ∀ i, allowed i (q i)
  · have eq (i : P) : w i (q i) = g.gain i (q i) := by simp [w,tax,ok i]
    simp only [eq]
    exact lt_of_not_ge (none q ok)
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  have base : (∑ j, g.gain j (q j)) ≤ B := by
    exact sum_le_sum fun j _ => (le_abs_self _).trans
      (single_le_sum (f:=fun s => |g.gain j s|) (fun _ _ => abs_nonneg _) (mem_univ (q j)))
  have charge : K ≤ ∑ j, tax j (q j) := by
    have val : ∀ j ∈ (univ : Finset P), 0 ≤ tax j (q j) := by
      intro j _
      unfold tax
      split <;> omega
    have s := single_le_sum val (mem_univ i)
    rwa [show tax i (q i) = K by simp [tax,hi]] at s
  unfold w
  rw [sum_sub_distrib]
  have := neg_le_abs g.target
  unfold K at charge
  omega

def Test.add (g h : Test P R) : Test P R :=
  ⟨fun i s => g.gain i s + h.gain i s,g.target + h.target⟩

omit [Fintype R] in
theorem Test.both {g h : Test P R} {q : P ≃ R} (a : g.accepts q) (b : h.accepts q) :
    (g.add h).accepts q := by
  simp only [accepts,add,sum_add_distrib]
  exact add_le_add a b

/-- In a forced-edge check, a single row is restricted to one seat. -/
def uses (A : Finset (P × R)) (x : P × R) (i : P) (s : R) : Prop :=
  (i,s) ∈ A ∧ (i = x.1 → s = x.2)

def fits (A : Finset (P × R)) (q : P ≃ R) : Prop :=
  ∀ i, (i,q i) ∈ A

def supports (g : Test P R) (A : Finset (P × R)) (x : P × R) : Prop :=
  ∃ q : P ≃ R, fits A q ∧ q x.1 = x.2 ∧ g.accepts q

theorem no_support (e : P ≃ R) (g : Test P R) (A : Finset (P × R)) (x : P × R) :
    ¬supports g A x ↔ g.refutes (uses A x) := by
  rw [Test.restricted _ _ e]
  constructor
  · exact fun w q good a => w ⟨q,fun i => (good i).1,(good x.1).2 rfl,a⟩
  rintro h ⟨q,fit,eq,a⟩
  exact h q (fun i => ⟨fit i,fun he => he.symm ▸ eq⟩) a

end DelacorteFilter
#print axioms DelacorteFilter.Test.restricted
#print axioms DelacorteFilter.no_support
#print axioms DelacorteFilter.Test.both
