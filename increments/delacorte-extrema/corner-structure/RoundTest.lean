import RestrictedCover

/- A congruence version of the constant-value condition for assignment
   sums. A certificate can round the cutoff before combining several
   inequalities. The input matrix has arbitrary signed integer entries. -/
noncomputable section
namespace DelacorteFilter.Residue
open Finset
open scoped Classical
variable {P R : Type} [Fintype P] [Fintype R]

def value (a : P → R → ℤ) (q : P ≃ R) := ∑ i, a i (q i)
def constant (d : ℤ) (a : P → R → ℤ) :=
  ∀ p q : P ≃ R, d ∣ value a p - value a q
def rectangles (d : ℤ) (a : P → R → ℤ) :=
  ∀ i j s t, d ∣ a i s + a j t - a i t - a j s
def potentials (d : ℤ) (a : P → R → ℤ) :=
  ∃ (u : P → ℤ) (v : R → ℤ), ∀ i s, d ∣ a i s - (u i + v s)

omit [Fintype R] in
theorem swap_delta (a : P → R → ℤ) (q : P ≃ R) (i j : P) :
    value a q - value a ((Equiv.swap i j).trans q) =
      a i (q i) + a j (q j) - a i (q j) - a j (q i) := by
  have step (k : P) :
      a k (q k) - a k (q (Equiv.swap i j k)) =
      (if k = i then a i (q i) - a i (q j) else 0) +
      (if k = j then a j (q j) - a j (q i) else 0) := by
    by_cases t : i = j
    · subst j; simp
    by_cases h : k = i
    · subst k; simp [t]
    by_cases e : k = j
    · subst k; simp [h]
    simp [Equiv.swap_apply_of_ne_of_ne h e,h,e]
  unfold value
  rw [← sum_sub_distrib]
  simp only [Equiv.trans_apply,step,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

omit [Fintype P] [Fintype R] in
theorem two (e : P ≃ R) {i j : P} {s t : R} (ne : i ≠ j) (diff : s ≠ t) :
    ∃ q : P ≃ R, q i = s ∧ q j = t := by
  let f := e.trans (Equiv.swap (e i) s)
  have hit : f i = s := Equiv.swap_apply_left _ _
  have miss : s ≠ f j := hit ▸ f.injective.ne ne
  refine ⟨f.trans (Equiv.swap (f j) t),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,hit,Equiv.swap_apply_of_ne_of_ne miss diff]

omit [Fintype R] in
theorem necessary {d : ℤ} {a : P → R → ℤ} (e : P ≃ R) (h : constant d a) :
    rectangles d a := by
  intro i j s t
  by_cases x : i = j
  · subst j; rw [show a i s + a i t - a i t - a i s = 0 by ring]; exact dvd_zero _
  by_cases y : s = t
  · subst t; rw [show a i s + a j s - a i s - a j s = 0 by ring]; exact dvd_zero _
  obtain ⟨q,rfl,rfl⟩ := two e x y
  rw [← swap_delta]
  exact h _ _

omit [Fintype P] [Fintype R] in
theorem anchored {d : ℤ} {a : P → R → ℤ} (i : P) (s : R) (h : rectangles d a) :
    potentials d a := by
  refine ⟨fun j => a j s, fun t => a i t - a i s, fun j t => ?_⟩
  convert h j i t s using 1
  ring

theorem sufficient {d : ℤ} {a : P → R → ℤ} (h : potentials d a) : constant d a := by
  obtain ⟨u,v,ok⟩ := h
  have aux (q : P ≃ R) :
      d ∣ value a q - ((∑ i, u i) + ∑ t, v t) := by
    rw [← Equiv.sum_comp q v,← sum_add_distrib,value,← sum_sub_distrib]
    exact dvd_sum fun i _ => ok _ _
  intro p q
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (aux p) (aux q)

theorem characterization (e : P ≃ R) (i : P) (a : P → R → ℤ) (d : ℤ) :
    (constant d a ↔ rectangles d a) ∧ (rectangles d a ↔ potentials d a) :=
  ⟨⟨necessary e, fun h => sufficient (anchored i (e i) h)⟩,
   ⟨anchored i (e i),fun h => necessary e (sufficient h)⟩⟩

omit [Fintype R] in
theorem round_iff (g : Test P R) (e q : P ≃ R) {d : ℤ} (pos : 0 < d)
    (h : constant d g.gain) :
    g.accepts q ↔ g.target + (value g.gain e - g.target) % d ≤ value g.gain q := by
  have rel : value g.gain e ≡ value g.gain q [ZMOD d] := Int.modEq_iff_dvd.mpr (h q e)
  have same : (value g.gain e - g.target) % d = (value g.gain q - g.target) % d :=
    rel.sub_right _
  rw [same]
  change g.target ≤ value g.gain q ↔ _
  constructor
  · intro ok
    have y := mul_nonneg pos.le (Int.ediv_nonneg (sub_nonneg.mpr ok) pos.le)
    have z := Int.emod_add_mul_ediv (value g.gain q - g.target) d
    omega
  have y := Int.emod_nonneg (value g.gain q - g.target) pos.ne'
  omega

end DelacorteFilter.Residue
#print axioms DelacorteFilter.Residue.swap_delta
#print axioms DelacorteFilter.Residue.characterization
#print axioms DelacorteFilter.Residue.round_iff
