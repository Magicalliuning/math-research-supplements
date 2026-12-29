import Numerator

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryPieces
open Polynomial Set Filter Topology
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R2 (gap_cont between_zeros)
noncomputable section

def rootsOf (S : Set ℚ[X]) : Set ℝ :=
  {z | ∃ P ∈ S, P ≠ 0 ∧ aeval z P = 0}

lemma roots_finite {S : Set ℚ[X]} (fin : S.Finite) : (rootsOf S).Finite := by
  let D := {P ∈ S | P ≠ 0}
  have fd : D.Finite := fin.subset fun _ h => h.1
  have sets (P : ℚ[X]) (hp : P ∈ D) : {z : ℝ | aeval z P = 0}.Finite := by
    have mapne : P.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero hp.2
    apply (Polynomial.finite_setOfPred_isRoot mapne).subset
    intro z hz
    change Polynomial.eval z (P.map (algebraMap ℚ ℝ)) = 0
    rw [Polynomial.eval_map]
    exact hz
  apply (fd.biUnion sets).subset
  rintro z ⟨P,hp,hne,hz⟩
  exact mem_biUnion ⟨hp,hne⟩ hz

lemma boundary {S : Set ℚ[X]} {f : ℝ → ℝ} (fin : S.Finite)
    (rep : ∀ x : ℝ, 0 < x → ∃ P ∈ S, aeval x P = f x)
    {x : ℝ} (hx : 0 < x) (cf : ContinuousAt f x) (z : f x = 0)
    (varies : ¬ ∀ᶠ y in 𝓝 x, f y = 0) : x ∈ rootsOf S := by
  classical
  by_contra r
  apply varies
  have all : ∀ᶠ y in 𝓝 x, ∀ P ∈ S, P = 0 ∨ aeval y P ≠ f y := by
    apply fin.eventually_all.mpr
    intro P hp
    by_cases zero : P = 0
    · exact Eventually.of_forall fun _ => Or.inl zero
    have nz : aeval x P - f x ≠ 0 := by
      rw [z,sub_zero]
      exact fun hz => r ⟨P,hp,zero,hz⟩
    have c : ContinuousAt (fun y => aeval y P - f y) x :=
      (Polynomial.continuous_aeval P).continuousAt.sub cf
    have ev := c.eventually (isOpen_compl_singleton.mem_nhds
      (show aeval x P-f x ∈ ({0} : Set ℝ)ᶜ from nz))
    filter_upwards [ev] with y hy
    exact Or.inr (sub_ne_zero.mp hy)
  filter_upwards [all,lt_mem_nhds hx] with y hh hy
  obtain ⟨P,hp,ey⟩ := rep y hy
  have e := (hh P hp).resolve_right (not_not.mpr ey)
  rw [← ey,e,map_zero]

def G (n : ℕ) (p r : ℚ) (s : ℝ) :=
  pullFirst n (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s)) -
  pullSecond n (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s))

def W (n : ℕ) (p r : ℚ) := weighted n p (start 1) (start r)

lemma G_cont (n : ℕ) {p r : ℚ} (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hr : 0 < (r:ℝ)) {s : ℝ} (hs : 0 < s) : ContinuousAt (G n p r) s := by
  have q := sub_pos.mpr hp1
  exact gap_cont n (fun x => p*x) (fun x => (1-(p:ℝ))*x)
    (fun x => p*(r*x)) (fun x => (1-(p:ℝ))*(r*x)) s (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (mul_pos hp hs) (mul_pos q hs)
    (mul_pos hp (mul_pos hr hs)) (mul_pos q (mul_pos hr hs))

lemma History.weight_cont (A : History) (n : ℕ) : Continuous (A.weight n) := by
  have c : Continuous A.initial := by
    unfold History.initial
    by_cases e : A.count=0
    · simp only [e,if_true]; exact continuous_const
    simp only [e,if_false]
    unfold History.size
    fun_prop
  have d : Continuous (A.tail n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      exact ih.mul (show Continuous fun z => A.size z+(n:ℝ)+1 by unfold History.size; fun_prop)
  exact c.mul d

lemma factorization (n : ℕ) (p r : ℚ) (s : ℝ) :
    W n p r s = ((start 1).weight n s * (start r).weight n s)*G n p r s := by
  simp [W,weighted,adv,G,History.a,History.b,start]

lemma W_cont (n : ℕ) {p r : ℚ} (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hr : 0 < (r:ℝ)) {s : ℝ} (hs : 0 < s) : ContinuousAt (W n p r) s := by
  have h := ((History.weight_cont (start 1) n).mul
    (History.weight_cont (start r) n)).continuousAt.mul (G_cont n hp hp1 hr hs)
  exact h.congr (Eventually.of_forall fun z => (factorization n p r z).symm)

lemma W_sign (n : ℕ) (p : ℚ) {r : ℚ} (hr : 0 < (r:ℝ)) {s : ℝ} (hs : 0 < s) :
    W n p r s < 0 ↔ G n p r s < 0 := by
  rw [factorization]
  have h := mul_pos ((start 1).weight_pos s n (by simp [start]) hs)
    ((start r).weight_pos s n hr hs)
  exact ⟨fun bad => lt_of_not_ge (fun ge => bad.not_ge (mul_nonneg h.le ge)),
    mul_neg_of_pos_of_neg h⟩

lemma left_change {f : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (neg : ∀ x ∈ Ioo a b, f x < 0) : ¬ ∀ᶠ x in 𝓝 a, f x = 0 := by
  intro flat
  obtain ⟨ε,he,w⟩ := Metric.eventually_nhds_iff.mp flat
  obtain ⟨z,l,u⟩ := exists_between (lt_min h (show a<a+ε by linarith))
  have d : dist z a < ε := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]
    linarith [(lt_min_iff.mp u).2]
  exact (neg z ⟨l,(lt_min_iff.mp u).1⟩).ne (w d)

lemma right_change {f : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (neg : ∀ x ∈ Ioo a b, f x < 0) : ¬ ∀ᶠ x in 𝓝 b, f x = 0 := by
  intro flat
  obtain ⟨ε,he,w⟩ := Metric.eventually_nhds_iff.mp flat
  obtain ⟨z,l,u⟩ := exists_between (max_lt h (show b-ε<b by linarith))
  have d : dist z b < ε := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr u)]
    linarith [(max_lt_iff.mp l).2]
  exact (neg z ⟨(max_lt_iff.mp l).1,u⟩).ne (w d)

end
end BerryPieces
#print axioms BerryPieces.roots_finite
#print axioms BerryPieces.boundary
#print axioms BerryPieces.W_sign
