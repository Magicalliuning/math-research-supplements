import Cycle

/-!
# Isolating the terms independent of the five orbit phases
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintCycle
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
noncomputable section

def line4 (u : F2) : Finset F2 := {u,-u,u+u,-(u+u)}
def outside (u : F2) := S \ line4 u

def twice (u : F2) (q : F2 → ℂ) (x : F2) :=
  star (q (x+u+u) * q (x+u+u+u+u)) / q (x+u+u+u)

def ac (q : F2 → ℂ) (w : F2) := ∑ x, q (x+w) * star (q x)
def stripTerm (u : F2) (q : F2 → ℂ) :=
  (∑ w ∈ S, ‖ac q w‖^2) + ∑ w ∈ outside u, ‖ac q w‖^2

def collisions (u : F2) (q : F2 → ℂ) (w : F2) :=
  ∑ x, pop u q (x+w) * pop u q x

def fixedEnergy (u : F2) (q : F2 → ℂ) :=
  (collisions u q 0)^2 + 2 * (∑ w ∈ S, (collisions u q w)^2) +
  2 * (stripTerm u q + stripTerm u (twice u q))

def remaining (u : F2) (ψ : F2 → ℂ) :=
  ∑ v ∈ outside u, ∑ w ∈ outside u, ‖G ψ v w‖^2

def margin (q : F2 → ℂ) :=
  (∑ x, ‖q x‖^2) - ∑ w ∈ S, ‖ac q w‖

lemma geom {u : F2} (hu : u ≠ 0) :
    u ≠ -u ∧ u ≠ u+u ∧ u ≠ -(u+u) ∧ -u ≠ u+u ∧ -u ≠ -(u+u) ∧
    u+u ≠ -(u+u) ∧ u+u ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  have h : ∀ t : ZMod 5, t ≠ 0 →
      t ≠ -t ∧ t ≠ t+t ∧ t ≠ -(t+t) ∧ -t ≠ t+t ∧ -t ≠ -(t+t) ∧
      t+t ≠ -(t+t) ∧ t+t ≠ 0 := by decide
  obtain ⟨a,b,c,e,f,g,j⟩ := h _ hi
  exact ⟨fun k => a (congrFun k i),fun k => b (congrFun k i),fun k => c (congrFun k i),
    fun k => e (congrFun k i),fun k => f (congrFun k i),fun k => g (congrFun k i),
    fun k => j (congrFun k i)⟩

lemma lineSub {u : F2} (hu : u ≠ 0) : line4 u ⊆ S := by
  obtain ⟨_,_,_,_,_,_,j⟩ := geom hu
  intro v hv
  simp only [line4,mem_insert,mem_singleton] at hv
  apply mem_erase.mpr
  refine ⟨?_, mem_univ _⟩
  rcases hv with rfl|rfl|rfl|rfl
  · exact hu
  · exact neg_ne_zero.mpr hu
  · exact j
  · exact neg_ne_zero.mpr j

lemma sizeOutside {u : F2} (hu : u ≠ 0) : (outside u).card = 20 := by
  obtain ⟨a,b,c,e,f,g,_⟩ := geom hu
  rw [outside,card_sdiff_of_subset (lineSub hu),sizeS]
  rw [line4, card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; tauto),
    card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; tauto),
    card_insert_of_notMem (by simp only [mem_singleton]; tauto), card_singleton]

lemma lineSum {u : F2} (hu : u ≠ 0) (f : F2 → ℝ) (hf : ∀ v, f (-v) = f v) :
    (∑ v ∈ line4 u, f v) = 2 * (f u + f (u+u)) := by
  obtain ⟨a,b,c,e,g,j,_⟩ := geom hu
  rw [line4,sum_insert (by simp only [mem_insert,mem_singleton]; tauto),
    sum_insert (by simp only [mem_insert,mem_singleton]; tauto),sum_pair j,hf,hf]
  ring

lemma ac_edges (u : F2) (ψ : F2 → ℂ) (w : F2) : ac (edges u ψ) w = G ψ u w := by
  refine sum_congr rfl fun x _ => ?_
  simp only [edges,star_mul,star_star]
  ring

lemma twice_edges (u : F2) (ψ : F2 → ℂ) (h : ∀ x, ψ x ≠ 0) :
    twice u (edges u ψ) = edges (u+u) ψ := by
  funext x
  unfold twice
  rw [← doubled]
  exact mul_div_cancel_right₀ _ (by simp [edges,h])

lemma margin_edges (u : F2) (ψ : F2 → ℂ) : margin (edges u ψ) = d ψ u := by
  unfold margin d C
  simp_rw [ac_edges]
  simp [edges,mul_pow]

lemma coll_edges (u : F2) (ψ : F2 → ℂ) (h : ∀ x, ψ x ≠ 0) : collisions u (edges u ψ) = C ψ := by
  funext w
  simp only [collisions,C,populations u ψ h]

lemma exchange (ψ : F2 → ℂ) (v w : F2) : G ψ v w = G ψ w v := by
  refine sum_congr rfl fun x _ => ?_
  rw [show x + w + v = x + v + w by abel]
  ring

private lemma split {u : F2} (hu : u ≠ 0) (ψ : F2 → ℂ) :
    (∑ v ∈ S, ∑ w ∈ S, ‖G ψ v w‖^2) =
      2 * (stripTerm u (edges u ψ) + stripTerm u (edges (u+u) ψ)) + remaining u ψ := by
  let g := fun v w => ‖G ψ v w‖^2
  let f := fun v => stripTerm u (edges v ψ)
  have fe (v) : f v = (∑ w ∈ S, g v w) + ∑ w ∈ outside u, g v w := by
    simp only [f,stripTerm,ac_edges,g]
  have fh (v) : f (-v) = f v := by
    rw [fe,fe]
    simp [g,even_G]
  change (∑ v ∈ S, ∑ w ∈ S, g v w) = 2*(f u + f (u+u)) + ∑ v ∈ outside u, ∑ w ∈ outside u, g v w
  have part (b : F2 → ℝ) :
      (∑ v ∈ S, b v) = (∑ v ∈ outside u, b v) + ∑ v ∈ line4 u, b v :=
    (sum_sdiff (lineSub hu)).symm
  have crossblock : (∑ v ∈ outside u, ∑ w ∈ line4 u, g v w) =
      ∑ w ∈ line4 u, ∑ v ∈ outside u, g w v := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by unfold g; rw [exchange]
  rw [← lineSum hu f fh, part (fun v => ∑ w ∈ S, g v w)]
  have left : (∑ v ∈ outside u, ∑ w ∈ S, g v w) =
      (∑ v ∈ outside u, ∑ w ∈ outside u, g v w) + (∑ v ∈ outside u, ∑ w ∈ line4 u, g v w) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => part (g v)
  rw [left,crossblock,sum_congr rfl (fun v (_ : v ∈ line4 u) => fe v),sum_add_distrib]
  ring

theorem separate {u : F2} (hu : u ≠ 0) (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : ∀ x, ψ x ≠ 0) :
    purity ψ = fixedEnergy u (edges u ψ) + remaining u ψ := by
  have parts : purity ψ = C ψ 0 ^ 2 + 2 * (∑ v ∈ S, C ψ v ^ 2) +
      ∑ v ∈ S, ∑ w ∈ S, ‖G ψ v w‖^2 := (proof_H1 ψ hn).2
  rw [parts, split hu ψ, fixedEnergy, coll_edges u ψ h, twice_edges u ψ h]
  ring
end
end QuquintCycle
