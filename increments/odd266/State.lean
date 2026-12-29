import Bridges
import Count

/-!
# Inventory and minimal unused levels in A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191. The odd part and the exponent together
recover each term. A state must also say how many levels of each odd
part have already been used. We use the halving theorem of #344571.
-/

namespace Odd266.State
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count

noncomputable def gap (L : List ℕ) (u : ℕ) : ℕ := sInf {j : ℕ | 2^j*u ∉ L}

noncomputable def level (m u : ℕ) := gap (terms m) u
noncomputable def offer (m u : ℕ) := 2^level m u * u

lemma gap_free (L : List ℕ) {u : ℕ} (hu : 0 < u) : 2^(gap L u)*u ∉ L := by
  have le_sum (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with e|hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  apply Nat.sInf_mem (s := {j : ℕ | 2^j*u ∉ L})
  refine ⟨L.sum,fun h => ?_⟩
  exact (Nat.lt_two_pow_self (n := L.sum)).not_ge
    ((Nat.le_mul_of_pos_right _ hu).trans (le_sum L _ h))

lemma levels {u m j : ℕ} (hu : 0 < u) :
    2^j*u ∈ terms m ↔ j < level m u := by
  constructor
  · intro h
    by_contra! hj
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' hj
    rw [hd,pow_add,mul_assoc] at h
    exact gap_free _ hu (drop_twos m (2^level m u*u) d (by positivity) h)
  · intro hj
    by_contra h
    exact hj.not_ge (Nat.sInf_le (s := {k : ℕ | 2^k*u ∉ terms m}) h)

lemma recover_inventory {x : ℕ} (hx : 0 < x) (m : ℕ) :
    x ∈ terms m ↔ padicValNat 2 x < level m (core x) := by
  have hh := levels (m := m) (j := padicValNat 2 x) (core_odd hx).pos
  rwa [← core_spec] at hh

def admissible (u m : ℕ) : Prop :=
  IsFibbinary (u * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)

lemma scaled (u j m : ℕ) : admissible (2^j*u) m ↔ admissible u m := by
  unfold admissible
  simp only [mul_assoc,fibbinary_pow_two_mul_iff]

lemma at_stage (m : ℕ) : a (m+4) = next (terms m) := by
  rw [a_eq_next (by omega),Nat.add_sub_cancel]

lemma spec (m : ℕ) : 0 < a (m+4) ∧ a (m+4) ∉ terms m ∧ admissible (a (m+4)) m := by
  refine ⟨a_pos (by omega),?_,?_⟩
  · intro h
    obtain ⟨i,hi,hi',he⟩ := mem_terms_iff_exists_a.mp h
    have := injection i (m+4) hi (by omega) he
    omega
  · unfold admissible
    rw [terms_getLastD,terms_dropLast_getLastD]
    exact triple_fibbinary (n := m+1) (by omega)

lemma least {x m : ℕ} (hx : 0 < x) (hfree : x ∉ terms m) (ha : admissible x m) :
    a (m+4) ≤ x := by
  rw [at_stage]
  exact Nat.sInf_le ⟨hx,hfree,ha⟩

theorem winner_eq_offer (m : ℕ) :
    a (m+4) = offer m (core (a (m+4))) := by
  let w := a (m+4)
  have hw := spec m
  have hu := (core_odd hw.1).pos
  have he : level m (core w) ≤ padicValNat 2 w :=
    le_of_not_gt (fun h => hw.2.1 ((recover_inventory hw.1 m).mpr h))
  have ha : admissible (core w) m := by
    apply (scaled _ (padicValNat 2 w) _).mp
    rw [← core_spec]
    exact hw.2.2
  apply le_antisymm
  · exact least (by unfold offer;positivity) (gap_free _ hu) ((scaled _ _ _).mpr ha)
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans_eq
      (core_spec _).symm

/-- At fixed m this is a minimum over all compatible odd cores,
with the full inventory encoded by the level function. -/
theorem minimum (m : ℕ) :
    IsLeast {x : ℕ | ∃ u : ℕ, Odd u ∧ admissible u m ∧ x = offer m u} (a (m+4)) := by
  constructor
  · have h := spec m
    refine ⟨_,core_odd h.1,?_,winner_eq_offer m⟩
    apply (scaled _ (padicValNat 2 (a (m+4))) _).mp
    rw [← core_spec]
    exact h.2.2
  · rintro x ⟨u,hu,hf,rfl⟩
    have hp := hu.pos
    exact least (by unfold offer; positivity) (gap_free _ hp) ((scaled _ _ _).mpr hf)

theorem same_state {m n : ℕ}
    (h : ∀ u : ℕ, Odd u → level m u = level n u)
    (he : ∀ u : ℕ, Odd u → (admissible u m ↔ admissible u n)) :
    a (m+4) = a (n+4) := by
  have eq : {x : ℕ | ∃ u : ℕ, Odd u ∧ admissible u m ∧ x = offer m u} =
      {x : ℕ | ∃ u : ℕ, Odd u ∧ admissible u n ∧ x = offer n u} := by
    ext x
    constructor
    · rintro ⟨u,hu,hf,hx⟩
      exact ⟨u,hu,(he u hu).mp hf,by unfold offer at *;rwa [← h _ hu]⟩
    · rintro ⟨u,hu,hf,hx⟩
      exact ⟨u,hu,(he u hu).mpr hf,by unfold offer at *;rwa [h _ hu]⟩
  have hl := minimum m
  rw [eq] at hl
  exact hl.unique (minimum n)

end Odd266.State
