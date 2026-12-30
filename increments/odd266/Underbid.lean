import Door
import Relative

/-!
# Finite accounting on the actual A266191 trajectory

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The index i of a potential intermediate choice refers to terms i,
whose two last entries are a(i+2), a(i+3). We compare the legal prices
at this actual prefix, remembering its entire inventory.
-/

namespace Odd266.Transfer
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open Odd266.Graph Odd266.State Odd266.Fiber Odd266.Count
open Classical

/-- An option exists, but every legal intermediate value opening the
target costs strictly more than the true winner. -/
def Underbid (i u : ℕ) : Prop :=
  Door (terms i) u ∧ ∀ w : ℕ, Legal (terms i) w →
    Clear (terms i ++ [w]) u → a (i+4) < w

lemma raw_clear (m u : ℕ) :
    admissible u m ↔ Clear (terms m) u := by
  refine ⟨?_,actual_clear⟩
  intro h
  unfold admissible at h
  let x := (terms m).dropLast.getLastD 0
  let y := (terms m).getLastD 0
  have hr := actual_ready m
  change IsFibbinary (u*y*x) at h
  have hh : IsFibbinary (u*(y*x)) := by rwa [← mul_assoc]
  have hc := strip hh
  rw [core_mul hr.2 hr.1] at hc
  change IsFibbinary (core x * core y * u)
  change IsFibbinary (u * (core y * core x)) at hc
  rwa [show core x * core y * u = u * (core y * core x) by ring]

lemma underbid_iff (i u : ℕ) (h : Door (terms i) u) :
    Underbid i u ↔ ¬ admissible u (i+1) := by
  have ht : terms (i+1) = terms i ++ [a (i+4)] := by rw [terms,at_stage]
  constructor
  · intro hu ha
    have hc := (raw_clear _ _).mp ha
    rw [ht] at hc
    exact (hu.2 _ (spec i) hc).false
  · intro hn
    refine ⟨h,fun w hw hc => lt_of_le_of_ne (least hw.1 hw.2.1 hw.2.2) ?_⟩
    intro he
    apply hn
    apply (raw_clear _ _).mpr
    rwa [ht,he]

noncomputable def trialsAt (m t L : ℕ) :=
  (Finset.range (m+2)).filter (fun i => a (i+2) ∈ fiber t L)

noncomputable def losses (m t L u : ℕ) :=
  ((trialsAt m t L).filter (fun i => Underbid i u)).card

noncomputable def absent (m t L : ℕ) :=
  ((fiber t L).filter (fun x => x ∉ terms m)).card

/-- The older value, not its successor, certifies that there exists
an intermediate choice. Here it is an actual first odd appearance. -/
lemma option {t L i m u : ℕ} (ht : 0 < t) (hf : IsFibbinary (u*t))
    (hi : i ∈ trialsAt m t L) : Door (terms i) u := by
  obtain ⟨_,ho,ha⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).2
  apply (door_iff (actual_ready i) _).mpr
  have hc : core (a (i+2)) = a (i+2) := by
    have h := oddPart_of_odd ho
    conv_lhs at h => arg 1;rw [core_spec (a (i+2))]
    rw [oddPart_pow_two_mul,oddPart_of_odd (core_odd (a_pos (by omega)))] at h
    exact h
  unfold lastPair
  rw [terms_dropLast_getLastD]
  change Joint (core (a (i+2))) u
  rw [hc]
  exact ⟨t,ht,ha,hf⟩

/-- The single extra slot allows for index 1, which cannot be the
older member of a pair at a choice stage. -/
lemma available_count (m t L : ℕ) :
    (fiber t L).card ≤ 1 + absent m t L + (trialsAt m t L).card := by
  let A := (fiber t L).filter (fun x => x ∉ terms m)
  let W := (trialsAt m t L).image (fun i => a (i+2))
  have h : fiber t L ⊆ ({1} ∪ A) ∪ W := by
    intro x hx
    by_cases hu : x ∈ terms m
    · obtain ⟨j,hj,hj',he⟩ := mem_terms_iff_exists_a.mp hu
      by_cases h1 : j = 1
      · subst j
        rw [a_one] at he
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr he.symm))
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [he]⟩,he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hu⟩))
  have he := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have h1 : (({1} : Finset ℕ) ∪ A).card ≤ 1 + A.card := by
    simpa only [Finset.card_singleton] using Finset.card_union_le ({1} : Finset ℕ) A
  exact he.trans (Nat.add_le_add h1 Finset.card_image_le)

theorem finite_bound {m t L u j : ℕ} (hu : Odd u) (ht : 0 < t)
    (hf : IsFibbinary (u*t)) (miss : 2^j*u ∉ terms (m+3)) :
    (fiber t L).card + rank (m+3) (2^j*u) ≤
      1 + absent m t L + losses m t L u + rank 0 (2^j*u) := by
  let T := trialsAt m t L
  let G := T.filter (fun i => ¬ Underbid i u)
  let A := G.image (fun i => i+1)
  have hcount : losses m t L u + G.card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (p := fun i => Underbid i u)
  have hcert : ∀ s ∈ A, 0 ≤ s ∧ s < m+3 ∧ admissible (2^j*u) s := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have hl : i < m+2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine ⟨Nat.zero_le _,by omega,(scaled _ _ _).mpr ?_⟩
    by_contra h
    exact hg ((underbid_iff i u (option ht hf hi)).mpr h)
  have hp := hu.pos
  have hb := budget (by positivity : 0 < 2^j*u) (Nat.zero_le _) A hcert miss
  have he : A.card = G.card := Finset.card_image_of_injective _ (by
    intro i j h;exact Nat.add_right_cancel h)
  have hs : (fiber t L).card ≤ 1 + absent m t L + T.card := available_count m t L
  omega

/-- For an omitted dyadic level, all compatible multipliers have this
uniform lower bound on missing entries plus actual underbids. -/
theorem loss_or_absence {u t : ℕ} (hu : Odd u) (ht : 0 < t) (hf : IsFibbinary (u*t)) :
    ∃ H : ℕ, 0 < H ∧ ∀ j m N : ℕ, 2^j*u ∉ terms (m+3) →
      (words N).card + rank (m+3) (2^j*u) ≤
      1 + absent m t (H*N) + losses m t (H*N) u + rank 0 (2^j*u) := by
  obtain ⟨H,hH,hb⟩ := fiber_lower ht
  refine ⟨H,hH,fun j m N hm => ?_⟩
  exact (Nat.add_le_add_right (hb N) _).trans (finite_bound hu ht hf hm)

end Odd266.Transfer
