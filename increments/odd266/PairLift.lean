import PairGraph
import Minimal

/-!
# Lifting a path to fresh choices from an arbitrary A266191 prefix
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

Every step uses the least unused power-of-two multiple on its chosen
odd ray. There is no assumption that the globally least eligible number
follows a prescribed path.
-/

namespace Odd266.Graph
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count Odd266.State

noncomputable def lastPair (L : List ℕ) : Pair :=
  (core (L.dropLast.getLastD 0),core (L.getLastD 0))

def Ready (L : List ℕ) := 0 < L.dropLast.getLastD 0 ∧ 0 < L.getLastD 0

def Legal (L : List ℕ) (x : ℕ) :=
  0 < x ∧ x ∉ L ∧ IsFibbinary (x * L.getLastD 0 * L.dropLast.getLastD 0)

noncomputable def price (L : List ℕ) (u : ℕ) := 2^gap L u * u

def Step (L K : List ℕ) : Prop := ∃ u : ℕ, Odd u ∧ Legal L (price L u) ∧ K = L ++ [price L u]

abbrev Follow := Relation.ReflTransGen Step

lemma price_core {L : List ℕ} {u : ℕ} (hu : Odd u) : core (price L u) = u := by
  have hp : 0 < price L u := by have := hu.pos;unfold price;positivity
  have h := oddPart_pow_two_mul (gap L u) u
  rw [oddPart_of_odd hu] at h
  rw [show 2^gap L u * u = price L u by rfl,core_spec (price L u),
    oddPart_pow_two_mul,oddPart_of_odd (core_odd hp)] at h
  exact h

lemma restore (L : List ℕ) (w : ℕ)
    (hf : IsFibbinary ((lastPair L).1 * (lastPair L).2 * core w)) :
    IsFibbinary (w * L.getLastD 0 * L.dropLast.getLastD 0) := by
  let a := L.dropLast.getLastD 0
  let b := L.getLastD 0
  let k := padicValNat 2 a + padicValNat 2 b + padicValNat 2 w
  have h := fibbinary_pow_two_mul k _ hf
  change IsFibbinary (2^k * (core a * core b * core w)) at h
  have e : 2^k * (core a * core b * core w) = w*b*a := by
    unfold k
    rw [pow_add,pow_add]
    calc
      _ = (2^padicValNat 2 w * core w) * (2^padicValNat 2 b * core b) *
          (2^padicValNat 2 a * core a) := by ring
      _ = _ := by rw [← core_spec,← core_spec,← core_spec]
  rwa [e] at h

lemma one_step {p q : Pair} (h : Move p q) {L : List ℕ}
    (hr : Ready L) (he : lastPair L = p) :
    ∃ K, Step L K ∧ Ready K ∧ lastPair K = q := by
  let w := price L q.2
  have hw : 0 < w := by have := h.2.1.pos;unfold w price;positivity
  have hc : core w = q.2 := price_core h.2.1
  have hf := restore L w (by rw [he,hc];exact h.2.2)
  refine ⟨L++[w],⟨q.2,h.2.1,⟨hw,gap_free _ h.2.1.pos,hf⟩,rfl⟩,?_,?_⟩
  · unfold Ready
    rw [List.dropLast_concat]
    refine ⟨hr.2,?_⟩
    cases L <;> simpa [List.getLastD] using hw
  · have hlast : (L++[w]).getLastD 0 = w := by cases L <;> simp [List.getLastD]
    unfold lastPair
    rw [List.dropLast_concat,hlast,hc]
    exact Prod.ext ((congrArg Prod.snd he).trans h.1.symm) rfl

theorem lift_path {p q : Pair} (h : Reach p q) {L : List ℕ}
    (hr : Ready L) (he : lastPair L = p) :
    ∃ K, Follow L K ∧ Ready K ∧ lastPair K = q := by
  induction h with
  | refl => exact ⟨L,.refl,hr,he⟩
  | tail _ h ih =>
    obtain ⟨M,hM,hR,hE⟩ := ih
    obtain ⟨K,hK,hr',he'⟩ := one_step h hR hE
    exact ⟨K,hM.tail hK,hr',he'⟩

lemma actual_ready (m : ℕ) : Ready (terms m) := by
  unfold Ready
  rw [terms_getLastD,terms_dropLast_getLastD]
  exact ⟨a_pos (by omega),a_pos (by omega)⟩

lemma actual_region (m : ℕ) : Region (lastPair (terms m)) := by
  unfold Region lastPair
  rw [terms_getLastD,terms_dropLast_getLastD]
  dsimp only
  refine ⟨core_odd (a_pos (by omega)),core_odd (a_pos (by omega)),?_⟩
  rw [class_at (by omega),class_at (by omega)]
  split_ifs <;> omega

theorem accessible (m : ℕ) {q : Pair} (hq : Region q) :
    ∃ K, Follow (terms m) K ∧ Ready K ∧ lastPair K = q :=
  lift_path (connected (actual_region m) hq) (actual_ready m) rfl

/-- The real process is one of these paths. -/
lemma actual_step (m : ℕ) : Step (terms m) (terms (m+1)) := by
  have h := spec m
  have he : price (terms m) (core (a (m+4))) = a (m+4) := (winner_eq_offer m).symm
  exact ⟨_,core_odd h.1,by rw [he]; exact h,by rw [he,at_stage,terms]⟩

lemma follow_mem {L K : List ℕ} (h : Follow L K) {x : ℕ} (hx : x ∈ L) : x ∈ K := by
  induction h with
  | refl => exact hx
  | tail _ h ih =>
    obtain ⟨_,_,_,rfl⟩ := h
    exact List.mem_append.mpr (Or.inl ih)

lemma local_winner {m x : ℕ} (hx : Minimal m x) {L : List ℕ}
    (h : Follow (terms m) L) (hl : Legal L x) : next L = x := by
  let S := {v : ℕ | 0 < v ∧ v ∉ L ∧
    IsFibbinary (v * L.getLastD 0 * L.dropLast.getLastD 0)}
  have hs : x ∈ S := hl
  have ht : next L ∈ S := Nat.sInf_mem ⟨x,hs⟩
  exact le_antisymm (Nat.sInf_le hs) (le_of_not_gt fun he =>
    ht.2.1 (follow_mem h (hx.2.2 _ ht.1 he)))

lemma stop_before {m x : ℕ} (hx : Minimal m x) {K : List ℕ}
    (h : Follow (terms m) K) (hk : x ∈ K) :
    ∃ L, Follow (terms m) L ∧ Legal L x ∧ next L = x := by
  induction h with
  | refl => exact (hx.2.1 hk).elim
  | @tail M K h s ih =>
    by_cases hm : x ∈ M
    · exact ih hm
    obtain ⟨u,_,hu,rfl⟩ := s
    have he : x = price M u := List.mem_singleton.mp ((List.mem_append.mp hk).resolve_left hm)
    have hleg : Legal M x := by rwa [he]
    exact ⟨M,h,hleg,local_winner hx h hleg⟩

/-- At any actual prefix, the current least missing number is a genuine
greedy winner after some finite legal extension. Only the final choice
is required to be globally minimal. All intermediate choices are fresh
and minimal on their own odd rays. -/
theorem forced_finish {m x : ℕ} (hx : Minimal m x) :
    ∃ L, Follow (terms m) L ∧ Legal L x ∧ next L = x := by
  have ho := core_odd hx.1
  obtain ⟨c,hc,hf⟩ := extension (show Odd 3 by decide) ho
  have hr : Region (3,c) := ⟨(show Odd 3 by decide),hc,Or.inl rfl⟩
  obtain ⟨K,hK,_,he⟩ := accessible m hr
  by_cases hk : x ∈ K
  · exact stop_before hx hK hk
  have hleg : Legal K x := by
    refine ⟨hx.1,hk,restore K x ?_⟩
    rw [he]
    change IsFibbinary (3*c*core x)
    rwa [show 3*c*core x = 3*core x*c by ring]
  exact ⟨K,hK,hleg,local_winner hx hK hleg⟩

end Odd266.Graph
