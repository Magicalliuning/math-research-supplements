import Near
import Rows
/-!
# A finite list of shifts at a single distinguished digit

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def atW (k j : ℕ) := (W k).getD j 0

/-- Read the first two or three digits only. For c = 1 the allowed
deletions are 1d → d, d1 → 1 (nonzero d), and 101 → 1. -/
def Move (c k r : ℕ) : Prop :=
  (r = 1 ∧ atW k 1 ≠ 0 ∧ (atW k 0 = c ∨ atW k 1 = c)) ∨
  (r = 2 ∧ atW k 0 = c ∧ atW k 1 = 0 ∧ atW k 2 = c)

/-- Every fixed width after an allowed deletion on sufficiently late terms
can be copied at the front of a late term. -/
def Transfer (c : ℕ) : Prop :=
  ∀ t B, ∃ K, ∀ k ≥ K, ∀ r, Move c k r → r+t ≤ (W k).length →
    ∃ i ≥ B, t ≤ (W i).length ∧ ∀ j < t, atW i j = atW k (r+j)

def Seen (f : ℕ → ℕ) (t b : ℕ) : Prop :=
  ∀ B, ∃ k ≥ B, ∃ s ≤ b, s+t ≤ (W k).length ∧
    ∀ j < t, atW k (s+j) = f j

/-- Overwrite the free positions before a chosen offset and retain all the
subsequent digits of the requested prefix. An earlier occurrence is still
late because we keep more digits than the entire tape through B. -/
theorem prepare {c : ℕ} (hc : 0 < c) (hd : c < 10) (B t : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ s : ℕ, ∃ i ≥ B, t ≤ (W i).length ∧
      ∀ j < t, atW i j =
        if j < s ∧ (cut k+j)%2 ≠ 0 then c else atW k j := by
  obtain ⟨K,H⟩ := wide (cut B+t+2)
  refine ⟨K,?_⟩
  intro k hk s
  let r := cut B+t+1+(cut k+cut B+t)%2
  have gt : cut B+t < r := by unfold r;omega
  have lt : r < (W k).length := by have := H k hk;unfold r;omega
  have odd : (cut k+r)%2 ≠ 0 := by unfold r;omega
  let f := fun j => if j < s ∧ (cut k+j)%2 ≠ 0 then c else atW k j
  have hf : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact hd
      · exact word_bound _ _
    · intro _
      unfold f
      split
      · exact hc.ne'
      · exact lead (step k).1.1
  obtain ⟨x,hx,hl,e⟩ := large_word f hf (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hl e
  have fit : Fits (stream k) x := by
    apply compatible (by omega)
    · rw [hl]
      intro j hj he
      rw [e j hj]
      exact if_neg fun h => h.2 he
    · rw [hl]
      exact fun h => False.elim (odd h)
  obtain ⟨_|i,hi,he⟩ := hit hx fit (shorter (show (word x).length < (W k).length by omega)).le
  · omega
  have len : (W i).length = r := by rw [W,he,hl]
  have ib : B ≤ i := by
    by_contra! small
    have a := mono.monotone (show i+1 ≤ B by omega)
    rw [add] at a
    omega
  refine ⟨i,ib,by omega,?_⟩
  intro j hj
  rw [atW,W,he,e _ (by omega)]

theorem shrink {c : ℕ} (hc : 0 < c) (hd : c < 10) (tr : Transfer c)
    {f : ℕ → ℕ} {t b : ℕ} (ht : 0 < t) (first : f 0 = c)
    (prev : Seen f t (b+1)) : Seen f t b := by
  intro B
  let T := b+1+t
  obtain ⟨J,hJ⟩ := tr T B
  obtain ⟨K,hK⟩ := prepare hc hd J (T+2)
  obtain ⟨k,hk,s,hs,hw,e⟩ := prev (B+K)
  by_cases done : s ≤ b
  · exact ⟨k,by omega,s,done,hw,e⟩
  obtain ⟨i,hi,len,copy⟩ := hK k (by omega) s
  have keep (j : ℕ) (hj : j < t) : atW i (s+j) = f j := by
    rw [copy _ (by unfold T;omega),if_neg (by omega),e j hj]
  have mark : atW i s = c := by simpa [first] using keep 0 ht
  have free (j : ℕ) (jl : j ≤ s) (p : (cut k+j)%2 ≠ 0) : atW i j = c := by
    rcases jl.eq_or_lt with h|h
    · exact h ▸ mark
    rw [copy _ (by unfold T;omega),if_pos ⟨h,p⟩]
  have step' : ∃ r, 1 ≤ r ∧ r ≤ s ∧ r ≤ 2 ∧ Move c i r := by
    by_cases a : atW i 1 = c
    · exact ⟨1,by omega,by omega,by omega,.inl ⟨rfl,by omega,.inr a⟩⟩
    have p : (cut k+1)%2 = 0 := by
      by_contra h
      exact a (free 1 (by omega) h)
    have z := free 0 (by omega) (by omega)
    by_cases u : atW i 1 = 0
    · have s2 : 2 ≤ s := by
        by_contra! small
        exact a (by rwa [show 1 = s by omega])
      exact ⟨2,by omega,s2,le_rfl,.inr ⟨rfl,z,u,free 2 s2 (by omega)⟩⟩
    exact ⟨1,le_rfl,by omega,by omega,.inl ⟨rfl,u,.inl z⟩⟩
  obtain ⟨r,hr,rs,r2,mv⟩ := step'
  obtain ⟨u,hu,lu,eq⟩ := hJ i hi r mv (by omega)
  refine ⟨u,hu,s-r,by omega,by unfold T at lu;omega,?_⟩
  intro j hj
  rw [eq _ (by unfold T;omega),show r+(s-r+j) = s+j by omega,keep j hj]
end
end Suffix303
#print axioms Suffix303.shrink

namespace Suffix303
theorem transfer_iff {c : ℕ} (hc : 0 < c) (hd : c < 10) :
    OMA.S_oeis_a303462.Target ↔ Transfer c := by
  constructor
  · intro full t B
    refine ⟨0,?_⟩
    intro k _ r mv _
    let f := fun j => atW k (r+j)
    have good : Supports 0 f := by
      refine ⟨fun j => word_bound _ _,?_⟩
      intro _
      change atW k (r+0) ≠ 0
      rcases mv with ⟨rfl,h,_⟩|⟨rfl,_,_,e⟩
      · exact h
      · exact e.symm ▸ hc.ne'
    obtain ⟨x,hx,hl,hw⟩ := large_word f good (cut B+t)
    obtain ⟨_|i,hi,he⟩ := full.2.2 (show x ∈ {n : ℕ | 1 ≤ n} from hx)
    · exact False.elim ((by decide : ¬1 ≤ 0) hi)
    have len : (W i).length = cut B+t+1 := by rw [W,he,hl]
    have ib : B ≤ i := by
      by_contra! small
      have a := mono.monotone (show i+1 ≤ B by omega)
      rw [add] at a
      omega
    refine ⟨i,ib,by omega,?_⟩
    intro j hj
    rw [atW,W,he,hw _ (by omega)]
  intro tr
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  let d := (word m).length
  let f : ℕ → ℕ := fun j => if j = 0 ∨ d < j then c else (word m).getD (j-1) 0
  have fst : f 0 = c := by simp [f]
  have hf (j : ℕ) : f j < 10 := by
    unfold f
    split
    · exact hd
    exact word_bound _ _
  have start : Seen f (d+2) (20*(d+2)^2) := by
    intro B
    obtain ⟨i,hi,o,ho,le,e⟩ := near_term (d+2) (by omega) f hf B
    exact ⟨i,hi,o,ho,le,e⟩
  have strip (b : ℕ) (h : Seen f (d+2) b) : Seen f (d+2) 0 := by
    induction b with
    | zero => exact h
    | succ b ih => exact ih (shrink hc hd tr (by omega) fst h)
  obtain ⟨K,hK⟩ := tr (d+1) 0
  obtain ⟨i,hi,s,hs,len,e⟩ := strip _ start K
  have es : s = 0 := by omega
  subst s
  simp only [Nat.zero_add] at e
  have front : atW i 1 ≠ 0 := by
    rw [e 1 (by omega)]
    have pos : 0 < d := headsize hm
    simpa [f,show ¬d < 1 by omega] using lead hm
  have mv : Move c i 1 := .inl ⟨rfl,front,.inl ((e 0 (by omega)).trans fst)⟩
  obtain ⟨k,_,len',copy⟩ := hK i hi 1 mv (by omega)
  have short : (word m).length < (W k).length := len'
  have fit : Fits (stream k) m := by
    apply compatible short
    · intro j hj _
      change (word m).getD j 0 = atW k j
      change j < d at hj
      rw [copy j (by omega),e _ (by omega)]
      simp [f,show ¬d < 1+j by omega,show 1+j-1 = j by omega]
    · intro _
      change atW k d ≠ 0
      rw [copy _ (by omega),e _ (by omega)]
      simp [f,show d < 1+d by omega,hc.ne']
  exact hit hm fit (shorter short).le
end Suffix303
#print axioms Suffix303.transfer_iff
