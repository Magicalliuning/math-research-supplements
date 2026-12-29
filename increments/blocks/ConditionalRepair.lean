import SplitRange
import SplitThree

/-!
Beyond 2n, split small donor values if a bad group carries at least
two ones and c ≤ 3n-2, or if the number of ones exceeds c-2n.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet note 3265215.
-/

namespace Savings
variable {n c : ℕ} {B : Bag}

def Ready (c n : ℕ) (B : Bag) :=
  (c+1 < 3*n ∧ 2 ≤ c-weight B) ∨ c < 2*n+(c-weight B)

theorem exchange {p : ℕ} (h : Legal c B) (bad : B.sum < c-n)
    (above : 2*n ≤ c) (ready : Ready c n B)
    (pp : 1 ≤ p) (pc : p+1 ≤ n) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q ≤ p ∧ Legal c (p ::ₘ R) ∧
      loss (c-n) (p ::ₘ R) < loss (c-n) B := by
  rcases ready with ⟨cn,ones⟩|room
  · obtain ⟨Q,R,e,wq,qu⟩ := split_three h bad ones cn (by omega) pc
    have cap := h.cap
    have pos := h.pos
    rw [e,pos_add] at pos
    have gain : Q.sum < p := by
      by_cases z : Q.card=0
      · rw [Multiset.card_eq_zero.mp z];simp;omega
      · unfold weight at wq;omega
    refine ⟨Q,R,e,by omega,⟨pos_cons.mpr ⟨pp,pos.2⟩,?_⟩,?_⟩
    · rw [e,weight_add] at qu cap
      rw [weight_cons]; omega
    · rw [e,Multiset.sum_add] at bad
      simp only [loss,Multiset.sum_cons,e,Multiset.sum_add]
      omega
  · exact shorten_above h bad (by omega) (by omega) pp (by omega)

theorem tight_of_ready {P : Pool} (h : Best c (c-n) P) (hb : B ∈ P)
    (bad : B.sum < c-n) (above : 2*n ≤ c) (ready : Ready c n B) :
    ∀ A ∈ P, ∀ p D, A = p ::ₘ D → D.sum < c-n := by
  intro A ha p D e
  subst A
  by_contra! big
  have leg := h.ok _ ha
  have ⟨pp,pd⟩ := pos_cons.mp leg.pos
  have le := leg.cap
  rw [weight_cons] at le
  have pc : p+1+(c-n) ≤ c := by unfold weight at le; omega
  obtain ⟨Q,R,eq,wq,lg,im⟩ := exchange (h.ok _ hb) bad above ready pp (by omega)
  have pq : Pos Q := (pos_add.mp (eq ▸ (h.ok _ hb).pos : Pos (Q+R) )).1
  have neq : p ::ₘ D ≠ B := by
    intro eu;rw [← eu,Multiset.sum_cons] at bad;omega
  obtain ⟨F,ef⟩ := Multiset.exists_cons_of_mem hb
  rw [ef,Multiset.mem_cons] at ha
  obtain ⟨G,eg⟩ := Multiset.exists_cons_of_mem (ha.resolve_left neq)
  have pool := ef.trans (congrArg (fun U => B ::ₘ U) eg)
  have replace := h.best ((p ::ₘ R) ::ₘ (Q+D) ::ₘ G) (by simp [pool])
    (by simp only [pool,Multiset.sum_cons,eq];simp only [← Multiset.singleton_add];ac_rfl)
    (by
      intro X hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact lg
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact ⟨pos_add.mpr ⟨pq,pd⟩,by rw [weight_add]; omega⟩
      · exact h.ok _ (by rw [pool];simp [hx]))
  have ez : loss (c-n) (Q+D) = 0 := by unfold loss; rw [Multiset.sum_add]; omega
  simp only [pool,cost,Multiset.map_cons,Multiset.sum_cons,ez] at replace
  change loss (c-n) B + (loss (c-n) (p ::ₘ D) + cost (c-n) G) ≤ loss (c-n) (p ::ₘ R) + (0+cost (c-n) G) at replace
  omega

/-- At c=3n-1 a row of two ones and n-1 threes need not split 3.
Here n≥3, so 3 is within the donor range through n. -/
theorem boundary (n : ℕ) (hn : 3 ≤ n) :
    let B := Multiset.replicate (n-1) 2
    Legal (3*n-1) B ∧ B.sum < 3*n-1-n ∧ 3*n-1-weight B = 2 ∧
    ¬ ∃ Q R : Bag, B=Q+R ∧ weight Q < 3 ∧ 3 ≤ weight Q+2 := by
  intro B
  have count : B.card = n-1 := Multiset.card_replicate _ _
  have sum : B.sum = (n-1)*2 := by simp [B,Multiset.sum_replicate,smul_eq_mul]
  have w : weight B = (n-1)*3 := by unfold weight;omega
  refine ⟨⟨?_,by omega⟩,by omega,by omega,?_⟩
  · intro v hv
    have := (Multiset.mem_replicate.mp hv).2
    omega
  · rintro ⟨Q,R,e,small,lo⟩
    by_cases empty : Q = 0
    · simp [empty,weight] at lo
    have ne : 0 < Q.card := by
      by_contra! h
      exact empty (Multiset.card_eq_zero.mp (by omega))
    have large : 2*Q.card ≤ Q.sum := by
      clear small lo ne empty
      have all (x) (hx : x ∈ Q) : x = 2 := by
        have mem : x ∈ B := by rw [e]; exact Multiset.mem_add.mpr (.inl hx)
        exact (Multiset.mem_replicate.mp mem).2
      clear e
      induction Q using Multiset.induction_on with
      | empty => simp
      | cons v Q ih =>
        have := all v (by simp)
        have := ih (fun x hx => all x (by simp [hx]))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    unfold weight at small
    omega
end Savings
