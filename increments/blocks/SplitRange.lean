import Savings

/-!
A splitting criterion beyond twice the row length.
Liuning Peng with OpenAI Codex. Related to the exceptional short rows
in @Alex-Bouchet's length-repair notes 3264765 and 3265117.
-/
namespace Savings
variable {B : Bag} {c s n : ℕ}

lemma spare_bound (h : Legal c B) (bad : B.sum < s) (room : 2*s < c + (c-weight B))
    {t : ℕ} (_pt : 1 ≤ t) (tn : t+s ≤ c) :
    ∃ A X : Bag, B=A+X ∧ t ≤ weight A + (c-weight B) ∧
      ∀ v ∈ A, v+1 ≤ c-weight B := by
  let f := c-weight B
  have cap := h.cap
  by_cases large : ∃ v ∈ B, f ≤ v
  · obtain ⟨v,hv,big⟩ := large
    obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem hv
    refine ⟨X,{v},by rw [e,add_comm,Multiset.singleton_add],?_,?_⟩
    · rw [e,weight_cons] at cap ⊢
      rw [e,Multiset.sum_cons] at bad
      omega
    · intro w hw
      obtain ⟨Y,ey⟩ := Multiset.exists_cons_of_mem hw
      have po := h.pos
      rw [e,ey,pos_cons,pos_cons] at po
      have le := po.2.2.le
      dsimp [f] at big
      rw [e,ey,Multiset.sum_cons,Multiset.sum_cons] at bad
      rw [e,ey] at room big cap ⊢
      unfold weight at *
      simp only [Multiset.sum_cons,Multiset.card_cons] at room big cap ⊢
      omega
  · exact ⟨B,0,by simp,by omega,fun v hv => by
      have : v < f := lt_of_not_ge fun e => large ⟨v,hv,e⟩
      exact this⟩

lemma shorten_above {p : ℕ} (h : Legal c B) (bad : B.sum < s)
    (room : 2*s < c+(c-weight B)) (hi : c ≤ 2*s)
    (pp : 1 ≤ p) (pc : p+1+s ≤ c) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q ≤ p ∧ Legal c (p ::ₘ R) ∧
      loss s (p ::ₘ R) < loss s B := by
  have cap := h.cap
  obtain ⟨A,X,e,fit,small⟩ := spare_bound h bad room (by omega) pc
  obtain ⟨Q,U,eq,wq,qu⟩ := take A (by omega) fit (by omega) small
  have orig : B = Q+(U+X) := by rw [e,eq,add_assoc]
  have pos := h.pos
  rw [orig,pos_add] at pos
  have gain : Q.sum < p := by
    by_cases z : Q.card=0
    · rw [Multiset.card_eq_zero.mp z];simp;omega
    · unfold weight at wq;omega
  refine ⟨Q,U+X,orig,by omega,⟨pos_cons.mpr ⟨pp,pos.2⟩,?_⟩,?_⟩
  · rw [orig,weight_add] at qu cap
    rw [weight_cons]; omega
  · simp only [orig,Multiset.sum_add] at bad
    simp only [loss,Multiset.sum_cons,orig,Multiset.sum_add]
    omega

theorem tight_above {P : Pool} (h : Best c s P) (hb : B ∈ P)
    (bad : B.sum < s) (room : 2*s < c+(c-weight B)) (hi : c ≤ 2*s) :
    ∀ A ∈ P, ∀ p D, A = p ::ₘ D → D.sum < s := by
  intro A ha p D e
  subst A
  by_contra! big
  have leg := h.ok _ ha
  have ⟨pp,pd⟩ := pos_cons.mp leg.pos
  have le := leg.cap
  rw [weight_cons] at le
  have pc : p+1+s ≤ c := by unfold weight at le; omega
  obtain ⟨Q,R,eq,wq,lg,im⟩ := shorten_above (h.ok _ hb) bad room hi pp pc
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
  have ez : loss s (Q+D) = 0 := by unfold loss; rw [Multiset.sum_add]; omega
  simp only [pool,cost,Multiset.map_cons,Multiset.sum_cons,ez] at replace
  change loss s B + (loss s (p ::ₘ D) + cost s G) ≤ loss s (p ::ₘ R) + (0+cost s G) at replace
  omega
end Savings
