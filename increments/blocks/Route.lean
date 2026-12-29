import Slots
/-!
A cut formula for the tail counts of sorted displacements.
Liuning Peng with OpenAI Codex. See Slots for the source.
-/
open Finset
namespace PrescribedSums
variable {a b a' b' : ℕ}

/-- When all offsets are at least d, the cut can be taken at most l-d.
Using d=1 for the negative displacements makes the recursion well-founded. -/
lemma tail_cut {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l w d : ℕ)
    (lower : ∀ i, d ≤ u i) :
    after (route u S) l ≤ w ↔
    ∃ k, k ≤ l-d ∧ a + before S k ≤ w+k ∧ tailCount u (l+1-k) ≤ w := by
  rw [after_route hu]
  by_cases wide : a ≤ w
  · exact ⟨fun _ => ⟨0,Nat.zero_le _,by simp [before]; exact wide,(tail_le _ _).trans wide⟩,
      fun _ => (tail_le _ _).trans wide⟩
  have wa : w < a := by omega
  let j : Fin a := ⟨a-1-w,by omega⟩
  have ej : j.val = a-1-w := rfl
  rw [tail_iff (start_strict hu S).monotone l w wa]
  change slot S j.val + u j < l ↔ _
  constructor
  · intro e
    have dl := lower j
    have first := (earlier S j.val (slot S j.val + 1)).mp (Nat.lt_succ_self (slot S j.val))
    refine ⟨slot S j.val + 1,by omega,by omega,(tail_iff hu _ w wa).mpr ?_⟩
    change u j < _
    omega
  · rintro ⟨k,kl,bound,tails⟩
    have es := (earlier S j.val k).mpr (by omega)
    have eo : u j < l+1-k := (tail_iff hu _ w wa).mp tails
    omega

lemma route_compare {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (S T : Finset ℕ)
    (l extra d : ℕ) (lo : ∀ j, d ≤ v j)
    (step : ∀ k, k ≤ l-d → a + before S k ≤ b + before T k + extra)
    (raw : ∀ k, 1 ≤ k → tailCount u k ≤ tailCount v k + extra) :
    after (route u S) l ≤ after (route v T) l + extra := by
  obtain ⟨k,kl,hk,tk⟩ := (tail_cut hv T l _ d lo).mp le_rfl
  have := step k kl
  have := raw (l+1-k) (by omega)
  exact (tail_cut hu S l _ 0 (fun _ => Nat.zero_le _)).mpr ⟨k,by omega,by omega,by omega⟩

lemma route_local {u : Fin a → ℕ} (hu : Monotone u) (S T : Finset ℕ)
    (l d : ℕ) (lo : ∀ i, d ≤ u i)
    (step : ∀ k, k ≤ l-d → before S k = before T k) :
    after (route u S) l = after (route u T) l := by
  apply le_antisymm
  · exact route_compare hu hu S T l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)
  · exact route_compare hu hu T S l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)

theorem simultaneous {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (pos : ∀ j, 1 ≤ v j) :
    ∃ S T : Finset ℕ, S = route u T ∧ T = route v S := by
  let f := fun S => route u (route v S)
  have step (S T : Finset ℕ) (l : ℕ)
      (p : ∀ k, k < l → before S k = before T k) :
      after (f S) l = after (f T) l := by
    apply route_local hu _ _ l 0 (fun _ => Nat.zero_le _)
    intro k kl
    by_cases z : k = 0
    · simp [z,before]
    have eq := route_local hv S T k 1 pos (fun h hh => p h (by omega))
    have h1 := parts (route v S) k
    have h2 := parts (route v T) k
    rw [route_card hv] at h1 h2
    omega
  let seq : ℕ → Finset ℕ := fun n => (f^[n]) ∅
  have nxt (n) : seq (n+1) = f (seq n) := Function.iterate_succ_apply' f n _
  have card (n) : (seq (n+1)).card = a := by rw [nxt]; exact route_card hu _
  have stable (n : ℕ) : ∀ k ≤ n, after (seq (n+1)) k = after (seq (n+2)) k := by
    induction n with
    | zero =>
      intro k hk
      rw [show k = 0 by omega,nxt 0,nxt 1]
      exact step _ _ _ (fun i hi => by omega)
    | succ n ih =>
      intro k hk
      rw [nxt (n+1),nxt (n+2)]
      apply step
      intro i hi
      have e := ih i (by omega)
      have h1 := parts (seq (n+1)) i
      have h2 := parts (seq (n+2)) i
      rw [card] at h1 h2
      omega
  let M := a+b+∑ i, u i
  have bound (n k : ℕ) (big : M < k) : after (seq (n+1)) k = 0 := by
    rw [nxt]
    unfold after
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨x,hx⟩ := card_pos.mp p
    obtain ⟨e,le⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have bs := slot_le (route v (seq n)) i.val
    rw [route_card hv] at bs
    have us : u i ≤ ∑ j, u j := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold M at big
    omega
  refine ⟨seq (M+1),route v (seq (M+1)),?_,rfl⟩
  change seq (M+1) = f (seq (M+1))
  rw [← nxt]
  apply ext_after
  intro k
  rcases le_or_gt k M with h|h
  · exact stable M k h
  · rw [bound M k h,bound (M+1) k h]

end PrescribedSums
