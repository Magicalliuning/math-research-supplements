import TwoBand

/-! The two-band construction with a prescribed bracket for the nonintegral average.
Written with OpenAI Codex. -/

namespace DenewadePair

def Almost (N L b t : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, Perm N p ∧ Perm N q ∧
    ∀ i, i < N → 2*i+t ≤ p i + jump N L b (q i) ∧
      p i + jump N L b (q i) ≤ 2*i+t+1

private theorem rev {N : ℕ} {p : ℕ → ℕ} (h : Perm N p) :
    Perm N (fun i => N-1-p (N-1-i)) := by
  constructor
  · intro i hi
    omega
  · intro i hi j hj he
    have h1 := h.bound (N-1-i) (by omega)
    have h2 := h.bound (N-1-j) (by omega)
    have := h.one (N-1-i) (by omega) (N-1-j) (by omega) (by omega)
    omega

theorem almostMirror {N L b t : ℕ} (hb : b ≤ N) (ht : t < L)
    (h : Almost N L (N-b) (L-t-1)) : Almost N L b t := by
  obtain ⟨p,q,hp,hq,hs⟩ := h
  refine ⟨_,_,rev hp,rev hq,?_⟩
  intro i hi
  have hi' : N-1-i < N := by omega
  have h1 := hp.bound _ hi'
  have h2 := hq.bound _ hi'
  have h3 := hs _ hi'
  unfold jump at *
  split_ifs at * <;> omega

theorem almostExtend {N L b t D : ℕ} (hb : b ≤ N) (ht : D ≤ L) (ha : L-D ≤ N-b)
    (hd₀ : t ≤ D) (hd₁ : D ≤ t+1)
    (h : Almost (N-b) b (L-D) t) : Almost N L b t := by
  obtain ⟨p,q,hp,hq,hs⟩ := h
  let u := fun i => if i < N-b then jump (N-b) b (L-D) (q i) else i-(L-D)
  let v := fun i => if i < N-b then p i else i
  have hu : Perm N u := by
    constructor
    · intro i hi
      dsimp only [u,jump]
      split_ifs with hlt
      · have := hq.bound i hlt; omega
      · have := hq.bound i hlt; omega
      · omega
    · intro i hi j hj he
      by_cases h₁ : i < N-b
      · have hq₁ := hq.bound i h₁
        by_cases h₂ : j < N-b
        · have hq₂ := hq.bound j h₂
          apply hq.one i h₁ j h₂
          simp only [u,if_pos h₁,if_pos h₂,jump] at he
          split_ifs at he <;> omega
        · simp only [u,if_pos h₁,if_neg h₂,jump] at he
          split_ifs at he <;> omega
      · by_cases h₂ : j < N-b
        · have hq₂ := hq.bound j h₂
          simp only [u,if_neg h₁,if_pos h₂,jump] at he
          split_ifs at he <;> omega
        · simp only [u,if_neg h₁,if_neg h₂] at he
          omega
  have hv : Perm N v := by
    constructor
    · intro i hi
      dsimp only [v]
      split_ifs with hlt
      · have := hp.bound i hlt; omega
      · omega
    · intro i hi j hj he
      dsimp only [v] at he
      split_ifs at he with h₁ h₂ h₂
      · exact hp.one _ h₁ _ h₂ he
      · have := hp.bound _ h₁; omega
      · have := hp.bound _ h₂; omega
      · exact he
  refine ⟨u,v,hu,hv,?_⟩
  intro i hi
  by_cases hlt : i < N-b
  · have h₁ := hp.bound i hlt
    have h₂ := hs i hlt
    simp only [v,u,if_pos hlt]
    rw [show jump N L b (p i) = p i by simp [jump, Nat.not_le.mpr h₁]]
    omega
  · simp only [v,u,if_neg hlt,jump,if_pos (le_of_not_gt hlt)]
    omega


theorem twoBandRound (N L b t : ℕ) (hN : 0<N) (hL : L ≤ N) (hb : b ≤ N)
    (h0 : N*t ≤ b*L) (h1 : b*L ≤ N*(t+1)) : Almost N L b t := by
  induction N using Nat.strong_induction_on generalizing L b t with
  | h N ih =>
    have edge (s : ℕ) (hs : t ≤ s) (ht : s ≤ t+1) (he : b*L=N*s) :
        Almost N L b t := by
      obtain ⟨p,q,hp,hq,hu⟩ := twoBand N L b s hN hL hb he
      exact ⟨p,q,hp,hq,fun i hi => by have := hu i hi;omega⟩
    by_cases hl : b*L=N*t
    · exact edge _ le_rfl (by omega) hl
    by_cases hh : b*L=N*(t+1)
    · exact edge _ (by omega) le_rfl hh
    have half (B T : ℕ) (hB : 2*B ≤ N) (lo : N*T < B*L) (up : B*L < N*(T+1)) :
        Almost N L B T := by
      have hpos : 0 < B := by
        by_contra! h
        rw [show B=0 by omega,Nat.zero_mul] at lo
        omega
      have ht : T < L := by
        apply Nat.lt_of_mul_lt_mul_left
        exact lo.trans_le (Nat.mul_le_mul_right L (by omega : B ≤ N))
      have hs : L-T ≤ N-B := by
        by_contra! he
        have hk : T+1+(N-B) ≤ L := by omega
        have hw := Nat.mul_le_mul_left N hk
        have h₂ := Nat.mul_le_mul_left (N-B) hL
        rw [Nat.mul_add] at hw
        rw [Nat.sub_mul] at h₂
        rw [mul_comm N (N-B)] at hw
        omega
      by_cases test : B*L ≤ N*T+(N-B)
      · refine almostExtend (by omega) ht.le hs le_rfl (by omega) ?_
        refine ih (N-B) (by omega) _ _ _ (by omega) (by omega) hs ?_ ?_
        · rw [Nat.sub_mul,Nat.sub_mul,mul_comm L B,mul_comm T B]
          omega
        · rw [Nat.sub_mul,Nat.sub_mul,mul_comm L B,mul_comm T B,Nat.mul_add,Nat.mul_one,Nat.mul_add B,Nat.mul_one]
          omega
      · refine almostExtend (by omega) ht (by omega) (by omega) le_rfl ?_
        refine ih (N-B) (by omega) _ _ _ (by omega) (by omega) (by omega) ?_ ?_
        · rw [Nat.sub_mul,Nat.sub_mul,mul_comm L B,Nat.succ_mul T B,mul_comm T B]
          omega
        · rw [Nat.sub_mul,Nat.sub_mul,mul_comm L B,mul_comm (T+1) B]
          omega
    by_cases h : 2*b ≤ N
    · exact half b t h (by omega) (by omega)
    have ht : t < L := by
      apply Nat.lt_of_mul_lt_mul_left
      exact (show N*t < b*L by omega).trans_le (Nat.mul_le_mul_right L hb)
    have hm := Nat.mul_le_mul_left N (show t+1 ≤ L by omega)
    have hmb := Nat.mul_le_mul_right L hb
    refine almostMirror hb ht (half (N-b) (L-t-1) (by omega) ?_ ?_)
    · rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.sub_mul,Nat.mul_one]
      rw [Nat.mul_add,Nat.mul_one] at h1 hh hm
      omega
    · rw [show L-t-1+1=L-t by omega,Nat.mul_sub_left_distrib,Nat.sub_mul]
      omega

end DenewadePair
