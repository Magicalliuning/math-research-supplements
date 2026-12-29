import Crossings
import OMAReductions.R_oeis_a301743_R1

/-!
# No finite set of significant parts can support a valid stream

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Problem source: https://oeis.org/A301743.
-/

namespace Sum301.Crossings
open OMA.S_oeis_a301743

theorem prefix_value {x : ℕ} (hx : 0 < x) {w l : List ℕ}
    (hw : w ≠ []) (he : D x = w ++ l) :
    0 < V w ∧ V w < 10^w.length := by
  have valid : ∀ t ∈ w.reverse, t < 10 := by
    intro t ht
    have hm : t ∈ D x := by rw [he]; exact List.mem_append_left _ (List.mem_reverse.mp ht)
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [D] using hm : t ∈ Nat.digits 10 x)
  have hb := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) valid
  rw [List.length_reverse] at hb
  refine ⟨?_,hb⟩
  have hn : Nat.digits 10 (V w) = w.reverse := by
    unfold V
    apply Nat.digits_ofDigits 10 (by decide) _ valid
    intro h
    rw [List.getLast_eq_head_reverse h]
    obtain ⟨d,t,hd,hne⟩ := starts hx
    rw [he] at hd
    cases w with
    | nil => contradiction
    | cons x xs =>
      have := (List.cons.inj hd).1
      simpa [this] using hne
  by_contra! hz
  rw [show V w = 0 by omega,Nat.digits_zero] at hn
  exact hw (List.reverse_eq_nil_iff.mp hn.symm)

theorem inside_core {x t : ℕ} (hp : 0 < x) {w v : List ℕ} {d : ℕ}
    (hd : d ≠ 0) (he : D (10^t*x) = w ++ d::v) :
    w.length < (D x).length := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (k:=t) (n:=0) (by decide) hp
  simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at h
  have eq : D x ++ List.replicate t 0 = w ++ d::v := by
    unfold D at he ⊢
    rw [←h,List.reverse_append,List.reverse_replicate] at he
    exact he
  have hw : w <+: D (10^t*x) := ⟨_,he.symm⟩
  have hx : D x <+: D (10^t*x) := ⟨List.replicate t 0,eq.trans he.symm⟩
  have no : ¬ D x <+: w := by
    rintro ⟨u,hu⟩
    rw [←hu,List.append_assoc] at eq
    have hv := List.append_cancel_left eq
    have hm : d ∈ List.replicate t 0 := by rw [hv];simp
    exact hd (List.mem_replicate.mp hm).2
  rcases List.prefix_or_prefix_of_prefix hw hx with h|h
  · exact h.length_le.lt_of_ne (fun hn => no (by rw [h.eq_of_length hn]))
  · contradiction

/-- For arbitrary N and B some later term cannot be obtained from any
number below B just by appending zeroes. This uses validity alone. -/
theorem unbounded_parts {a : ℕ → ℕ} (ha : Valid a) (N B : ℕ) :
    ∃ i ≥ N, ∀ x t : ℕ, a i = 10^t*x → B ≤ x := by
  by_contra! h
  have vanish : Vanishes a := by
    intro k
    obtain ⟨M,hM⟩ := late_large ha.2.1 (10^k*B)
    refine ⟨N+M,?_⟩
    intro i hi
    obtain ⟨x,t,he,hlt⟩ := h i (by omega)
    have ht : k ≤ t := by
      by_contra! htk
      have lb := hM i (by omega)
      rw [he] at lb
      exact lb.not_gt (lt_of_le_of_lt
        (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 10) htk.le))
        (Nat.mul_lt_mul_of_pos_left hlt (by positivity)))
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) x
  obtain ⟨i,hi,j,hj,w,d,v,hd,hw,dv,_,he⟩ := deep_cuts ha vanish N B
  have hp := prefix_value (ha.1 j) hw he
  obtain ⟨x,t,hx,hlt⟩ := h j (by omega)
  have px : 0 < x := by
    have := ha.1 j
    by_contra! hz
    rw [hx,show x=0 by omega,Nat.mul_zero] at this
    omega
  rw [hx] at he
  have len : (D x).length ≤ B := by
    simp only [D,List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr
      (hlt.trans (Nat.lt_pow_self (by decide)))
  have hwB := (inside_core px hd he).le.trans len
  exact hp.2.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) hwB).trans
    (Nat.le_of_dvd hp.1 dv))

theorem greedy_unbounded_parts {a : ℕ → ℕ} (ha : IsLexEarliest a) (N B : ℕ) :
    ∃ i ≥ N, ∀ x t : ℕ, a i = 10^t*x → B ≤ x :=
  unbounded_parts (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 N B

end Sum301.Crossings
