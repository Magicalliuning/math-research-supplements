import Returns
import Mathlib.Data.Nat.Digits.Lemmas

namespace ChordABC

/-- Signed coordinates are allowed in Window. This application uses nonnegative
roots of actual ternary words, with the units trit at the head of the list. -/
theorem of_word {W : List ℕ} {x y : ℕ} (hb : ∀ d∈W, d≤1) (hy : 0<y)
    (ha : Nat.ofDigits 3 W=x^2) (hs : Nat.ofDigits 3 (W.map (·+1))=y^2) :
    Window W.length x y := by
  have aux (v : List ℕ) (h : ∀ d∈v,d≤1) :
      2*Nat.ofDigits 3 (v.map (·+1))+1=2*Nat.ofDigits 3 v+3^v.length ∧
      Nat.ofDigits 3 (v.map (·+1)) < 3^v.length := by
    induction v with
    | nil => simp [Nat.ofDigits]
    | cons d v ih =>
      have hd := h d (by simp)
      obtain ⟨he,ht⟩ := ih (fun e he => h e (by simp [he]))
      rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      constructor <;> omega
  obtain ⟨h1,h2⟩ := aux W hb
  rw [ha,hs] at h1
  rw [hs] at h2
  exact ⟨by omega,by exact_mod_cast h2,by exact_mod_cast h1⟩

theorem word_unique (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ W V : List ℕ, ∀ k v x y z w : ℕ, C<W.length → V.length=W.length →
    (m+2)*W.length ≤ 3*k*(m+1) →
    (∀ d∈W, d≤1) → (∀ d∈V, d≤1) → 0<y → 0<w →
    Nat.ofDigits 3 W=x^2 → Nat.ofDigits 3 (W.map (·+1))=y^2 →
    Nat.ofDigits 3 V=z^2 → Nat.ofDigits 3 (V.map (·+1))=w^2 →
    ¬3^(v+1)∣x → Nat.ofDigits 3 W ≡ Nat.ofDigits 3 V [MOD 3^(v+k)] →
    x=z ∧ y=w := by
  obtain ⟨C,hC⟩ := square_suffix m hm
  refine ⟨C,?_⟩
  intro W V k v x y z w hl hv hk hW hV hy hw ha hs hb ht hh hc
  have hz := of_word hV hw hb ht
  rw [hv] at hz
  rw [ha,hb,Nat.modEq_iff_dvd] at hc
  have hu : (3:ℤ)^(v+k)∣(x:ℤ)^2-(z:ℤ)^2 := by
    push_cast at hc
    rwa [←dvd_neg,neg_sub]
  obtain ⟨h1,h2⟩ := hC W.length k v _ _ _ _ hl hk (of_word hW hy ha hs) hz
    (by exact_mod_cast hh) hu
  constructor
  · have : x^2=z^2 := by exact_mod_cast h1
    nlinarith
  · omega

end ChordABC
