import RadicalCut

namespace RadicalCut
open OAI.NumberTheory.ABC ChordABC

def Signed (A B k q z : ℕ) : Prop :=
  3^k*A+B=q*z^2 ∨ q*z^2+B=3^k*A

/-- The same threshold handles every position, orientation and multiplier. -/
def Control (m L : ℕ) : Prop :=
  ∀ A B s r q z : ℕ, 0<A → 0<B → B≤3^s → s≤L → 0<q → q≤3^L →
    0<z → z^2<3^L → Signed A B (s+r) q z →
    (9*3^r*A)^m < 3^L * radical (A*q*z)^m

theorem ac_rad {a c A k q z : ℕ} (ha : 0<A) (hq : 0<q) (hz : 0<z)
    (he : a*c=3^k*A*(q*z^2)) :
    radical (a*c) ≤ 3*radical (A*q*z) := by
  let w := A*q*z
  have hw : 0<w := by unfold w; positivity
  have hd : w*z ∣ w^2 := by
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_left z _)
  have hp : radical (w*z) ≤ radical w :=
    (monotone hd (by positivity)).trans (radical_pow_le _)
  have ht : radical (3^k) ≤ 3 :=
    (radical_pow_le k).trans_eq (radical_prime Nat.prime_three)
  rw [he,show 3^k*A*(q*z^2)=3^k*(w*z) by unfold w;ring]
  exact (radical_mul_le (by positivity) (by positivity)).trans (Nat.mul_le_mul ht hp)

theorem all_cuts (m : ℕ) (hm : 0<m) : ∃ L₀ : ℕ, ∀ L>L₀, Control m L := by
  obtain ⟨C,hC⟩ := primitive_bound m hm
  refine ⟨C,?_⟩
  intro L hL A B s r q z ha hb hB hs hq hQ hz hZ h
  have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs
  have h1 := Nat.mul_le_mul hQ hZ.le
  have h2 : q*z^2+B ≤ 2*(3^L)^2 := by
    have := Nat.pow_le_pow_right (show 0<(3:ℕ)^L by positivity) (by decide : 1≤2)
    rw [pow_one] at this
    linarith
  have hp : ∃ a c, 0<a ∧ a+B=c ∧ c≤2*(3^L)^2 ∧ 3^(s+r)*A≤c ∧ a*c=3^(s+r)*A*(q*z^2) := by
    rcases h with he|he
    · exact ⟨3^(s+r)*A,q*z^2,by positivity,he,by omega,by omega,rfl⟩
    · exact ⟨q*z^2,3^(s+r)*A,by positivity,he,by omega,by omega,mul_comm _ _⟩
  obtain ⟨a,c,hp,he,hc,h1,h2⟩ := hp
  have ha' := ac_rad ha hq hz h2
  have hf := hC L a B c hL hp hb he hc
  have ht' : 3*3^s*(9*3^r*A) ≤ 27*c := by rw [pow_add] at h1; linarith only [h1]
  have hu : B * radical (a*c) ≤ 3*3^s*radical (A*q*z) := by
    linarith only [Nat.mul_le_mul hB ha']
  have hlt := (Nat.pow_le_pow_left ht' m).trans_lt (hf.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu m)))
  rw [mul_pow (3*3^s),mul_pow (3*3^s) (radical _),mul_left_comm (3^L)] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

end RadicalCut
