import SignSquare
import ShortBranch
import TowerSites

namespace HalfRuns
namespace Sharp

/-- On an even block length, the first small square interval is
entirely excluded in either direction when the low square begins in 100. -/
theorem even_no_small_square {t X d : ℕ} (ht : 3≤t) (he : 2 ∣ t)
    (hx : 9 ∣ X) (hn : ¬27 ∣ X) (hm : MirrorDigits (3*t+1) X) (hd : d^2<2*(3^t)^2)
    (h : (3^t-1)^2*X ≡ d^2 [MOD 3^(3*t+1)] ∨
         (3^t+1)^2*X ≡ d^2 [MOD 3^(3*t+1)]) : False := by
  have h1 := nine_mod (by omega) he
  rcases h with h|h
  · have h8 : (8:ℤ) ∣ (3:ℤ)^t-1 := by
      have h8' : 8 ∣ 3^t-1 := by omega
      have h2 : 1≤3^t := Nat.succ_le_of_lt (by positivity)
      have h3 := Int.natCast_dvd_natCast.mpr h8'
      rw [Nat.cast_sub h2] at h3
      exact_mod_cast h3
    rcases minus_three ht hx hn hm h hd with hv|hv
    · exact no_square_mod_eight (Or.inl (by rw [← Nat.cast_pow];exact h8.trans hv) : (8:ℤ) ∣ (d:ℤ)^2-3 ∨ (8:ℤ) ∣ (d:ℤ)^2+3)
    · exact no_square_mod_eight (Or.inr (by rw [← Nat.cast_pow];exact h8.trans hv) : (8:ℤ) ∣ (d:ℤ)^2-3 ∨ (8:ℤ) ∣ (d:ℤ)^2+3)
  · let M := (3^t+1)/2
    have hM : 2*M=3^t+1 := by dsimp [M];omega
    have h5 : M%12=5 := by dsimp [M];omega
    have h2 := plus_three ht hx hn hm h hd hM
    rw [Nat.cast_pow] at h2
    exact no_square_five_twelve h5 h2

theorem even_square_first {L x y t d : ℕ} (hw : SFAWindow L x y)
    (ht : 3≤t) (he : 2 ∣ t) (hl : 3*t+1≤L) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hd : d^2<2*(3^t)^2)
    (h : (3^t-1)^2*x^2 ≡ d^2 [MOD 3^(3*t+1)] ∨
         (3^t+1)^2*x^2 ≡ d^2 [MOD 3^(3*t+1)]) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*t+1) (x^2) := by
  have h9 : x^2%27=9 := Grow.short_tail_square hx hn
  have hbad : ¬MirrorDigits (3*t+1) (x^2) :=
    fun hm => even_no_small_square ht he (by omega) (by omega) hm hd h
  exact ⟨window_first hw (fun hm => hbad (fun j hj => hm j (by omega))),hbad⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.even_no_small_square
#print axioms HalfRuns.Sharp.even_square_first
