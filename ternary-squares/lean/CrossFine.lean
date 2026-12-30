import TernaryWindow

namespace HalfRuns
namespace Cross

def Uniform (t u : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i<u, f (i+t)=f i

def Flat (t u : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i<t+u, f i=f 0

theorem flat_step {t u : ℕ} {f : ℕ → ℕ}
    (ht : 0<t) (hu : t<u) (hg : Nat.Coprime t u) (h : Uniform t u f) (g : Uniform u t f)
    (ih : ∀ a b : ℕ, a+b<t+u → 0<a → 0<b → Nat.Coprime a b →
      Uniform a b f → Uniform b a f → Flat a b f) : Flat t u f := by
  have hc : Nat.Coprime t (u-t) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd := Nat.gcd_dvd_left t (u-t)
    have he := Nat.gcd_dvd_right t (u-t)
    have hh : Nat.gcd t (u-t) ∣ u := by
      simpa only [Nat.add_sub_of_le hu.le] using dvd_add hd he
    have hv := Nat.dvd_gcd hd hh
    rw [hg.gcd_eq_one] at hv
    exact Nat.eq_one_of_dvd_one hv
  have hh : Uniform (u-t) t f := by
    intro i hi
    have h1 := h (i+(u-t)) (by omega)
    rw [show i+(u-t)+t=i+u by omega,g i hi] at h1
    exact h1.symm
  have hs := ih t (u-t) (by omega) ht (by omega) hc
    (fun i hi => h i (by omega)) hh
  intro i hi
  by_cases hi' : i<u
  · exact hs i (by omega)
  have h1 := h (i-t) (by omega)
  rw [Nat.sub_add_cancel (by omega : t≤i)] at h1
  exact h1.trans (hs _ (by omega))

/-- Euclidean descent for two periods on the first t+u positions. -/
theorem flat {t u : ℕ} {f : ℕ → ℕ} (ht : 0<t) (hu : 0<u)
    (hg : Nat.Coprime t u) (h : Uniform t u f) (g : Uniform u t f) : Flat t u f := by
  suffices hh : ∀ n a b : ℕ, a+b=n → 0<a → 0<b → Nat.Coprime a b →
      Uniform a b f → Uniform b a f → Flat a b f by
    exact hh (t+u) t u rfl ht hu hg h g
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b he ha hb hc h' g'
    rcases lt_trichotomy a b with hl|hl|hl
    · exact flat_step ha hl hc h' g' (fun i j hij => ih (i+j) (by omega) i j rfl)
    · subst b
      have h1 := hc.gcd_eq_one
      rw [Nat.gcd_self] at h1
      subst a
      intro i hi
      interval_cases i
      · rfl
      · exact h' 0 (by decide)
    · have h1 := flat_step hb hl hc.symm g' h'
        (fun i j hij => ih (i+j) (by omega) i j rfl)
      intro i hi
      exact h1 i (by omega)

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.flat_step
#print axioms HalfRuns.Cross.flat
