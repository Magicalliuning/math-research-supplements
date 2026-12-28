import TernaryWindow

namespace HalfRuns
namespace Cross

def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mass f n+f n

theorem mass_add (f : ℕ → ℕ) (t u : ℕ) :
    mass f (u+t)=mass f t+mass (fun i => f (i+t)) u := by
  induction u with
  | zero => simp [mass]
  | succ u ih =>
    rw [show u+1+t=u+t+1 by omega,mass,mass,ih]
    omega

theorem mass_same {f g : ℕ → ℕ} {t : ℕ} (h : ∀ i<t, f i=g i) : mass f t=mass g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mass,mass,ih (fun i hi => h i (by omega)),h t (by omega)]

theorem mass_mono {f g : ℕ → ℕ} {t : ℕ} (h : ∀ i<t, f i≤g i) :
    mass f t≤mass g t ∧ (mass f t=mass g t → ∀ i<t, f i=g i) := by
  induction t with
  | zero => exact ⟨le_rfl,fun _ i hi => by omega⟩
  | succ t ih =>
    obtain ⟨hh,he⟩ := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [mass,mass]
    refine ⟨by omega,fun hv i hi => ?_⟩
    rcases lt_or_eq_of_le (show i≤t by omega) with h'|h'
    · exact he (by omega) i h'
    · subst i;omega

theorem mass_equal {f : ℕ → ℕ} {t u : ℕ} (h : ∀ i<t, f (i+u)=f i) :
    mass (fun i => f (i+t)) u=mass f u := by
  have hv := mass_add f t u
  have hw := mass_add f u t
  have he : mass (fun i => f (i+u)) t=mass f t := mass_same h
  rw [add_comm t u,he] at hw
  omega

theorem no_drift {f : ℕ → ℕ} {t u : ℕ} (h : ∀ i<t, f (i+u)=f i)
    (hh : (∀ i<u, f (i+t)≤f i) ∨ (∀ i<u, f i≤f (i+t))) :
    ∀ i<u, f (i+t)=f i := by
  have he := mass_equal h
  rcases hh with h1|h1
  · exact (mass_mono (f:=fun i => f (i+t)) (g:=f) h1).2 he
  · exact fun i hi => ((mass_mono (f:=f) (g:=fun i => f (i+t)) h1).2 he.symm i hi).symm

/-- If a finite function has just two jumps in the comparison under t,
they cannot lie in distinct residue classes of a common divisor. -/
theorem two_jumps {f : ℕ → ℕ} {t u : ℕ} (hu : t+2≤u)
    (h : ∀ i<t, f (i+u)=f i)
    (e : ∀ i<u, i≠t → i≠t+1 → f (i+t)=f i)
    (a : f t<f (t+t)) : Nat.Coprime t u := by
  let d := Nat.gcd t u
  have ht : d ∣ t := Nat.gcd_dvd_left _ _
  have hv : d ∣ u := Nat.gcd_dvd_right _ _
  by_contra hn
  have nd : ¬d ∣ t+1 := by
    intro hw
    have h1 : d ∣ 1 := (Nat.dvd_add_iff_right ht).mpr hw
    exact hn (Nat.eq_one_of_dvd_one h1)
  let g (i : ℕ) := if d ∣ i then f i else 0
  have h1 : ∀ i<t, g (i+u)=g i := by
    intro i hi
    unfold g
    have he : d ∣ i+u ↔ d ∣ i := (Nat.dvd_add_iff_left hv).symm
    simp only [he,h i hi]
  have h2 : ∀ i<u, g i≤g (i+t) := by
    intro i hi
    unfold g
    have he : d ∣ i+t ↔ d ∣ i := (Nat.dvd_add_iff_left ht).symm
    simp only [he]
    split
    · rename_i hd
      by_cases hh : i=t
      · subst i;exact a.le
      have hh' : i≠t+1 := by rintro rfl;exact nd hd
      exact (e i hi hh hh').symm.le
    · exact le_rfl
  have he := no_drift h1 (Or.inr h2) t (by omega)
  unfold g at he
  rw [if_pos (dvd_add ht ht),if_pos ht] at he
  omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.mass_add
#print axioms HalfRuns.Cross.mass_same
#print axioms HalfRuns.Cross.mass_mono
#print axioms HalfRuns.Cross.mass_equal
#print axioms HalfRuns.Cross.no_drift
#print axioms HalfRuns.Cross.two_jumps
