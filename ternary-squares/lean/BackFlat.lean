import BackShift

namespace HalfRuns
namespace Back
open Cross

def diff (z : ℕ → ℕ) (i : ℕ) := (z i+z (i+1))%2

theorem Shift.diff_step {t k p i : ℕ} {z : ℕ → ℕ}
    (f : Shift z k t p) (hi : i<t) :
    (diff z i+diff z (i+k))%2=(one 1 i+one 1 (i+1))%2 := by
  have he := f (i+1) (by omega)
  rw [show i+1+k=i+k+1 by omega] at he
  exact pair_mod (f i hi.le) he

theorem Period.diff_step {t s i : ℕ} {z : ℕ → ℕ}
    (g : Period z t s) (hi : i<t) : diff z (i+t)=diff z i := by
  have he := g (i+1) (by omega)
  rw [show i+1+t=i+t+1 by omega] at he
  have hh := pair_mod (g i hi.le) he
  unfold diff
  omega

theorem prime_steps {k t p s : ℕ} {z : ℕ → ℕ} (ht : 3≤t) (hk : k<t)
    (f : Shift z k t p) (g : Period z t s) (hz : diff z 1=1) : Nat.Coprime k t := by
  let d := Nat.gcd k t
  have h1 : d ∣ k := Nat.gcd_dvd_left _ _
  have h2 : d ∣ t := Nat.gcd_dvd_right _ _
  by_contra hn
  have hd : ¬d ∣ 1 := fun h => hn (Nat.eq_one_of_dvd_one h)
  let F (i : ℕ) := if d ∣ i then 0 else diff z i
  have hu : ∀ i<k, F (i+t)=F i := by
    intro i hi
    have h : d ∣ i+t ↔ d ∣ i := (Nat.dvd_add_iff_left h2).symm
    simp only [F,h,g.diff_step (show i<t by omega)]
  have hx : ∀ i<t, F (i+k)≤F i := by
    intro i hi
    have h : d ∣ i+k ↔ d ∣ i := (Nat.dvd_add_iff_left h1).symm
    simp only [F,h]
    split
    · exact le_rfl
    · rename_i h0
      by_cases he : i=1
      · rw [he,hz]
        unfold diff
        omega
      have hl : i≠0 := by rintro rfl;exact h0 (dvd_zero _)
      have hv := f.diff_step hi
      rw [one,if_neg he,one,if_neg (by omega)] at hv
      unfold diff at hv ⊢
      omega
  have h3 := no_drift hu (Or.inl hx) 1 (by omega)
  have h4 : ¬d ∣ 1+k := fun h => hd ((Nat.dvd_add_iff_left h1).mpr h)
  simp only [F,if_neg hd,if_neg h4] at h3
  have h5 := f.diff_step (show 1<t by omega)
  rw [h3,hz] at h5
  revert h5
  decide

theorem agree {k t p s p' s' : ℕ} {z w : ℕ → ℕ}
    (ht : 3≤t) (hk : k<t) (hk' : 0<k) (f : Shift z k t p) (g : Period z t s)
    (f' : Shift w k t p') (g' : Period w t s')
    (hz : diff z 1=1) (hw : diff w 1=1) (he : z 0%2=w 0%2) :
    ∀ i≤2*t, z i%2=w i%2 := by
  have hc := prime_steps ht hk f g hz
  let F (i : ℕ) := (diff z i+diff w i)%2
  have h1 : Uniform k t F := fun i hi =>
    xor_swap ((f.diff_step hi).trans (f'.diff_step hi).symm)
  have h2 : Uniform t k F := by
    intro i hi
    unfold F
    rw [g.diff_step (by omega),g'.diff_step (by omega)]
  have h3 := flat hk' (by omega) hc h1 h2
  have h4 := (h3 1 (by omega)).symm
  have h5 : ∀ i≤t, z i%2=w i%2 := by
    intro i hi
    induction i with
    | zero => exact he
    | succ i ih =>
      have hl := ih (by omega)
      have hv := (h3 i (by omega)).trans h4
      unfold F at hv
      rw [hz,hw] at hv
      unfold diff at hv
      omega
  intro i hi
  by_cases hl : i≤t
  · exact h5 i hl
  have h6 := g (i-t) (by omega)
  have h7 := g' (i-t) (by omega)
  rw [Nat.sub_add_cancel (by omega : t≤i)] at h6 h7
  have h8 := g 0 (by omega)
  have h9 := g' 0 (by omega)
  rw [zero_add] at h8 h9
  have h10 := h5 t le_rfl
  have h11 := h5 (i-t) (by omega)
  omega

end Back
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Back.Shift.diff_step
#print axioms HalfRuns.Back.Period.diff_step
#print axioms HalfRuns.Back.prime_steps
#print axioms HalfRuns.Back.agree
