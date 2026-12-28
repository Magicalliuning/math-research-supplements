import CrossSlope

namespace HalfRuns
namespace Cross

theorem rigidity {X t u s r b c : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) (hr : u<2*t) (hb : b≤1) (hc : c≤1) (hx : X%27=9) :
    b=1 ∧ c=1 ∧ Nat.Coprime t u ∧ 3*t<2*u := by
  have he := same_head h g ht hu hr hb hc
  subst c
  have hs := separate h g ht hu
  have hz := initial hx hb
  have hu' : ∀ i<t, slope X b (i+u)=slope X b i :=
    fun i hi => steady g (by omega) (by omega) (by omega) (by omega)
  have ht' : ∀ i<u, i≠t → i≠t+1 → slope X b (i+t)=slope X b i :=
    fun i hi => steady h ht (by omega)
  have h0 := ht' 0 (by omega) (by omega) (by omega)
  have h1 := ht' 1 (by omega) (by omega) (by omega)
  rw [zero_add] at h0
  rw [add_comm 1 t] at h1
  have h2 := jump h ht (Or.inl rfl : t=t ∨ t=t+1)
  have h3 := jump h ht (Or.inr rfl : t+1=t ∨ t+1=t+1)
  have h4 : b=1 := by
    by_contra hn
    have hd : ∀ i<u, slope X b (i+t)≤slope X b i := by
      intro i hi
      by_cases ha : i=t
      · subst i;omega
      by_cases ha' : i=t+1
      · subst i;omega
      exact (ht' i hi ha ha').le
    have eq := no_drift hu' (Or.inl hd) t (by omega)
    omega
  have cop := two_jumps hs hu' ht' (by omega)
  have h5 := gap h g ht hu
  refine ⟨h4,h4,cop,?_⟩
  by_contra! h6
  have hv := cop.gcd_eq_one
  have hd : u-t ∣ t := ⟨2,by omega⟩
  have hd' : u-t ∣ u := ⟨3,by omega⟩
  have h7 := Nat.dvd_gcd hd hd'
  rw [hv] at h7
  have h8 := Nat.eq_one_of_dvd_one h7
  omega

theorem strict_gap {X t u s r : ℕ} (ht : 3≤t) (hu : t<u) (hx : X%27=9)
    (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hr : Small u X r) :
    3*t<2*u ∧ u≠2*t ∧ (u<2*t → Nat.Coprime t u) := by
  obtain ⟨b,hb,h⟩ := law ht hx (fun i hi => hm i (by omega)) hs
  obtain ⟨c,hc,g⟩ := law (by omega) hx hm hr
  rcases lt_trichotomy u (2*t) with hl|hl|hl
  · obtain ⟨_,_,he,hg⟩ := rigidity h g ht hu hl hb hc hx
    exact ⟨hg,by omega,fun _ => he⟩
  · subst u
    exact False.elim (not_twice h g ht)
  · exact ⟨by omega,by omega,fun h' => by omega⟩

/-- A self-contained obstruction on a short-tail true window at two
different exponents. No order hypothesis enters. -/
theorem pair_first {L x y t u s r : ℕ} (hw : SFAWindow L x y)
    (hv : 3 ∣ x) (hn : ¬9 ∣ x) (ht : 3≤t) (hu : t<u) (hl : 3*u+1≤L)
    (hs : Small t (x^2) s) (hr : Small u (x^2) r)
    (hf : 2*u≤3*t ∨ (u≤2*t ∧ ¬Nat.Coprime t u)) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*u+1) (x^2) := by
  have hb : ¬MirrorDigits (3*u+1) (x^2) := by
    intro hm
    obtain ⟨ha,hb,hc⟩ := strict_gap ht hu (Grow.short_tail_square hv hn) hm hs hr
    rcases hf with h|h
    · omega
    · exact h.2 (hc (by omega))
  exact ⟨window_first hw (fun h => hb (fun i hi => h i (by omega))),hb⟩

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.rigidity
#print axioms HalfRuns.Cross.strict_gap
#print axioms HalfRuns.Cross.pair_first
