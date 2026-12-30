import FactorRead

namespace HalfRuns
namespace Factor

theorem unit_choice {p a k : ℕ} (hp : p%3≠0) :
    3 ∣ a+4*p*k ↔ k%3=2*p*a%3 := by
  have hm : p%3 ≡ p [MOD 3] := Nat.mod_mod _ _
  have h1 := ((hm.mul_left 4).mul_right k).add_left a
  have h2 := (hm.mul_left 2).mul_right a
  change (a+4*(p%3)*k)%3=(a+4*p*k)%3 at h1
  change (2*(p%3)*a)%3=(2*p*a)%3 at h2
  rcases show p%3=1 ∨ p%3=2 by omega with h|h <;>
    rw [h] at h1 h2 <;> omega

theorem pref_root {p k R : ℕ} (hr : 0<R) (h3 : 3 ∣ R)
    (hp : R ∣ numer (p+R*k)) :
    R ∣ numer p ∧ (3*R ∣ numer (p+R*k) ↔ k%3=slope p R) := by
  have h1 : numer (p+R*k)=numer p+R*(4*p*k+2*R*k^2) := by unfold numer; ring
  rw [h1] at hp
  have hd : R ∣ numer p := (Nat.dvd_add_left (dvd_mul_right _ _)).mp hp
  have hunit : p%3≠0 := by
    have hn : 3 ∣ 2*p^2+1 := h3.trans hd
    intro h0
    have hh : 3 ∣ p^2 := (Nat.dvd_of_mod_eq_zero h0).trans (dvd_pow_self _ (by decide : 2≠0))
    omega
  have h2 : numer (p+R*k)=R*(numer p/R+4*p*k+2*R*k^2) := by
    rw [h1,add_assoc (numer p/R),mul_add R (numer p/R),Nat.mul_div_cancel' hd]
  have h4 : 3 ∣ 2*R*k^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
  rw [h2,mul_comm 3 R,mul_dvd_mul_iff_left hr.ne',Nat.dvd_add_left h4]
  exact ⟨hd,unit_choice hunit⟩

def excluded (v s p : ℕ) : ℕ :=
  if s=0 then 0
  else if s<v then (slope p (3^s)+1)%3
  else if s=v then slope p (3^s)
  else reject p (3^v) (3^(v+s))

theorem excluded_lt (v s p : ℕ) : excluded v s p < 3 := by
  unfold excluded
  split_ifs
  · decide
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact reject_lt _ _ _

structure Path (v m U : ℕ) : Prop where
  pos : 1≤v
  root : 3^v ∣ numer U
  higher : ¬ 3^(v+1) ∣ numer U
  test : ∀ s : ℕ, v<s → s<m → U/3^s%3 ≠ reject (lowPart U s) (3^v) (3^(v+s))

theorem Path.forced {v m U : ℕ} (h : Path v m U) {s : ℕ} (hs : 0<s) (hv : s<v) :
    U/3^s%3=slope (lowPart U s) (3^s) := by
  have h1 := (pow_dvd_pow 3 hv).trans h.root
  rw [pow_succ'] at h1
  let p := lowPart U s
  let k := U/3^s
  have he : p+3^s*k=U := Nat.mod_add_div _ _
  have hp : 3^s ∣ numer (p+3^s*k) := by rw [he]; exact (pow_dvd_pow 3 hv.le).trans h.root
  exact (pref_root (by positivity) (dvd_pow_self 3 hs.ne') hp).2.mp (by rw [he]; exact h1)

theorem Path.no_digit {v m U : ℕ} (h : Path v m U) {s : ℕ} (hs : s<m) :
    U/3^s%3 ≠ excluded v s (lowPart U s) := by
  by_cases h0 : s=0
  · subst s
    simp only [excluded,if_true,pow_zero,Nat.div_one]
    intro hz
    have hh : 3 ∣ 2*U^2+1 := (dvd_pow_self 3 (by have := h.pos; omega : v≠0)).trans h.root
    have hd : 3 ∣ U^2 := (Nat.dvd_of_mod_eq_zero hz).trans (dvd_pow_self _ (by decide : 2≠0))
    omega
  rw [excluded,if_neg h0]
  by_cases hv : s<v
  · rw [if_pos hv,h.forced (by omega) hv]
    omega
  rw [if_neg hv]
  by_cases he : s=v
  · subst s
    rw [if_pos rfl]
    let p := lowPart U v
    let k := U/3^v
    have hj : p+3^v*k=U := Nat.mod_add_div _ _
    have hp : 3^v ∣ numer (p+3^v*k) := by rw [hj]; exact h.root
    intro hd
    have hh := (pref_root (by positivity) (dvd_pow_self 3 (by have := h.pos; omega)) hp).2.mpr hd
    rw [hj,← pow_succ'] at hh
    exact h.higher hh
  · rw [if_neg he]
    exact h.test s (by omega) hs

theorem root_exact {L x y v u : ℕ} (hw : SFAWindow L x y) (hv : 1≤v)
    (hx : x=3^v*u) (h3 : ¬3 ∣ u) (hl : v<L) :
    3^v ∣ numer (y-x) ∧ ¬3^(v+1) ∣ numer (y-x) := by
  have he := window_identity hw
  rw [hx] at he
  let U := y-3^v*u
  have hd : 3^v ∣ 4*U*(3^v*u) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hp : 3^v ∣ numer U := by
    apply (Nat.dvd_add_left hd).mp
    rw [show numer U+4*U*(3^v*u)=3^L from he]
    exact pow_dvd_pow 3 hl.le
  have hu : ¬3 ∣ U := by
    have h1 : 3 ∣ 2*U^2+1 := (dvd_pow_self 3 (by omega : v≠0)).trans hp
    intro hz
    have h2 : 3 ∣ U^2 := hz.trans (dvd_pow_self _ (by decide : 2≠0))
    omega
  rw [hx]
  refine ⟨hp,?_⟩
  intro hbad
  have hmul : 3^(v+1) ∣ 4*U*(3^v*u) := by
    apply (Nat.dvd_add_right hbad).mp
    rw [show numer (y-3^v*u)+4*U*(3^v*u)=3^L from he]
    exact pow_dvd_pow 3 hl
  rw [pow_succ,show 4*U*(3^v*u)=3^v*(4*U*u) by ring,
    mul_dvd_mul_iff_left (by positivity : (3:ℕ)^v≠0)] at hmul
  exact (Nat.prime_three.dvd_mul.mp hmul).elim
    (fun h4 => (Nat.prime_three.dvd_mul.mp h4).elim (by decide) hu) h3

theorem window_path {L x y v u m : ℕ} (hw : SFAWindow L x y) (hv : 1≤v)
    (hx : x=3^v*u) (h3 : ¬3 ∣ u) (hm : MirrorDigits L (x^2))
    (h1 : 0<m) (hl : v+m≤L) : Path v m (y-x) := by
  obtain ⟨hr,he⟩ := root_exact hw hv hx h3 (by omega)
  refine ⟨hv,hr,he,?_⟩
  intro s hs ht hf
  have h2 := (bad_digit hw hv hx h3 hs (by omega)).mpr hf
  have := mirror_iff.mp hm (v+s) (by omega)
  omega

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.unit_choice
#print axioms HalfRuns.Factor.pref_root
#print axioms HalfRuns.Factor.excluded_lt
#print axioms HalfRuns.Factor.Path.forced
#print axioms HalfRuns.Factor.Path.no_digit
#print axioms HalfRuns.Factor.root_exact
#print axioms HalfRuns.Factor.window_path
