import FactorCore

namespace HalfRuns
namespace Factor

theorem get_slope {p q u : ℕ} (hp : p^2%3=1)
    (hs : (numer p/q+4*p*u)%3=0) : slope p q = u%3 := by
  have hm : 3 ∣ 2*p*(numer p/q+4*p*u) :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hs) _
  rw [show 2*p*(numer p/q+4*p*u)=2*p*(numer p/q)+8*p^2*u by ring] at hm
  have h1 : 8*p^2*u ≡ 8*u [MOD 3] := by
    have h2 : p^2 ≡ 1 [MOD 3] := hp
    simpa using (h2.mul_left 8).mul_right u
  change (8*p^2*u)%3=(8*u)%3 at h1
  unfold slope
  omega

theorem trit {p q R u k N : ℕ} (hq : 3 ∣ q) (hr : 3*q ∣ R)
    (hn : 3*R ∣ N) (hm : ∃ i : ℕ,q*R=3^i)
    (he : 2*(p+R*k)^2+1+4*(p+R*k)*(q*u)=N) :
    slope p q = u%3 ∧ (q*u)^2/(q*R)%3=digit p q (q*R) (k%3) := by
  obtain ⟨hh,h1,h2⟩ := factor_polynomial hq hr hn he
  have h3 : 3 ∣ 2*p^2+1 := hq.trans h1
  have h4 : p^2%3=1 := by omega
  have h5 : mult p%3=1 := by unfold mult; omega
  have hs := get_slope h4 h2
  obtain ⟨i,hi⟩ := hm
  have hp : 0<q*R := by rw [hi]; positivity
  have hv : (mult p)^(q*R) ≡ 1 [MOD 3*(q*R)] := by rw [hi]; exact inverse_lift h5 i
  have hd := read_mod hp (invert hp hv hh)
  refine ⟨hs,?_⟩
  rw [digit,hs,hd]
  have ha : u%3 ≡ u [MOD 3] := Nat.mod_mod _ _
  have hb : k%3 ≡ k [MOD 3] := Nat.mod_mod _ _
  exact ((ha.mul hb).add_left _).symm

theorem window_identity {L x y : ℕ} (hw : SFAWindow L x y) :
    2*(y-x)^2+1+4*(y-x)*x=3^L := by
  have hh := hw.1
  have ht : 0 < 3^L := by positivity
  have hy : x≤y := by
    by_contra! ha
    have := Nat.pow_lt_pow_left ha (by decide : 2≠0)
    omega
  have he := Nat.sub_add_cancel hy
  calc
    _ = 2*((y-x)+x)^2+1-2*x^2 := by
      rw [show 2*((y-x)+x)^2+1=2*(y-x)^2+1+4*(y-x)*x+2*x^2 by ring,
        Nat.add_sub_cancel]
    _ = _ := by rw [he,hh,Nat.add_sub_cancel_left]

theorem affine {L x y v u s : ℕ} (hw : SFAWindow L x y) (hv : 1≤v)
    (hx : x=3^v*u) (hs : v<s) (hl : s<L) :
    slope (lowPart (y-x) s) (3^v) = u%3 ∧
    x^2/3^(v+s)%3 = read (y-x) v s := by
  let p := lowPart (y-x) s
  let k := (y-x)/3^s
  have he : p+3^s*k=y-x := Nat.mod_add_div _ _
  have hq : 3 ∣ 3^v := dvd_pow_self 3 (by omega)
  have hr : 3*3^v ∣ 3^s := by rw [← pow_succ']; exact pow_dvd_pow 3 hs
  have hn : 3*3^s ∣ 3^L := by rw [← pow_succ']; exact pow_dvd_pow 3 hl
  have hp : 2*(p+3^s*k)^2+1+4*(p+3^s*k)*(3^v*u)=3^L := by
    rw [he,← hx]
    exact window_identity hw
  have ht := trit hq hr hn ⟨v+s,(pow_add _ _ _).symm⟩ hp
  rw [← hx,← pow_add] at ht
  exact ht

def reject (p q M : ℕ) : ℕ := slope p q*(2-(base p M/M)%3)%3

theorem reject_lt (p q M : ℕ) : reject p q M < 3 := Nat.mod_lt _ (by decide)

theorem reject_iff {p q M d : ℕ} (hu : slope p q=1 ∨ slope p q=2) :
    digit p q M d=2 ↔ d%3=reject p q M := by
  unfold digit reject
  rcases hu with hu|hu <;> rw [hu] <;> omega

theorem bad_digit {L x y v u s : ℕ} (hw : SFAWindow L x y)
    (hv : 1≤v) (hx : x=3^v*u) (h3 : ¬3 ∣ u) (hs : v<s) (hl : s<L) :
    x^2/3^(v+s)%3=2 ↔
      (y-x)/3^s%3=reject (lowPart (y-x) s) (3^v) (3^(v+s)) := by
  obtain ⟨h1,h2⟩ := affine hw hv hx hs hl
  rw [h2,read,reject_iff (by omega),Nat.mod_mod]

theorem bottom_legal {v u i : ℕ} (h3 : ¬ 3 ∣ u) (hi : i≤2*v) :
    (3^v*u)^2/3^i%3≤1 := by
  rw [mul_pow,← pow_mul,mul_comm v 2]
  rcases hi.eq_or_lt with he|he
  · rw [he,Nat.mul_div_cancel_left _ (by positivity),Nat.pow_mod]
    have : u%3=1 ∨ u%3=2 := by omega
    rcases this with h|h <;> rw [h]
  · have hd : 3^i*3 ∣ 3^(2*v)*u^2 := by
      rw [← pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 he) _
    obtain ⟨t,ht⟩ := hd
    rw [ht,mul_assoc,Nat.mul_div_cancel_left _ (by positivity),Nat.mul_mod_right]
    omega

/-- Non-recursive forbidden trit for every lowPart of the genuine factor. -/
theorem first_iff {L x y v u : ℕ} (hw : SFAWindow L x y)
    (hv : 1≤v) (hx : x=3^v*u) (h3 : ¬3 ∣ u) :
    SFAFirst L (x^2) ↔ ∃ s : ℕ, v<s ∧ v+s+1<L ∧
      (y-x)/3^s%3=reject (lowPart (y-x) s) (3^v) (3^(v+s)) := by
  constructor
  · rintro ⟨i,_,hi,h2,_⟩
    have hi' : 2*v<i := by
      by_contra! hh
      have := bottom_legal h3 hh
      rw [hx] at h2
      omega
    refine ⟨i-v,by omega,by omega,(bad_digit hw hv hx h3 (by omega) (by omega)).mp ?_⟩
    rwa [show v+(i-v)=i by omega]
  · rintro ⟨s,hs,hl,he⟩
    have h2 := (bad_digit hw hv hx h3 hs (by omega)).mpr he
    apply window_first hw
    intro hm
    have := mirror_iff.mp hm (v+s) (by omega)
    omega

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.get_slope
#print axioms HalfRuns.Factor.trit
#print axioms HalfRuns.Factor.window_identity
#print axioms HalfRuns.Factor.affine
#print axioms HalfRuns.Factor.reject_lt
#print axioms HalfRuns.Factor.reject_iff
#print axioms HalfRuns.Factor.bad_digit
#print axioms HalfRuns.Factor.bottom_legal
#print axioms HalfRuns.Factor.first_iff
