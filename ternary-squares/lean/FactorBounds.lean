import FactorRead

namespace HalfRuns
namespace Factor

theorem positive_gap {L x y : ℕ} (hl : 1≤L) (hw : SFAWindow L x y) :
    0<y-x ∧ y=x+(y-x) ∧ 3 ∣ x ∧ ¬3 ∣ y-x := by
  have he := window_identity hw
  have hp : 3≤3^L := Nat.pow_le_pow_right (by decide : 0<3) hl
  have hu : 0<y-x := by
    by_contra! hn
    rw [show y-x=0 by omega] at he
    norm_num at he
    omega
  have hx : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow
    ((by decide : 3 ∣ 9).trans (window_bottom hl hw))
  refine ⟨hu,by omega,hx,?_⟩
  intro hd
  have h3 := dvd_pow_self 3 (by omega : L≠0)
  have h4 : 3 ∣ (y-x)^2 := hd.trans (dvd_pow_self _ (by decide : 2≠0))
  have h5 : 3 ∣ 4*(y-x)*x := dvd_mul_of_dvd_right hx _
  omega

theorem gap_ratio {L x y : ℕ} (hl : 5≤L) (hw : SFAWindow L x y) :
    2*x<5*(y-x) ∧ 5*(y-x)<3*x := by
  obtain ⟨he,ha,hb⟩ := hw
  have hp : 243≤3^L := Nat.pow_le_pow_right (by decide : 0<3) hl
  have h1 : 7*x<5*y := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith only [he,ha,hp,hh]
  have h2 : 5*y<8*x := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith only [he,hb,hp,hh]
  omega

theorem gap_parity {L x y b c : ℕ} (h1 : SFAWindow L x y) (h2 : SFAWindow L b c) :
    (y-x)%2=(c-b)%2 := by
  have ht (u : ℕ) : u^2%2=u%2 := by
    rw [Nat.pow_mod]
    have h : u%2=0 ∨ u%2=1 := by omega
    rcases h with h|h <;> rw [h]
  have ha := window_identity h1
  have hb := window_identity h2
  rw [mul_assoc] at ha hb
  have hc := ht (y-x)
  have hd := ht (c-b)
  omega

theorem y_odd {j x y : ℕ} (hw : SFAWindow (2*j+1) x y) : y%2=1 := by
  have ht (u : ℕ) : u^2%4=u%2 := by
    rw [Nat.pow_mod]
    have h : u%4<4 := Nat.mod_lt _ (by decide)
    rw [← Nat.mod_mod_of_dvd u (by decide : 2 ∣ 4)]
    interval_cases u%4 <;> decide
  have hp : 3^(2*j+1)%8=3 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have ha := hw.1
  have hb := ht x
  have hc := ht y
  omega

theorem y_bounds {m L x y : ℕ} (hm : 0<m)
    (hl : L=2*(m+4) ∨ L=2*(m+4)+1) (hw : SFAWindow L x y) :
    (L=2*(m+4) ∧ 72*3^m<y ∧ y<81*3^m) ∨
    (L=2*(m+4)+1 ∧ 126*3^m<y ∧ y<141*3^m ∧ y%2=1) := by
  have hp : 3≤3^m := Nat.pow_le_pow_right (by decide : 0<3) hm
  have hp2 : 9≤(3^m)^2 := Nat.pow_le_pow_left hp 2
  have he := hw.1
  have ha := hw.2.1
  have hb := hw.2.2
  have hz : (3:ℕ)^(2*(m+4))=6561*(3^m)^2 := by
    rw [mul_comm 2 (m+4),pow_mul,pow_add]
    ring
  rcases hl with h|h
  · left
    rw [h,hz] at he ha hb
    refine ⟨h,?_,?_⟩
    · by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      nlinarith only [this,hp2,he,hb]
    · by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      nlinarith only [this,hp2,he,ha]
  · right
    have hz' : (3:ℕ)^L=19683*(3^m)^2 := by rw [h,pow_succ,hz]; ring
    rw [hz'] at he ha hb
    refine ⟨h,?_,?_,y_odd (j:=m+4) (x:=x) (h ▸ hw)⟩
    · by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      nlinarith only [this,hp2,he,hb]
    · by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      nlinarith only [this,hp2,he,ha]

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.positive_gap
#print axioms HalfRuns.Factor.gap_ratio
#print axioms HalfRuns.Factor.gap_parity
#print axioms HalfRuns.Factor.y_odd
#print axioms HalfRuns.Factor.y_bounds
