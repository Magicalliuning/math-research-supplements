import TerminalSplit

namespace HalfRuns
namespace Terminal

/-- A numerical requirement on M alone. -/
def Split (T A : ℕ) : Prop :=
  ∃ d e : ℕ, phi T=d*e ∧ d.Coprime e ∧
    1<d ∧ 1<e ∧ d<A*(T+1) ∧ e<2*A*(T+1)

theorem interval {x T A : ℕ} (ht : 27≤T) (he : A^2=3*T)
    (hx : 2*x^2<3*T^3) : x<A*(T+1) ∧ 2*A*(T+1)<phi T := by
  have hw : (A*(T+1))^2=3*T^3+6*T^2+3*T := by rw [mul_pow,he];ring
  have h1 : 2*A≤T := by
    by_contra! hn
    have h2 := Nat.pow_le_pow_left hn.le 2
    rw [mul_pow,he] at h2
    have h3 := Nat.mul_le_mul_right T ht
    rw [← pow_two] at h3
    omega
  have h2 := Nat.mul_le_mul_right (T+1) h1
  rw [mul_add T T 1,← pow_two,mul_one] at h2
  constructor
  · by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  · unfold phi;omega

theorem split_of_square {x T A : ℕ} (ht : 27≤T) (he : A^2=3*T) (ho : T%12=3)
    (hp : 0<x) (hx : 2*x^2<3*T^3) (h : x^2 ≡ 3*T^2 [MOD phi T]) : Split T A := by
  let W := A*(T+1)
  obtain ⟨hw,hm⟩ := interval ht he hx
  have hw' : x<W := hw
  have h2 : 2*W<phi T := by unfold W;rw [← mul_assoc];exact hm
  have h3 : W^2=3*T*(T+1)^2 := by unfold W;rw [mul_pow,he]
  have h4 : W^2 ≡ x^2 [MOD phi T] := by
    apply Nat.ModEq.trans _ h.symm
    rw [show W^2=3*T^2+phi T*(3*T) by rw [h3,phi];ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have h5 : phi T ∣ (W-x)*(W+x) := by
    have h6 : (W-x)*(W+x)+x^2=W^2 := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hw'.le
      rw [hb,Nat.add_sub_cancel_left]
      ring
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' (x^2)
    rwa [h6,zero_add]
  obtain ⟨d,e,hde,hd,he',hc⟩ := divide_pair h5 (fun k hk hl =>
    prim ho h3 hk (by rwa [show 2*W=W-x+(W+x) by omega]))
  have h6 := Nat.le_of_dvd (by omega : 0<W-x) hd
  have h7 := Nat.le_of_dvd (by omega : 0<W+x) he'
  have hd' : 1<d := by
    by_contra! hn
    have := Nat.mul_le_mul_right e hn
    omega
  have he'' : 1<e := by
    by_contra! hn
    have := Nat.mul_le_mul_left d hn
    omega
  refine ⟨d,e,hde,hc,hd',he'',?_,?_⟩
  · change d<W;omega
  · rw [mul_assoc]
    change e<2*W
    omega

theorem Record.split {t x y : ℕ} (hw : SFAWindow (3*t+1) x y)
    (ht : 3≤t) (ho : t%2=1) (f : Record t (x^2) 0) :
    Split (3^t) (3^((t+1)/2)) := by
  rcases f.residue with ⟨_,h⟩|⟨h,_⟩
  · have ht' : 27≤3^t := Nat.pow_le_pow_right (by decide : 0<3) ht
    have h1 : (3^((t+1)/2))^2=3*3^t := by
      rw [← pow_mul,show (t+1)/2*2=t+1 by omega,pow_succ']
    have h2 := odd_four ho
    have h3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
    have h4 := hw.2.1
    have h5 := hw.2.2
    rw [pow_succ' 3 (3*t),mul_comm 3 t,pow_mul 3 t 3] at h4 h5
    have h6 : 0<x := by
      by_contra! hn
      rw [show x=0 by omega] at h5
      norm_num at h5
    exact split_of_square ht' h1 (by omega) h6 h4 h
  · omega

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.interval
#print axioms HalfRuns.Terminal.split_of_square
#print axioms HalfRuns.Terminal.Record.split
