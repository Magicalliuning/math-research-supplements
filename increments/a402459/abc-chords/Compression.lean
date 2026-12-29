import PowerABC
import Chord

namespace ChordABC
open OAI.NumberTheory.ABC

theorem rad_dvd {a b : ℕ} (h : a∣b) (hb : 0<b) : radical a ≤ radical b := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hb.ne')
    (fun i hi _ => (Nat.prime_of_mem_primeFactors hi).pos)

theorem rad_square {a b S J : ℕ} (ha : 0<a) (hb : 0<b)
    (hs : 0<S) (he : a*b=J^2) (hd : S∣J) (hds : S^2∣a) :
    radical b*S ≤ J := by
  obtain ⟨v,rfl⟩ := hd
  obtain ⟨d,rfl⟩ := hds
  rw [mul_pow, mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_left (by positivity : 0<S^2) he
  have hv : 0<v := by
    by_contra! hn
    simp [show v=0 by omega] at hh
    rcases hh with rfl|rfl <;> simp_all
  have h1 : b∣v^2 := ⟨d,by rw [←hh,mul_comm]⟩
  have h2 := (rad_dvd h1 (by positivity)).trans ((radical_pow_le 2).trans (radical_le_self hv))
  rw [mul_comm S v]
  exact Nat.mul_le_mul_right _ h2

theorem rad_high {a k : ℕ} (ha : 0<a) (h : (3^k)^2∣a) :
    radical a * (3^k)^2 ≤ 3*a := by
  obtain ⟨d,rfl⟩ := h
  have hh : 0<d := Nat.pos_of_mul_pos_left ha
  have h1 : radical ((3^k)^2) ≤ 3 :=
    (radical_pow_le 2).trans ((radical_pow_le k).trans_eq (radical_prime Nat.prime_three))
  have h2 := (radical_mul_le (by positivity : (3^k)^2≠0) hh.ne').trans
    (Nat.mul_le_mul h1 (radical_le_self hh))
  linarith only [Nat.mul_le_mul_right ((3^k)^2) h2]

theorem rad_join {a c T S : ℕ} (ha : 0<a) (hc : 0<c) (hh : a+1=c)
    (he : radical a*S≤T ∧ radical c*S^2≤3*c ∨
      radical c*S≤T ∧ radical a*S^2≤3*a) :
    radical (a*1*c)*S^3 ≤ 3*T*c := by
  rw [mul_one]
  have h1 := Nat.mul_le_mul_right (S^3) (radical_mul_le ha.ne' hc.ne')
  rcases he with ⟨h2,h3⟩|⟨h2,h3⟩
  · linarith only [h1,Nat.mul_le_mul h2 h3]
  · linarith only [h1,Nat.mul_le_mul h2 h3,Nat.mul_le_mul_left (3*T) (show a≤c by omega)]

theorem compress {L k A B J : ℕ} (hl : 0<L)
    (ha : 1<A) (he : B+1=A+3^L) (hb : B<2*3^L) (hj : A*B=J^2) (hd : 3^k∣J) :
    ∃ a c : ℕ, 0<a ∧ a+1=c ∧ (3^k)^2≤c ∧ c≤3*3^L ∧
      radical (a*1*c)*(3^k)^3 ≤ 3*J*c := by
  have hT : 0 < (3:ℕ)^L := by positivity
  have hA : 0<A := by omega
  have hB : 0<B := by omega
  have hAB : (3^k)^2 ∣ A*B := by rw [hj]; exact pow_dvd_pow_of_dvd hd 2
  have cut (a : ℕ) (hp : 0<a) (hs : (3^k)^2∣a) (hh : a<2*3^L) :
      (3^k)^2∣3^L := by
    have h1 := Nat.le_of_dvd hp hs
    rw [←pow_mul] at h1 ⊢
    apply pow_dvd_pow
    by_contra! hn
    have h2 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
    rw [Nat.succ_eq_add_one,pow_succ] at h2
    omega
  rcases split_three hl he hAB with h|h
  · have hv := cut A hA h (by omega)
    have hc : (3^k)^2∣B+1 := by rw [he]; exact dvd_add h hv
    refine ⟨B,B+1,hB,rfl,Nat.le_of_dvd (by omega) hc,by omega,rad_join hB (by omega) rfl ?_⟩
    exact .inl ⟨rad_square hA hB (by positivity) hj hd h,rad_high (by omega) hc⟩
  · have hv := cut B hB h hb
    have hc : (3^k)^2∣A-1 := by
      have hh : B=(A-1)+3^L := by omega
      rw [hh] at h
      exact (Nat.dvd_add_left hv).mp h
    refine ⟨A-1,A,by omega,by omega,(Nat.le_of_dvd (by omega) hc).trans (by omega),
      by omega,rad_join (by omega) hA (by omega) ?_⟩
    exact .inr ⟨rad_square hB hA (by positivity) (by rw [mul_comm,hj]) hd h,
      rad_high (by omega) hc⟩

end ChordABC
