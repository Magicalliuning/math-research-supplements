import PowerABC

/-!
A signed rational ABC estimate for every cut of a square.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/
namespace RadicalCut

open OAI.NumberTheory.ABC ChordABC

theorem monotone {a b : ℕ} (h : a∣b) (hb : 0<b) : radical a ≤ radical b := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hb.ne')
    (fun _ hi _ => (Nat.prime_of_mem_primeFactors hi).pos)

/-- Keep the two endpoints in the radical, but charge the small displacement
by its absolute size. This allows exact cancellation of the common divisor. -/
theorem normalize {a b c : ℕ} (ha : 0<a) (hb : 0<b) (he : a+b=c) :
    ∃ i j d g : ℕ, 0 < i ∧ 0 < j ∧ i+j=d ∧ i.Coprime j ∧ 0<g ∧ g*d=c ∧
       radical (i*j*d)*g ≤ b*radical (a*c) := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hga : g∣a := Nat.gcd_dvd_left _ _
  have hgb : g∣b := Nat.gcd_dvd_right _ _
  have hgc : g∣c := he ▸ dvd_add hga hgb
  let i := a/g
  let j := b/g
  let d := c/g
  have hi : g*i=a := Nat.mul_div_cancel' hga
  have hj : g*j=b := Nat.mul_div_cancel' hgb
  have hd : g*d=c := Nat.mul_div_cancel' hgc
  have hi' : 0 < i := Nat.pos_of_mul_pos_left (by rwa [hi] : 0<g*i)
  have hj' : 0 < j := Nat.pos_of_mul_pos_left (by rwa [hj] : 0<g*j)
  have hd' : 0<d := Nat.pos_of_mul_pos_left (by rw [hd];omega : 0<g*d)
  refine ⟨i,j,d,g,hi',hj',?_,Nat.coprime_div_gcd_div_gcd hg,hg,hd,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add,hi,hj,hd,he]
  have hprod : i*d∣a*c := mul_dvd_mul (Nat.div_dvd_of_dvd hga) (Nat.div_dvd_of_dvd hgc)
  have hc : 0<c := by omega
  have ht := (radical_mul_le hj'.ne' (Nat.mul_pos hi' hd').ne').trans
    (Nat.mul_le_mul (radical_le_self hj') (monotone hprod (by positivity)))
  rw [show i*j*d=j*(i*d) by ring,← hj]
  linarith only [Nat.mul_le_mul_right g ht]

/-- Uniform in all three entries. No exceptional polynomial occurs. -/
theorem primitive_bound (m : ℕ) (hm : 0<m) :
    ∃ L₀ : ℕ, ∀ L a b c : ℕ, L₀<L → 0<a → 0<b → a+b=c → c ≤ 2*(3^L)^2 →
       (27*c)^m < 3^L*(b*radical (a*c))^m := by
  obtain ⟨C,hC⟩ := abc_power_bound (m:=2*m-1) (K:=2*27^(2*m)) (by omega)
    (show 0<2*27^(2*m) by positivity)
  refine ⟨(27*C)^m,?_⟩
  intro L a b c hl ha hb he hsize
  obtain ⟨i,j,d,g,hi,hj,hij,hco,hg,hgc,hr⟩ := normalize ha hb he
  let R := radical (i*j*d)
  have hd : 0<d := by omega
  have hs : d ≤ 2*(3^L)^2 := (Nat.le_mul_of_pos_left d hg).trans (hgc.le.trans hsize)
  by_contra! h
  have hh : 3^L*R^m ≤ (27*d)^m := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hg m)
    have h0 := (Nat.mul_le_mul_left (3^L) (Nat.pow_le_pow_left hr m)).trans h
    change 3^L*(R*g)^m≤(27*c)^m at h0
    rw [mul_pow R g] at h0
    rw [mul_assoc,←mul_pow (27*d) g,show 27*d*g=27*c by rw [mul_assoc,mul_comm d,hgc]]
    exact h0
  have hpow : R^(2*m) ≤ 2*27^(2*m)*d^(2*m-1) := by
    have h1 := Nat.pow_le_pow_left hh 2
    rw [mul_pow,←pow_mul R m 2,←pow_mul (27*d) m 2,mul_comm m 2,mul_pow 27] at h1
    have h2 := Nat.mul_le_mul_right (R^(2*m)) hs
    apply Nat.le_of_mul_le_mul_left _ hd
    have h3 : d^(2*m)=d*d^(2*m-1) := by
      rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤2*m)]
    rw [h3] at h1
    linarith only [h1,h2]
  have hc := hC i j d hi hj hij hco (by rw [Nat.sub_add_cancel (by omega : 1≤2*m)];exact hpow)
  have ht : 3^L ≤ (27*C)^m := calc
    3^L ≤ 3^L*R^m := Nat.le_mul_of_pos_right _ (pow_pos (radical_pos _) _)
    _ ≤ (27*d)^m := hh
    _ ≤ (27*C)^m := Nat.pow_le_pow_left (by omega) _
  exact hl.not_ge ((Nat.lt_pow_self (by decide : 1<(3:ℕ))).le.trans ht)

end RadicalCut
