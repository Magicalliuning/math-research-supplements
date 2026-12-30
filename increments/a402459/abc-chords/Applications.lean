import Uniqueness

namespace ChordABC

theorem opposite {L : ℕ} {x y : ℤ} (h : Window L x y) : Window L (-x) y :=
  ⟨h.pos,h.lt,by rw [neg_sq];exact h.eq⟩

theorem square_unit {L k v : ℕ} {x y z w : ℤ} (hl : 0<L) (hx : Window L x y)
    (hz : Window L z w) (hs : (3:ℤ)^(v+k)∣x^2-z^2) (hv : ¬(3:ℤ)^(v+1)∣x) :
    (3:ℤ)^k∣x*w-z*y ∨ (3:ℤ)^k∣x*w+z*y := by
  let A := x*w-z*y
  let B := x*w+z*y
  have hp : (3:ℤ)^(v+k) ∣ A*B := by
    have he : A*B=(y^2-x^2)*(x^2-z^2) := by
      unfold A B
      have h : w^2-z^2=y^2-x^2 := by linarith only [hx.eq,hz.eq]
      linarith only [congrArg (fun v => x^2*v) h]
    rw [he]
    exact dvd_mul_of_dvd_right hs _
  by_cases ha : (3:ℤ)^(v+1)∣A
  · have hb : ¬(3:ℤ)^(v+1)∣B := by
      intro hh
      have hd := dvd_add ha hh
      rw [show A+B=2*w*x by unfold A B;ring] at hd
      have hh' : ¬(3:ℤ)^1∣2*w := by
        have := unit_y hl hz
        rw [pow_one]
        omega
      exact hv (cancel_dvd (v:=0) (k:=v+1) (by simpa using hd) hh')
    exact .inl (cancel_dvd (by rw [mul_comm];exact hp : (3:ℤ)^(v+k) ∣ B*A) hb)
  · exact .inr (cancel_dvd hp ha)

theorem square_suffix (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ L k v : ℕ, ∀ x y z w : ℤ, C<L → (m+2)*L≤3*k*(m+1) →
      Window L x y → Window L z w → ¬(3:ℤ)^(v+1)∣x →
      (3:ℤ)^(v+k)∣x^2-z^2 → x^2=z^2 ∧ y=w := by
  obtain ⟨C,hC⟩ := projective m hm
  refine ⟨C,?_⟩
  intro L k v x y z w hl hk hx hz hv hs
  rcases square_unit (by omega) hx hz hs hv with hd|hd
  · obtain ⟨rfl,rfl⟩ := hC L k x y z w hl hk hx hz hd
    exact ⟨rfl,rfl⟩
  · obtain ⟨he,hw⟩ := hC L k x y (-z) w hl hk hx (opposite hz)
      (by rwa [neg_mul,sub_neg_eq_add])
    exact ⟨by rw [he,neg_sq],hw⟩

theorem factor_to_det {L k : ℕ} {x y z w : ℤ} (hl : 0<L) (hx : Window L x y)
    (hz : Window L z w) (hd : (3:ℤ)^k ∣ (y-x)-(w-z)) :
    (3:ℤ)^k ∣ x*w-z*y := by
  have he : (y-x)*(y+x)=(w-z)*(w+z) := by linarith only [hx.eq,hz.eq]
  have hmul : (3:ℤ)^k ∣ (y-x)*((y+x)-(w+z)) := by
    rw [show (y-x)*((y+x)-(w+z))= ((y-x)-(w-z)) * (-(w+z)) by
      linarith only [he]]
    exact dvd_mul_of_dvd_left hd _
  have hunit : ¬(3:ℤ)^1∣y-x := by
    rw [pow_one]
    have h3 : (3:ℤ)∣3^L := dvd_pow_self _ (by omega)
    intro hh
    have hh' := dvd_mul_of_dvd_left hh (y+x)
    rw [show (y-x)*(y+x)=y^2-x^2 by ring] at hh'
    have := hx.eq
    omega
  have hd' := cancel_dvd (v:=0) (k:=k) (by simpa using hmul) hunit
  have hJ := dvd_sub (dvd_mul_of_dvd_right hd' (y-x)) (dvd_mul_of_dvd_right hd (y+x))
  rw [show (y-x)*((y+x)-(w+z))-(y+x)*((y-x)-(w-z))=2*(x*w-z*y) by ring] at hJ
  exact cancel_dvd (v:=0) (k:=k) (by simpa using hJ) (by decide : ¬(3:ℤ)^1∣2)

theorem factor_suffix (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ L k : ℕ, ∀ x y z w : ℤ, C<L → (m+2)*L≤3*k*(m+1) →
      Window L x y → Window L z w →
      (3:ℤ)^k ∣ (y-x)-(w-z) → x=z ∧ y=w := by
  obtain ⟨C,hC⟩ := projective m hm
  refine ⟨C,?_⟩
  intro L k x y z w hl hk hx hz hd
  apply hC L k x y z w hl hk hx hz
  exact factor_to_det (by omega) hx hz hd

end ChordABC
