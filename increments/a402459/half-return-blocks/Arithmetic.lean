import Distinct

namespace HalfRepeat

/-- Choose either order of the two positive factors of the repunit. -/
def Sides (x y p q : ℕ) : Prop :=
  (p+x=y ∧ q=y+x) ∨ (q+x=y ∧ p=y+x)

theorem pair {H x y p q : ℕ} (h : Sides x y p q)
    (he : 2*y^2+1=2*x^2+H^2) (_hx : 2*x^2<H^2) :
    2*p*q+1=H^2 ∧ p+q=2*y ∧ (q:ℤ)-(p:ℤ)=2*(x:ℤ) ∨
    2*p*q+1=H^2 ∧ p+q=2*y ∧ (p:ℤ)-(q:ℤ)=2*(x:ℤ) := by
  rcases h with ⟨h1,rfl⟩|⟨h1,rfl⟩
  · left
    rw [←h1] at he ⊢
    exact ⟨by linarith,by omega,by omega⟩
  · right
    rw [←h1] at he ⊢
    exact ⟨by linarith,by omega,by omega⟩

theorem one_coord {n x y p q w j : ℕ} (hn : 0<n) (h : Sides x y p q)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hw : 0<w) (h3 : ¬3∣w) (hj : p*j+w=w*3^n) :
    ∃ D a b : ℤ, Data n (x^2) D a b ∧ D≤16*(w:ℤ)^2 ∧ D*y=b*3^n+a := by
  let H := (3:ℕ)^n
  have hh : 1<H := Nat.one_lt_pow hn.ne' (by decide)
  have ht : 3∣H := dvd_pow_self _ hn.ne'
  change p*j+w=w*H at hj
  have hp : 0<j := by
    have hm := Nat.mul_lt_mul_of_pos_left hh hw
    by_contra! hv
    rw [show j=0 by omega] at hj
    simp at hj
    omega
  have hj3 : ¬3∣j := by
    intro hv
    have := dvd_mul_of_dvd_right ht w
    have := dvd_mul_of_dvd_right hv p
    omega
  have hy : y<H := by
    change 2*y^2+1=2*x^2+H^2 at he
    change 2*x^2<H^2 at hx
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hc := pair h he hx
  have h1 : 2*p*q+1=H^2 := hc.elim (fun a => a.1) (fun a => a.1)
  have h2 : p+q=2*y := hc.elim (fun a => a.2.1) (fun a => a.2.1)
  have hk : 2*w*q=j*(H+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<p by
      by_contra! h
      rw [show p=0 by omega] at h1
      nlinarith)
    linarith only [congrArg (fun v => v*w) h1,congrArg (fun v => v*(H+1)) hj]
  have h4 : j<4*w := by
    by_contra! hle
    have hr : q<2*(H+1) := by omega
    linarith only [hk,Nat.mul_le_mul_right (H+1) hle,
      Nat.mul_lt_mul_of_pos_left hr hw]
  let D := 4*(w:ℤ)*j
  let a := (j:ℤ)^2-2*w^2
  let b := (j:ℤ)^2+2*w^2
  have hj' : (p:ℤ)*j+w=(w:ℤ)*H := by exact_mod_cast hj
  have hk' : 2*(w:ℤ)*q=j*((H:ℤ)+1) := by exact_mod_cast hk
  have hD : 0<D := by unfold D;positivity
  have hb : 0<b := by unfold b;positivity
  have hd : b*H+a=D*y := by
    have hy' : (p:ℤ)+q=2*y := by exact_mod_cast h2
    unfold D a b
    linear_combination -2*w*hj' - j*hk' + 2*w*j*hy'
  have ha : -b<a := by unfold a b;linarith only [show 0<(j:ℤ)^2 by positivity]
  have hsb : b<D := by
    have hY : (y:ℤ)+1 ≤ H := by omega
    by_contra! hle
    have hl : 0≤(H:ℤ)-1 := by omega
    linarith only [hd,ha,mul_le_mul_of_nonneg_left hY hD.le,
      mul_le_mul_of_nonneg_right hle hl]
  have hu : ¬3∣D := by
    have hwd : ¬3∣4*w*j := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with ht|ht
      · rcases Nat.prime_three.dvd_mul.mp ht with hv|hv <;> omega
      · omega
    unfold D;exact_mod_cast hwd
  have hb3 : 3∣b := by
    have aux (z : ℕ) (hz : ¬3∣z) : (z:ℤ)^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases (show (z:ℤ)%3=1 ∨ (z:ℤ)%3=2 by omega) with h|h <;> rw [h] <;> decide
    have := aux w h3
    have := aux j hj3
    unfold b
    omega
  have hs : a*(H:ℤ)+b=2*(w:ℤ)*(j:ℤ)*((q:ℤ)-p) := by
    unfold a b
    linear_combination 2*w*hj' - j*hk'
  refine ⟨D,a,b,⟨hD,⟨hb,hsb⟩,?_,?_,hu,hb3⟩,?_,?_⟩
  · unfold D a b;ring
  · push_cast
    have hh' : (3:ℤ)^n=H := by unfold H;push_cast;rfl
    rw [hh',hs,mul_pow _ ((q:ℤ)-p)]
    have hi : ((q:ℤ)-p)^2=(2*(x:ℤ))^2 := by
      rcases hc with h|h
      · rw [h.2.2]
      · rw [show (q:ℤ)-p= -(2*(x:ℤ)) by linarith only [h.2.2],neg_sq]
    rw [hi]
    unfold D
    ring
  · unfold D
    have ht' : (j:ℤ)≤4*w := by omega
    linarith only [mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg w)]

  · unfold H at hd
    push_cast at hd
    exact hd.symm

end HalfRepeat
