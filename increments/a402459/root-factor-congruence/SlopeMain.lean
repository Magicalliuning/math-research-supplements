import SlopePeriod

namespace TwoPowers

theorem classification {t w X : ℕ} (ht : 0<t) (hw : 0<w)
    (h : legal (2*t+(t+w+1)) X)
    (hm : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) X) :
    w=t ∧ t%2=1 ∧
      8*((X%3^(2*t+(t+w+1)):ℕ):ℤ)=((3:ℤ)^t)^2*(3*3^t-1) := by
  rcases lt_trichotomy w t with hl|rfl|hl
  · exact (smaller ht hw hl h hm).elim
  · rcases parity w with ⟨hp,he⟩|⟨hp,he⟩
    · exact (equal_even ht hp he h hm).elim
    let T := (3:ℤ)^w
    have hh : 3≤T := (small_power ht).1
    obtain ⟨b,hb⟩ := (small_power ht).2
    change T=3*b at hb
    refine ⟨rfl,hp,read_test ht ?_ ?_ ?_ ?_ hm⟩
    · omega
    · omega
    · rw [pow_succ,pow_add]
      change 3*T-1<8*(T*T*3)
      nlinarith
    · rw [pow_succ,pow_add]
      refine ⟨1+2*b+T^2,?_⟩
      change (1+T)*(1+T*T)*(3*T-1)+(T-1)^2=T*T*3*_
      linear_combination 2*T^2*hb
  · rcases parity t with ⟨_,he⟩|⟨_,ho⟩
    · exact (larger_even ht hw hl he h hm).elim
    · exact (larger_odd ht hw hl ho h hm).elim

/-- Product of the two linear forms in x and y. -/
def product (t u x y : ℕ) : ℤ :=
  ((3^u-3^t:ℤ)*y-(3^u+3^t+2:ℤ)*x)*((3^u-3^t:ℤ)*y+(3^u+3^t+2:ℤ)*x)

theorem identity {L x y t w : ℕ} (hs : 2*y^2+1=2*x^2+3^L) :
    2*product t (t+w) x y + test (3^t) (3^w) (x^2:ℕ) =
      ((3:ℤ)^(t+w)-3^t)^2*3^L := by
  have he : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^L := by exact_mod_cast hs
  unfold product test
  push_cast
  rw [pow_add]
  linear_combination ((3:ℤ)^t*3^w-3^t)^2*he

theorem two_roots {L x y t u : ℕ} (hs : 2*y^2+1=2*x^2+3^L)
    (ht : 0<t) (hu : t<u) (hl : 2*t+(u+1) ≤ L)
    (h : legal (2*t+(u+1)) (x^2))
    (hm : (3:ℤ)^(2*t+(u+1)) ∣ product t u x y) :
    u=2*t ∧ t%2=1 ∧
      8*((x^2%3^(2*t+(u+1)):ℕ):ℤ)=((3:ℤ)^t)^2*(3*3^t-1) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu.le
  have hd : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) (x^2:ℕ) := by
    have h1 := dvd_mul_of_dvd_right (pow_dvd_pow (3:ℤ) hl) (((3:ℤ)^(t+w)-3^t)^2)
    rw [←identity hs] at h1
    exact (dvd_add_right (dvd_mul_of_dvd_right hm 2)).mp h1
  obtain ⟨h1,h2,h3⟩ := classification ht (by omega : 0<w) h hd
  exact ⟨by omega,h2,h3⟩

end TwoPowers
