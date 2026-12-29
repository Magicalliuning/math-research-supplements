import Reflected
import BothSigns
import HalfReturn

namespace HalfRepeat

def Anti (X i j r : ℕ) : Prop := 2*(chunk X i r+chunk X j r)+1=3^r

theorem anti_marks {X i j r m n : ℕ} {D P Q a b : ℤ}
    (hi : i+r≤m) (hj : j+r≤n) (h : Anti X i j r)
    (ha : |mark X i m D P| < 4*D^2) (hb : |mark X j n D Q| < 4*D^2)
    (hr : 17*D^2≤3^r) (hn : 2*(b^2-a^2)=D^2) :
    mark X i m D P+mark X j n D Q=b^2-a^2 := by
  have hd : (3:ℤ)^r ∣ 2*(((X/3^i:ℕ):ℤ)+(X/3^j:ℕ))+1 := by
    suffices h0 : (3:ℕ)^r∣2*(X/3^i+X/3^j)+1 by exact_mod_cast h0
    refine ⟨1+2*(X/3^i/3^r+X/3^j/3^r),?_⟩
    unfold Anti chunk at h
    linarith only [h,Nat.mod_add_div (X/3^i) (3^r),Nat.mod_add_div (X/3^j) (3^r)]
  have h0 : (3:ℤ)^r∣2*(mark X i m D P+mark X j n D Q)-D^2 := by
    unfold mark
    rw [show 2*(P*3^(m-i)-D^2*(X/3^i:ℕ)+(Q*3^(n-j)-D^2*(X/3^j:ℕ)))-D^2 =
      2*(P*3^(m-i)+Q*3^(n-j))-D^2*(2*(((X/3^i:ℕ):ℤ)+(X/3^j:ℕ))+1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_add
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)) _) (dvd_mul_of_dvd_right hd _)
  rw [abs_lt] at ha hb
  by_contra he
  have hh := Int.le_of_dvd (abs_pos.mpr (by omega : 2*(mark X i m D P+mark X j n D Q)-D^2≠0))
    ((dvd_abs _ _).mpr h0)
  exact hh.not_gt (abs_lt.mpr ⟨by omega,by omega⟩)

theorem anti_within {n X r i j : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hn : 3≤n) (hw : (3^n)^2≤3*X) (hy : D∣b*3^n+a) (h : Legal n X)
    (hr : 0<r) (hi : i<j) (hj : j+r≤2*n)
    (hh : (i+r≤n ∨ n≤i) ∧ (j+r≤n ∨ n≤j))
    (eq : Anti X i j r) : (3:ℤ)^r < 17*D^2 := by
  by_contra! hv
  rcases hh.1 with h1|h1
  · rcases hh.2 with h2|h2
    · exact low_anti f hi (by omega)
        (anti_marks h1 h2 eq (low_size f (by omega)) (low_size f (by omega)) hv f.norm)
    · exact across_anti f hn hw hy h (by omega : i<n) hi (by omega)
        (anti_marks h1 hj eq (low_size f (by omega)) (high_size f h2 (by omega)) hv f.norm)
  · exact high_anti f hi (by omega)
      (anti_marks (by omega : i+r≤2*n) hj eq (high_size f h1 (by omega))
        (high_size f (by omega) (by omega)) hv f.norm)

/-- The complement condition is digitwise. -/
def Mirror (X i j r : ℕ) : Prop :=
  ∀ s<r, X/3^(i+s)%3 + X/3^(j+s)%3=1

theorem mirror_sum {X i j r : ℕ} (h : Mirror X i j r) : Anti X i j r := by
  unfold Anti chunk
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have he := ih (fun s hs => h s (by omega))
    have hs := h r (by omega)
    rw [pow_add,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hs
    have aux (z : ℕ) : z%3^(r+1)=z%3^r+3^r*(z/3^r%3) := by
      have ht := Nat.mod_add_div (z%(3^r*3)) (3^r)
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
      rw [pow_succ,ht]
    rw [aux,aux,pow_succ]
    linarith only [he,congrArg (fun z => 3^r*z) hs]

theorem anti_bound {n X l i j : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hn : 3≤n) (hw : (3^n)^2≤3*X) (hy : D∣b*3^n+a) (h : Legal n X)
    (hl : 0<l) (hi : i<j) (hj : j+l≤2*n)
    (eq : Mirror X i j l) : (3:ℤ)^l < (17*D^2)^3 := by
  let r := (l+2)/3
  let p := min l (n-j)
  let q := min l (n-i)
  have hs : ∃ s, s+r≤l ∧ (i+s+r≤n ∨ n≤i+s) ∧ (j+s+r≤n ∨ n≤j+s) := by
    by_cases h1 : r≤p
    · exact ⟨0,by omega,by omega,by omega⟩
    by_cases h2 : p+r≤q
    · exact ⟨p,by omega,by omega,by omega⟩
    exact ⟨q,by omega,by omega,by omega⟩
  obtain ⟨s,h0,h1,h2⟩ := hs
  have hh : Mirror X (i+s) (j+s) r := by
    intro m hm
    rw [Nat.add_assoc,Nat.add_assoc]
    exact eq (s+m) (by omega)
  have hb := anti_within f hn hw hy h (by omega : 0<r) (by omega : i+s<j+s)
    (by omega) ⟨h1,h2⟩ (mirror_sum hh)
  have hp : (3:ℤ)^l ≤ (3^r)^3 := by
    rw [←pow_mul]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : l≤r*3)
  exact hp.trans_lt (pow_lt_pow_left₀ hb (by positivity) (by decide))

end HalfRepeat
